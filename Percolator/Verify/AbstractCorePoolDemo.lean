/-
  Percolator.Verify.AbstractCorePoolDemo
  Milestone M4 Two-Tier Refinement Demo (9 Core Opcodes Refined!):
  1. Combines `AbstractCoreStep` (Op 6/7/16/17) and `AbstractPoolStep` (Op 8/9/24/25/14)
     into `AbstractCore9Step` and lifts `CompiledCore9Step ⊑ AbstractCore9Step`.
  2. Proves in pure Layer-2 math (ZERO `SvmState`, ZERO `ByteArray`, ZERO pointers) that
     all 9 Core opcodes preserve `AbstractVaultBackingInv`:
     `splVault ≥ dex.vaultBalance`, DEX 5-bucket conservation, and exact conservation of
     `portfolio.capital`, `mkt.insurance`, and `mkt.buffer` sums.
  3. Lifts to arbitrary compiled `AccountDb` traces in 3 lines via `sim_lifts_inv`.
  4. Non-vacuity witness on `AbstractCoreWitness.witnessWorld`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreStep
import Percolator.Verify.AbstractCorePoolOps
import Percolator.Verify.AbstractCorePoolInv
import Percolator.Verify.AbstractCoreWitness

namespace Percolator.Verify.AbstractCorePoolDemo

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractCorePoolOps Percolator.Verify.AbstractCorePoolInv
open Percolator.Verify.AbstractCoreWitness

/-! ## 1. Combined 9-Opcode Step Relations & Forward Simulation -/

/-- Combined 9-opcode Layer-2 abstract step relation (Op 6, 7, 16, 17, 8, 9, 24, 25, 14). -/
inductive AbstractCore9Step : AbstractWorld → AbstractWorld → Prop where
  | core {w w' : AbstractWorld} : AbstractCoreStep w w' → AbstractCore9Step w w'
  | pool {w w' : AbstractWorld} : AbstractPoolStep w w' → AbstractCore9Step w w'

/-- Combined 9-opcode compiled concrete step relation over `AccountDb`. -/
inductive CompiledCore9Step (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    AccountDb → AccountDb → Prop where
  | core {c c' : AccountDb} : CompiledCoreSliceStep progId hCpi c c' → CompiledCore9Step progId hCpi c c'
  | pool {c c' : AccountDb} : CompiledPoolSliceStep progId hCpi c c' → CompiledCore9Step progId hCpi c c'

/-- Master Layer-1 forward simulation across all 9 refined Core opcodes. -/
theorem compiled_core9_refines (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel progId) (CompiledCore9Step progId hCpi) AbstractCore9Step := by
  intro c c' w hR hStep
  cases hStep with
  | core hCore =>
    obtain ⟨w', hR', hA⟩ := compiled_core_slice_refines progId hCpi c c' w hR hCore
    exact ⟨w', hR', .core hA⟩
  | pool hPool =>
    obtain ⟨w', hR', hA⟩ := compiled_pool_slice_refines progId hCpi c c' w hR hPool
    exact ⟨w', hR', .pool hA⟩

/-! ## 2. Pure Layer-2 Preservation Proof for All 9 Core Opcodes -/

/-- All 9 refined Core opcodes preserve `AbstractVaultBackingInv` (pure Layer-2 math). -/
theorem abstractCore9Step_preserves_vaultBackingInv (dexKey : Pubkey)
    (pflKeys mktKeys : List Pubkey) (w w' : AbstractWorld)
    (hI : AbstractVaultBackingInv dexKey pflKeys mktKeys w) (hStep : AbstractCore9Step w w') :
    AbstractVaultBackingInv dexKey pflKeys mktKeys w' := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hCap0, hIns0, hBuf0⟩ := hI.dexBacked
  cases hStep with
  | core hCore =>
    obtain ⟨op, hOp⟩ := hCore
    cases op with
    | depositCollateral kD kP _ _ amt =>
      obtain ⟨d, p, _, _, hD, hP, hV, _, hPD, hDV, _, _, _, hNW, hVNW, hConS, rfl⟩ := hOp
      obtain rfl := hI.singleDex kD d hD
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
      have hC := hCon0
      unfold DexBucketsConserved at hC
      have h1 := u64_add_nat hNW
      have h2 := u64_add_nat (a := d.vaultBalance) (b := amt) (by omega)
      have h3 := u64_add_nat (a := d.totalCapital) (b := amt) (by omega)
      exact inv_of_pfl_step hI hD hP hPD rfl (hConS hCon0)
        (by dsimp only
            rw [hDV, mapUpdate_self])
        (by dsimp only
            omega)
        (by dsimp only
            omega) rfl rfl
    | withdrawCollateral kD kP _ _ amt =>
      obtain ⟨d, p, _, _, hD, hP, hV, _, hPD, hDV, hNe, _, hLe, hVLe, _, _, hConS, rfl⟩ := hOp
      obtain rfl := hI.singleDex kD d hD
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
      have hLeT := val_le_sumMap (g := fun q : PortfolioState => q.hdr.capital.toNat + q.hdr.totalLockedMm.toNat)
        (hI.trackedPfls kP p hP hPD) hP
      unfold portfolioCapitalSum at hCap0
      have h1 := u64_sub_nat hLe
      have h2 := u64_sub_nat hVLe
      have h3 := u64_sub_nat (a := d.totalCapital) (b := amt) (by omega)
      exact inv_of_pfl_step hI hD hP hPD rfl (hConS hCon0)
        (by dsimp only
            rw [hDV, mapUpdate_ne _ _ (Ne.symm hNe), mapUpdate_self])
        (by dsimp only
            omega)
        (by dsimp only
            omega) rfl rfl
    | resolveMarket kD kM =>
      obtain ⟨d, m, _, _, hD, hM, hMD, _, _, _, _, _, _, hDust, rfl⟩ := hOp
      obtain rfl := hI.singleDex kD d hD
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      obtain ⟨_, _, hVP, hVB, hTC, hConD, _, hMD', _, _, _, _, _, _, _, hInsE, hBufE, _, _, _⟩ := hDust
      exact inv_of_mkt_step hI hD hM hMD hMD' (hConD hCon0) (hVP ▸ hV0) (hVB ▸ hVLe0) (hTC ▸ hCap0) hInsE hBufE
    | claimResolved kD kM kP _ pay =>
      obtain ⟨d, _, _, _, _, _, hD, hM, hP, hMD, hPD, _, _, _, _, _, hLeR, hNW, hTNW, _, hDust, hH', _, _, rfl⟩ := hOp
      obtain rfl := hI.singleDex kD d hD
      exact inv_of_claim_step hI hD hM hP hMD hPD hLeR hNW hTNW hH' hDust
  | pool hPool =>
    cases hPool with
    | mk hOp =>
      cases ‹AbstractPoolOp› with
      | depositInsurance kD kM _ _ amt =>
        obtain ⟨d, m, _, _, hD, hM, hV, hMD, hDV, _, _, _, hNW, hVNW, _, hConS, rfl⟩ := hOp
        obtain rfl := hI.singleDex kD d hD
        obtain rfl := Option.some.inj (hD.symm.trans hD0)
        obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
        have hC := hCon0
        unfold DexBucketsConserved at hC
        have h1 := u64_add_nat hNW
        have h2 := u64_add_nat (a := d.vaultBalance) (b := amt) (by omega)
        have h3 := u64_add_nat (a := d.totalInsurance) (b := amt) (by omega)
        exact inv_of_mkt_step hI hD hM hMD rfl (hConS hCon0)
          (by dsimp only
              rw [hDV, mapUpdate_self])
          (by dsimp only
              omega) hCap0
          (by dsimp only
              omega) rfl
      | withdrawInsurance kD kM _ _ amt =>
        obtain ⟨d, m, _, _, hD, hM, hV, hMD, hDV, hNe, _, hLe, hVLe, _, _, hConS, rfl⟩ := hOp
        obtain rfl := hI.singleDex kD d hD
        obtain rfl := Option.some.inj (hD.symm.trans hD0)
        obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
        have hLeT := val_le_sumMap (g := fun x : Market => x.insurance.toNat) (hI.trackedMkts kM m hM hMD) hM
        unfold marketInsuranceSum at hIns0
        have h1 := u64_sub_nat hLe
        have h2 := u64_sub_nat hVLe
        have h3 := u64_sub_nat (a := d.totalInsurance) (b := amt) (by omega)
        exact inv_of_mkt_step hI hD hM hMD rfl (hConS hCon0)
          (by dsimp only
              rw [hDV, mapUpdate_ne _ _ (Ne.symm hNe), mapUpdate_self])
          (by dsimp only
              omega) hCap0
          (by dsimp only
              omega) rfl
      | depositBuffer kD kM _ _ amt =>
        obtain ⟨d, m, _, _, hD, hM, hV, hMD, hDV, _, _, _, hNW, hVNW, _, hConS, rfl⟩ := hOp
        obtain rfl := hI.singleDex kD d hD
        obtain rfl := Option.some.inj (hD.symm.trans hD0)
        obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
        have hC := hCon0
        unfold DexBucketsConserved at hC
        have h1 := u64_add_nat hNW
        have h2 := u64_add_nat (a := d.vaultBalance) (b := amt) (by omega)
        have h3 := u64_add_nat (a := d.totalBuffer) (b := amt) (by omega)
        exact inv_of_mkt_step hI hD hM hMD rfl (hConS hCon0)
          (by dsimp only
              rw [hDV, mapUpdate_self])
          (by dsimp only
              omega) hCap0 rfl
          (by dsimp only
              omega)
      | withdrawBuffer kD kM _ _ amt =>
        obtain ⟨d, m, _, _, hD, hM, hV, hMD, hDV, hNe, _, hLe, hVLe, _, _, hConS, rfl⟩ := hOp
        obtain rfl := hI.singleDex kD d hD
        obtain rfl := Option.some.inj (hD.symm.trans hD0)
        obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
        have hLeT := val_le_sumMap (g := fun x : Market => x.buffer.toNat) (hI.trackedMkts kM m hM hMD) hM
        unfold marketBufferSum at hBuf0
        have h1 := u64_sub_nat hLe
        have h2 := u64_sub_nat hVLe
        have h3 := u64_sub_nat (a := d.totalBuffer) (b := amt) (by omega)
        exact inv_of_mkt_step hI hD hM hMD rfl (hConS hCon0)
          (by dsimp only
              rw [hDV, mapUpdate_ne _ _ (Ne.symm hNe), mapUpdate_self])
          (by dsimp only
              omega) hCap0 rfl
          (by dsimp only
              omega)
      | startWindDown kM =>
        obtain ⟨m, hM, _, _, rfl⟩ := hOp
        exact inv_of_windDown hI hM

/-! ## 3. Three-Line Lift to Arbitrary Compiled `AccountDb` Traces -/

/-- **Compiled 9-Op Trace Vault Backing Theorem**: `AbstractVaultBackingInv` holds across
    arbitrary compiled `AccountDb` traces of all 9 Core opcodes — lifted in 3 lines! -/
theorem compiled_core9_trace_vaultBackingInv (progId dexKey : Pubkey)
    (pflKeys mktKeys : List Pubkey) (hCpi : VerifyCpiHandler)
    {c₀ cₙ : AccountDb} {w₀ : AbstractWorld}
    (hR₀ : AbsRel progId c₀ w₀) (hI₀ : AbstractVaultBackingInv dexKey pflKeys mktKeys w₀)
    (hTr : AbstractTrace (CompiledCore9Step progId hCpi) c₀ cₙ) :
    ∃ wₙ, AbsRel progId cₙ wₙ ∧ AbstractVaultBackingInv dexKey pflKeys mktKeys wₙ :=
  sim_lifts_inv (compiled_core9_refines progId hCpi)
    (abstractCore9Step_preserves_vaultBackingInv dexKey pflKeys mktKeys) hR₀ hI₀ hTr

/-! ## 4. Concrete Non-Vacuity Witness on `AbstractCoreWitness.witnessWorld` -/

/-- Non-vacuity: `AbstractVaultBackingInv` holds on `witnessWorld`. -/
theorem pool_demo_witness_vaultBackingInv :
    AbstractVaultBackingInv witnessDexKey [] [] witnessWorld where
  singleDex := fun k d hd => by
    dsimp only [witnessWorld] at hd
    by_cases h : k = witnessDexKey
    · exact h
    · simp [h] at hd
  nodupPfls := List.nodup_nil
  nodupMkts := List.nodup_nil
  trackedPfls := fun _ _ hp => nomatch hp
  trackedMkts := fun _ _ hm => nomatch hm
  dexBacked := ⟨dexOf witnessDexAcct, 0, by simp [witnessWorld], witness_dex_ok.2.1,
    by simp [witnessWorld, witness_dex_ok.2.2.1],
    by rw [witness_dex_ok.2.2.2.1]
       exact Nat.zero_le _,
    by rw [witness_dex_ok.2.2.2.2]
       rfl,
    by have hC := witness_dex_ok.2.1
       have hV := witness_dex_ok.2.2.2.1
       unfold DexBucketsConserved at hC
       rw [hV] at hC
       have hZ : (0 : UInt64).toNat = 0 := rfl
       rw [hZ] at hC
       change 0 = (dexOf witnessDexAcct).totalInsurance.toNat
       omega,
    by have hC := witness_dex_ok.2.1
       have hV := witness_dex_ok.2.2.2.1
       unfold DexBucketsConserved at hC
       rw [hV] at hC
       have hZ : (0 : UInt64).toNat = 0 := rfl
       rw [hZ] at hC
       change 0 = (dexOf witnessDexAcct).totalBuffer.toNat
       omega⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCorePoolDemo."

end Percolator.Verify.AbstractCorePoolDemo
