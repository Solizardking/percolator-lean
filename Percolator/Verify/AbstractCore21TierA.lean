/-
  Percolator.Verify.AbstractCore21TierA — M7b Tier-A Promise Swap (ALL 21/21 Core Opcodes):
  Unifies `AbstractCore14Step`, `AbstractMaintStep`, and `AbstractTradeStep` into
  `AbstractCore21Step`, proves `CompiledCore21Step ⊑ AbstractCore21Step`, and proves all 3
  Tier-A promises in pure Layer-2 math (ZERO `SvmState`, ZERO `ByteArray`, ZERO pointers):
  (1) Custody & 5-Bucket Conservation (`DexBucketsConserved d ∧ splVault ≥ d.vaultBalance`),
  (2) Frozen DEX (`quoteMint`, `vaultPda`) & Market Rules/Authorities (`mktFrozenFields`),
  (3) Outflow Characterization: `splVault` decreases ONLY on `{Op 7, 9, 12, 21, 25}`.
-/
import Percolator.Verify.AbstractCore21Helpers
import Percolator.Verify.AbstractCoreWitness
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCore21TierA

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractCorePoolOps Percolator.Verify.AbstractCorePoolInv
open Percolator.Verify.AbstractCorePoolDemo Percolator.Verify.AbstractCoreAdminOps
open Percolator.Verify.AbstractCore14Demo Percolator.Verify.AbstractCoreMaintOps
open Percolator.Verify.AbstractCoreTradeOps Percolator.Verify.AbstractCoreWitness
open Percolator.Verify.AbstractCore21Helpers

/-! ## 1. Unified 21-Opcode Step Relations & Forward Simulation -/

/-- Unified Layer-2 abstract step relation covering ALL 21 Core opcodes. -/
inductive AbstractCore21Step (dexKey : Pubkey) : AbstractWorld → AbstractWorld → Prop where
  | core14 {w w' : AbstractWorld} : AbstractCore14Step dexKey w w' → AbstractCore21Step dexKey w w'
  | maint {w w' : AbstractWorld} : AbstractMaintStep w w' → AbstractCore21Step dexKey w w'
  | trade {w w' : AbstractWorld} : AbstractTradeStep w w' → AbstractCore21Step dexKey w w'

/-- Unified compiled concrete step relation covering ALL 21 Core opcodes over `AccountDb`. -/
inductive CompiledCore21Step (progId dexKey : Pubkey) (hCpi : VerifyCpiHandler) :
    AccountDb → AccountDb → Prop where
  | core14 {c c' : AccountDb} : CompiledCore14Step progId dexKey hCpi c c' →
      CompiledCore21Step progId dexKey hCpi c c'
  | maint {c c' : AccountDb} : CompiledMaintSliceStep progId hCpi c c' →
      CompiledCore21Step progId dexKey hCpi c c'
  | trade {c c' : AccountDb} : CompiledTradeSliceStep progId hCpi c c' →
      CompiledCore21Step progId dexKey hCpi c c'

/-- Master Layer-1 forward simulation across ALL 21 Core opcodes. -/
theorem compiled_core21_refines (progId dexKey : Pubkey) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel progId) (CompiledCore21Step progId dexKey hCpi) (AbstractCore21Step dexKey) := by
  intro c c' w hR hStep
  cases hStep with
  | core14 h =>
    obtain ⟨w', hR', hA⟩ := compiled_core14_refines progId dexKey hCpi c c' w hR h
    exact ⟨w', hR', .core14 hA⟩
  | maint h =>
    obtain ⟨w', hR', hA⟩ := compiled_maint_slice_refines progId hCpi c c' w hR h
    exact ⟨w', hR', .maint hA⟩
  | trade h =>
    obtain ⟨w', hR', hA⟩ := compiled_trade_slice_refines progId hCpi c c' w hR h
    exact ⟨w', hR', .trade hA⟩

/-! ## 2. Pure Layer-2 Proofs of All 3 Tier-A Promises Across All 21 Core Opcodes -/

/-- **Combined Tier-A Step Theorem (ALL 21/21 Core Opcodes)**: in pure Layer-2 math,
    every step preserves `TierAInv` (Promise 1), satisfies `StepRulesFrozen` (Promise 2),
    and satisfies `¬ IsOutflowStep w w' → vBal ≤ vBal'` (Promise 3). -/
theorem abstractCore21Step_tierA (dexKey qMint vPda : Pubkey) (w w' : AbstractWorld)
    (hI : TierAInv dexKey qMint vPda w) (hStep : AbstractCore21Step dexKey w w') :
    TierAStepPost dexKey qMint vPda w w' := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hQ0, hVP0⟩ := hI.dexBacked
  cases hStep with
  | core14 h14 =>
    cases h14 with
    | core9 h9 =>
      cases h9 with
      | core hC =>
        obtain ⟨op, hOp⟩ := hC
        cases op with
        | depositCollateral kD _ _ _ _ =>
          obtain ⟨d, _, _, _, hD, _, hV, _, _, hDV, _, _, _, _, hVNW, hConS, rfl⟩ := hOp
          obtain rfl := hI.singleDex kD d hD
          exact stepPost_dep hI hD hV hDV hVNW rfl rfl rfl rfl rfl hConS hI.mktGlobal (mktFrz_refl w)
        | withdrawCollateral kD kP kT kV amt =>
          have hOut : IsOutflowStep w w' := Or.inl ⟨kD, kP, kT, kV, amt, hOp⟩
          obtain ⟨d, _, _, _, hD, _, hV, _, _, hDV, hNe, _, _, hVLe, _, _, hConS, rfl⟩ := hOp
          obtain rfl := hI.singleDex kD d hD
          exact stepPost_wd hI hD hV hDV hNe hVLe rfl rfl rfl rfl rfl hConS hI.mktGlobal (mktFrz_refl w) hOut
        | resolveMarket kD kM =>
          obtain ⟨d, m, _, _, hD, hM, _, _, _, _, _, _, _, hDust, rfl⟩ := hOp
          obtain rfl := hI.singleDex kD d hD
          obtain rfl := Option.some.inj (hD.symm.trans hD0)
          obtain ⟨_, hQ, hVP, hVB, _, hConD, _, _, _, _, _, _, _, _, _, _, _, hFrz, hMInv, _⟩ := hDust
          have hG0 := hI.mktGlobal kM m hM
          exact stepPost_dexMkt hI hD hM (hConD hCon0) hQ hVP hVB (hMInv
            ⟨hG0.1, hG0.2.1, hG0.2.2.1, Or.inr rfl, fun _ => rfl, fun _ => by
              rw [UInt64ArithAuto.toNat_min]
              exact Nat.min_le_right _ _⟩) hFrz rfl rfl rfl
        | claimResolved kD kM _ idx pay =>
          obtain ⟨d, m, p, _, _, _, hD, hM, _, _, _, _, _, _, _, hLeR, hLeRes, _, hTotNW, _, hDust, _, _, _, rfl⟩ := hOp
          obtain rfl := hI.singleDex kD d hD
          obtain rfl := Option.some.inj (hD.symm.trans hD0)
          obtain ⟨_, hQ, hVP, hVB, _, hConD, _, _, _, _, _, _, _, _, _, _, _, hFrz, hMInv, _⟩ := hDust
          have hG0 := hI.mktGlobal kM m hM
          exact stepPost_dexMkt hI hD hM (hConD (by
              unfold DexBucketsConserved at hCon0 ⊢
              dsimp only
              have := u64_sub_nat hLeRes
              have := u64_add_nat hTotNW
              omega)) hQ hVP hVB (hMInv
            ⟨hG0.1, hG0.2.1, hG0.2.2.1, hG0.2.2.2.1.elim (fun hZ => Or.inl (by
              have hP0 : pay = 0 := UInt64.toNat_inj.mp (by
                rw [hZ] at hLeR
                exact Nat.eq_zero_of_le_zero hLeR)
              rw [hZ, hP0]
              rfl)) Or.inr, hG0.2.2.2.2.1, hG0.2.2.2.2.2⟩) hFrz rfl rfl rfl
      | pool hP =>
        cases hP with
        | mk hOp =>
          cases ‹AbstractPoolOp› with
          | depositInsurance kD kM _ _ _ =>
            obtain ⟨d, m, _, _, hD, hM, hV, _, hDV, _, _, _, _, hVNW, _, hConS, rfl⟩ := hOp
            obtain rfl := hI.singleDex kD d hD
            exact stepPost_dep hI hD hV hDV hVNW rfl rfl rfl rfl rfl hConS
              (mktGlobal_upd hI.mktGlobal (hI.mktGlobal kM m hM)) (mktFrz_upd hM rfl)
          | withdrawInsurance kD kM kT kV amt =>
            have hOut : IsOutflowStep w w' := Or.inr (Or.inl ⟨kD, kM, kT, kV, amt, hOp⟩)
            obtain ⟨d, m, _, _, hD, hM, hV, _, hDV, hNe, _, _, hVLe, _, _, hConS, rfl⟩ := hOp
            obtain rfl := hI.singleDex kD d hD
            exact stepPost_wd hI hD hV hDV hNe hVLe rfl rfl rfl rfl rfl hConS
              (mktGlobal_upd hI.mktGlobal (hI.mktGlobal kM m hM)) (mktFrz_upd hM rfl) hOut
          | depositBuffer kD kM _ _ _ =>
            obtain ⟨d, m, _, _, hD, hM, hV, _, hDV, _, _, _, _, hVNW, _, hConS, rfl⟩ := hOp
            obtain rfl := hI.singleDex kD d hD
            exact stepPost_dep hI hD hV hDV hVNW rfl rfl rfl rfl rfl hConS
              (mktGlobal_upd hI.mktGlobal (hI.mktGlobal kM m hM)) (mktFrz_upd hM rfl)
          | withdrawBuffer kD kM kT kV amt =>
            have hOut : IsOutflowStep w w' := Or.inr (Or.inr (Or.inl ⟨kD, kM, kT, kV, amt, hOp⟩))
            obtain ⟨d, m, _, _, hD, hM, hV, _, hDV, hNe, _, _, hVLe, _, _, hConS, rfl⟩ := hOp
            obtain rfl := hI.singleDex kD d hD
            exact stepPost_wd hI hD hV hDV hNe hVLe rfl rfl rfl rfl rfl hConS
              (mktGlobal_upd hI.mktGlobal (hI.mktGlobal kM m hM)) (mktFrz_upd hM rfl) hOut
          | startWindDown kM =>
            obtain ⟨m, hM, _, _, rfl⟩ := hOp
            have hG0 := hI.mktGlobal kM m hM
            exact stepPost_nonOut hD0 hV0 hD0 hV0 (Nat.le_refl _)
              ⟨hI.singleDex, hI.dexBacked, mktGlobal_upd hI.mktGlobal ⟨hG0.1, hG0.2.1, hG0.2.2.1,
                hG0.2.2.2.1, hG0.2.2.2.2.1, fun h => nomatch (show STATUS_WINDDOWN = STATUS_RESOLVED from h)⟩⟩
              ⟨dexFrz_refl w, mktFrz_upd hM rfl⟩
    | admin hAdm hSingle =>
      cases hAdm with
      | mk hOp =>
        cases ‹AbstractAdminOp› with
        | initDex kD _ _ _ _ _ =>
          obtain ⟨hNoD, _, _, rfl⟩ := hOp
          obtain rfl : kD = dexKey := hSingle kD _ (mapUpdate_self ..)
          exact nomatch hNoD.symm.trans hD0
        | createMarket kD _ _ =>
          obtain ⟨d, hD, hNoM, _, _, _, _, _, hMInv, rfl⟩ := hOp
          obtain rfl := hI.singleDex kD d hD
          obtain rfl := Option.some.inj (hD.symm.trans hD0)
          exact stepPost_nonOut hD0 hV0 (mapUpdate_self ..) hV0 (Nat.le_refl _)
            ⟨hSingle, ⟨_, vBal0, mapUpdate_self .., hCon0, hV0, hVLe0, hQ0, hVP0⟩,
              mktGlobal_upd hI.mktGlobal hMInv⟩ ⟨dexFrz_upd hD rfl rfl, mktFrz_insert hNoM⟩
        | createPortfolio _ _ _ =>
          obtain ⟨_, _, _, rfl⟩ := hOp
          exact stepPost_pflOnly hI
        | updateOracle kM _ =>
          obtain ⟨m, hM, _, _, _, _, _, _, _, _, _, hFrz, hMInv, _, rfl⟩ := hOp
          exact stepPost_nonOut hD0 hV0 hD0 hV0 (Nat.le_refl _)
            ⟨hI.singleDex, hI.dexBacked, mktGlobal_upd hI.mktGlobal (hMInv (hI.mktGlobal kM m hM))⟩
            ⟨dexFrz_refl w, mktFrz_upd hM hFrz⟩
        | claimReward kD kM kT kV amt =>
          have hOut : IsOutflowStep w w' := Or.inr (Or.inr (Or.inr (Or.inl ⟨kD, kM, kT, kV, amt, hOp⟩)))
          obtain ⟨d, m, _, _, hD, hM, hV, _, hDV, hNe, _, _, hVLe, _, _, hConS, rfl⟩ := hOp
          obtain rfl := hI.singleDex kD d hD
          exact stepPost_wd hI hD hV hDV hNe hVLe rfl rfl rfl rfl rfl hConS
            (mktGlobal_upd hI.mktGlobal (hI.mktGlobal kM m hM)) (mktFrz_upd hM rfl) hOut
  | maint hM =>
    obtain ⟨op, hOp⟩ := hM
    cases op with
    | setPortfolioMatcher _ _ _ =>
      obtain ⟨_, _, _, rfl⟩ := hOp
      exact stepPost_pflOnly hI
    | closePortfolio _ _ =>
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hOp
      exact stepPost_pflOnly hI
    | closeMarket _ =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hOp
      exact stepPost_nonOut hD0 hV0 hD0 hV0 (Nat.le_refl _)
        ⟨hI.singleDex, hI.dexBacked, mktGlobal_remove hI.mktGlobal⟩ ⟨dexFrz_refl w, mktFrz_remove⟩
    | clearDeadLeg kD kM _ =>
      obtain ⟨d, m, _, _, _, _, hD, hM, _, _, _, _, _, _, _, hKeep, _, rfl⟩ := hOp
      obtain rfl := hI.singleDex kD d hD
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      obtain ⟨hMI', hFrz, hQ, hVP, hVB, hCon'⟩ := hKeep (hI.mktGlobal kM m hM) hCon0
      exact stepPost_dexMkt hI hD hM hCon' hQ hVP hVB hMI' hFrz rfl rfl rfl
  | trade hT =>
    obtain ⟨op, hOp⟩ := hT
    cases op with
    | refreshLeg kD kM _ =>
      obtain ⟨d, _, m, _, _, _, hD, hM, _, _, _, hK, _, _, _, _, rfl⟩ := hOp
      obtain rfl := hI.singleDex kD d hD
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      obtain ⟨hMI', hFrz, hQ, hVP, hVB, hCon'⟩ := hK (hI.mktGlobal kM m hM) hCon0
      exact stepPost_dexMkt hI hD hM hCon' hQ hVP hVB hMI' hFrz rfl rfl rfl
    | trade kD kM _ _ =>
      obtain ⟨d, _, m, _, _, _, _, _, hD, hM, _, _, _, _, hDP, hMP, _, _, _, _, rfl⟩ := hOp
      obtain rfl := hI.singleDex kD d hD
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      exact stepPost_dexMkt hI hD hM (hDP.2.2.2.2 hCon0) hDP.2.1 hDP.2.2.1 hDP.2.2.2.1
        (hMP.2.2.2.2.2.2.2 (hI.mktGlobal kM m hM)) hMP.2.2.2.2.2.2.1 rfl rfl rfl
    | liquidate kD kM kV kVa isTk fee =>
      have hOut : IsOutflowStep w w' := Or.inr (Or.inr (Or.inr (Or.inr ⟨kD, kM, kV, kVa, isTk, fee, hOp⟩)))
      obtain ⟨d, d', m, m', _, _, _, spl', hD, hM, _, _, _, hDV, hK, _, _, _, hSpl, _, rfl⟩ := hOp
      obtain rfl := hI.singleDex kD d hD
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      obtain ⟨hMI', hCon', hFrz, hQ, hVP, hVB⟩ := hK (hI.mktGlobal kM m hM) hCon0
      refine ⟨⟨singleDex_upd hI.singleDex, ?_, mktGlobal_upd hI.mktGlobal hMI'⟩,
        ⟨dexFrz_upd hD hQ hVP, mktFrz_upd hM hFrz⟩, fun hNot => absurd hOut hNot⟩
      rcases hSpl with ⟨hZ, hSEq⟩ | ⟨_, _, vB, _, hNe, hV, _, _, _, hSEq⟩
      · refine ⟨d', vBal0, mapUpdate_self .., hCon', ?_, ?_, hQ.trans hQ0, hVP.trans hVP0⟩
        · dsimp only
          rw [hSEq, hVP]
          exact hV0
        · rw [hZ] at hVB
          have hZero : (0 : UInt64).toNat = 0 := rfl
          omega
      · obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
        refine ⟨d', vB - fee.toNat, mapUpdate_self .., hCon', ?_, by omega, hQ.trans hQ0, hVP.trans hVP0⟩
        dsimp only
        rw [hSEq, hVP, hDV, mapUpdate_ne _ _ (Ne.symm hNe), mapUpdate_self]
    | tradeWithMatcher kD _ _ kC _ =>
      obtain ⟨d, d', _, _, _, _, mktUpds, spl', hD, _, _, _, _, hCNone, hSplNe, hDP, _, _,
        rfl, hNd, hMkts, rfl⟩ := hOp
      obtain rfl := hI.singleDex kD d hD
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      have hV' : spl' d'.vaultPda = some vBal0 := by
        rw [hDP.2.2.1, hSplNe d.vaultPda (fun eq => nomatch ((eq ▸ hV0).symm.trans hCNone))]
        exact hV0
      have hMkts' : ∀ kv ∈ mktUpds, ∃ m, w.markets kv.1 = some m ∧ TypedTradeWire3.MktPres m kv.2 :=
        fun kv hkv => by
          obtain ⟨m, hm, hMP, _, _⟩ := hMkts kv hkv
          exact ⟨m, hm, hMP⟩
      exact stepPost_nonOut hD0 hV0 (mapUpdate_self ..) hV' (Nat.le_refl _)
        ⟨singleDex_upd hI.singleDex, ⟨d', vBal0, mapUpdate_self .., hDP.2.2.2.2 hCon0,
          hV', hDP.2.2.2.1 ▸ hVLe0, hDP.2.1.trans hQ0, hDP.2.2.1.trans hVP0⟩,
          mktGlobal_updList hI.mktGlobal hNd hMkts'⟩
        ⟨dexFrz_upd hD hDP.2.1 hDP.2.2.1, mktFrz_updList hNd hMkts'⟩

/-! ## 3. Three-Line Lift to Arbitrary Compiled 21-Opcode `AccountDb` Traces & Non-Vacuity -/

/-- **Compiled 21-Op Trace Tier-A Theorem**: lifts `TierAInv` across arbitrary compiled
    `AccountDb` traces of ALL 21 Core opcodes in 3 lines via `sim_lifts_inv`. -/
theorem compiled_core21_trace_tierA (progId dexKey qMint vPda : Pubkey) (hCpi : VerifyCpiHandler)
    {c₀ cₙ : AccountDb} {w₀ : AbstractWorld}
    (hR₀ : AbsRel progId c₀ w₀) (hI₀ : TierAInv dexKey qMint vPda w₀)
    (hTr : AbstractTrace (CompiledCore21Step progId dexKey hCpi) c₀ cₙ) :
    ∃ wₙ, AbsRel progId cₙ wₙ ∧ TierAInv dexKey qMint vPda wₙ :=
  sim_lifts_inv (compiled_core21_refines progId dexKey hCpi)
    (fun w w' hI hS => (abstractCore21Step_tierA dexKey qMint vPda w w' hI hS).1) hR₀ hI₀ hTr

/-- **Compiled 21-Op Step Frozen Rules & Outflow Characterization** (Promises 2 & 3). -/
theorem compiled_core21_step_frozen_and_outflow (progId dexKey qMint vPda : Pubkey)
    (hCpi : VerifyCpiHandler) {c c' : AccountDb} {w : AbstractWorld}
    (hR : AbsRel progId c w) (hI : TierAInv dexKey qMint vPda w)
    (hStep : CompiledCore21Step progId dexKey hCpi c c') :
    ∃ w', AbsRel progId c' w' ∧ TierAStepPost dexKey qMint vPda w w' := by
  obtain ⟨w', hR', hA⟩ := compiled_core21_refines progId dexKey hCpi c c' w hR hStep
  exact ⟨w', hR', abstractCore21Step_tierA dexKey qMint vPda w w' hI hA⟩

/-- Concrete non-vacuity witness: `TierAInv` holds on `witnessWorld`. -/
theorem core21_tierA_witness_inv :
    TierAInv witnessDexKey (dexOf witnessDexAcct).quoteMint (dexOf witnessDexAcct).vaultPda witnessWorld where
  singleDex := fun k d hd => by
    dsimp only [witnessWorld] at hd
    by_cases h : k = witnessDexKey
    · exact h
    · simp [h] at hd
  dexBacked := ⟨dexOf witnessDexAcct, 0, by simp [witnessWorld], witness_dex_ok.2.1,
    by simp [witnessWorld, witness_dex_ok.2.2.1],
    by rw [witness_dex_ok.2.2.2.1]
       exact Nat.zero_le _, rfl, rfl⟩
  mktGlobal := fun _ _ hm => nomatch hm

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCore21TierA."

end Percolator.Verify.AbstractCore21TierA
