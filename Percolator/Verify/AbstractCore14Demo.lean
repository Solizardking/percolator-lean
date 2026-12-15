/-
  Percolator.Verify.AbstractCore14Demo
  Milestone M5 Two-Tier Refinement Demo (14 Core Opcodes Refined!):
  1. Combines `AbstractCore9Step` (Op 6/7/8/9/14/16/17/24/25) and `AbstractAdminStep`
     (Op 0/1/2/3/21) into `AbstractCore14Step` and lifts `CompiledCore14Step ⊑ AbstractCore14Step`.
  2. Proves in pure Layer-2 math (ZERO `SvmState`, ZERO `ByteArray`, ZERO pointers) that
     ALL 14 Core opcodes preserve `AbstractVaultBackingInv14` across the full DEX lifecycle
     (empty pre-genesis -> `InitDex` -> dynamic `CreateMarket`/`CreatePortfolio` -> live vault,
     pool, oracle, wind-down, resolve, claim, and reward-claim ops).
  3. Lifts to arbitrary compiled `AccountDb` traces in 3 lines via `sim_lifts_inv`.
  4. Non-vacuity witnesses on BOTH empty pre-genesis and `AbstractCoreWitness.witnessWorld`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCorePoolInv
import Percolator.Verify.AbstractCorePoolDemo
import Percolator.Verify.AbstractCoreAdminOps
import Percolator.Verify.AbstractCoreWitness

namespace Percolator.Verify.AbstractCore14Demo

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractCorePoolOps Percolator.Verify.AbstractCorePoolInv
open Percolator.Verify.AbstractCorePoolDemo Percolator.Verify.AbstractCoreAdminOps
open Percolator.Verify.AbstractCoreWitness

/-! ## 1. Combined 14-Opcode Step Relations & Forward Simulation -/

/-- Combined 14-opcode Layer-2 abstract step relation (Ops 0, 1, 2, 3, 6, 7, 8, 9, 14, 16, 17, 21, 24, 25). -/
inductive AbstractCore14Step (dexKey : Pubkey) : AbstractWorld → AbstractWorld → Prop where
  | core9 {w w' : AbstractWorld} : AbstractCore9Step w w' → AbstractCore14Step dexKey w w'
  | admin {w w' : AbstractWorld} : AbstractAdminStep w w' → AbstractCore14Step dexKey w w'

/-- Combined 14-opcode compiled concrete step relation over `AccountDb`. -/
inductive CompiledCore14Step (progId dexKey : Pubkey) (hCpi : VerifyCpiHandler) :
    AccountDb → AccountDb → Prop where
  | core9 {c c' : AccountDb} : CompiledCore9Step progId hCpi c c' → CompiledCore14Step progId dexKey hCpi c c'
  | admin {c c' : AccountDb} : CompiledAdminSliceStep progId hCpi c c' → CompiledCore14Step progId dexKey hCpi c c'

/-- Master Layer-1 forward simulation across all 14 refined Core opcodes. -/
theorem compiled_core14_refines (progId dexKey : Pubkey) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel progId) (CompiledCore14Step progId dexKey hCpi) (AbstractCore14Step dexKey) := by
  intro c c' w hR hStep
  cases hStep with
  | core9 hC9 =>
    obtain ⟨w', hR', hA⟩ := compiled_core9_refines progId hCpi c c' w hR hC9
    exact ⟨w', hR', .core9 hA⟩
  | admin hAdm =>
    obtain ⟨w', hR', hA⟩ := compiled_admin_slice_refines progId hCpi c c' w hR hAdm
    exact ⟨w', hR', .admin hA⟩

/-! ## 2. Dynamic-Registry Vault Backing Invariant & Pure Layer-2 Helpers -/

/-- Full-lifecycle Layer-2 vault backing & pool conservation invariant (pre-genesis or post-genesis
    with dynamically growing portfolio & market registries). -/
def AbstractVaultBackingInv14 (dexKey : Pubkey) (w : AbstractWorld) : Prop :=
  ((∀ k, w.dex k = none) ∧ (∀ k, w.markets k = none) ∧ (∀ k, w.portfolios k = none)) ∨
  ∃ pflKeys mktKeys : List Pubkey,
    AbstractVaultBackingInv dexKey pflKeys mktKeys w ∧
    (∀ k ∈ pflKeys, (w.portfolios k).isSome) ∧
    (∀ k ∈ mktKeys, (w.markets k).isSome)

private theorem isSome_mapUpdate {α : Type} {f : Pubkey → Option α} {k0 k : Pubkey} {v : α}
    (h : (f k).isSome) : (mapUpdate f k0 v k).isSome := by
  by_cases hEq : k = k0
  · subst hEq
    rw [mapUpdate_self]
    rfl
  · rw [mapUpdate_ne _ _ hEq]
    exact h

private theorem core9_preserves_isSome {w w' : AbstractWorld} {pflKeys mktKeys : List Pubkey}
    (hP : ∀ k ∈ pflKeys, (w.portfolios k).isSome) (hM : ∀ k ∈ mktKeys, (w.markets k).isSome)
    (hStep : AbstractCore9Step w w') :
    (∀ k ∈ pflKeys, (w'.portfolios k).isSome) ∧ (∀ k ∈ mktKeys, (w'.markets k).isSome) := by
  cases hStep with
  | core hCore =>
    obtain ⟨op, hOp⟩ := hCore
    cases op with
    | depositCollateral _ _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
                                     exact ⟨fun k hk => isSome_mapUpdate (hP k hk), hM⟩
    | withdrawCollateral _ _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
                                      exact ⟨fun k hk => isSome_mapUpdate (hP k hk), hM⟩
    | resolveMarket _ _ => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
                           exact ⟨hP, fun k hk => isSome_mapUpdate (hM k hk)⟩
    | claimResolved _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
      exact ⟨fun k hk => isSome_mapUpdate (hP k hk), fun k hk => isSome_mapUpdate (hM k hk)⟩
  | pool hPool =>
    cases hPool with
    | mk hOp =>
      cases ‹AbstractPoolOp› with
      | depositInsurance _ _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
                                      exact ⟨hP, fun k hk => isSome_mapUpdate (hM k hk)⟩
      | withdrawInsurance _ _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
                                       exact ⟨hP, fun k hk => isSome_mapUpdate (hM k hk)⟩
      | depositBuffer _ _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
                                   exact ⟨hP, fun k hk => isSome_mapUpdate (hM k hk)⟩
      | withdrawBuffer _ _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
                                    exact ⟨hP, fun k hk => isSome_mapUpdate (hM k hk)⟩
      | startWindDown _ => obtain ⟨_, _, _, _, rfl⟩ := hOp
                           exact ⟨hP, fun k hk => isSome_mapUpdate (hM k hk)⟩

private theorem sumMap_cons_zero {α : Type} {f : Pubkey → Option α} {g : α → Nat}
    {ks : List Pubkey} {k : Pubkey} {v : α} (hNotMem : k ∉ ks) (hZero : g v = 0) :
    sumMap (mapUpdate f k v) g (k :: ks) = sumMap f g ks := by
  unfold sumMap
  simp only [List.map_cons, List.sum_cons, mapUpdate_self, Option.elim, hZero, Nat.zero_add]
  exact congrArg List.sum (List.map_congr_left fun x hx => by
    have hne : x ≠ k := fun eq => hNotMem (eq ▸ hx)
    rw [mapUpdate_ne _ _ hne])

private theorem not_mem_of_none {α : Type} {f : Pubkey → Option α} {ks : List Pubkey} {k : Pubkey}
    (hSome : ∀ x ∈ ks, (f x).isSome) (hNone : f k = none) : k ∉ ks := fun hMem => by
  have h := hSome k hMem
  rw [hNone] at h
  cases h

private theorem core9_impossible_preGenesis {w w' : AbstractWorld}
    (hD : ∀ k, w.dex k = none) (hM : ∀ k, w.markets k = none) (hStep : AbstractCore9Step w w') : False := by
  cases hStep with
  | core hCore =>
    obtain ⟨op, hOp⟩ := hCore
    cases op with
    | depositCollateral kD _ _ _ _ => obtain ⟨_, _, _, _, hd, _⟩ := hOp
                                      exact nomatch (hD kD).symm.trans hd
    | withdrawCollateral kD _ _ _ _ => obtain ⟨_, _, _, _, hd, _⟩ := hOp
                                       exact nomatch (hD kD).symm.trans hd
    | resolveMarket kD _ => obtain ⟨_, _, _, _, hd, _⟩ := hOp
                            exact nomatch (hD kD).symm.trans hd
    | claimResolved kD _ _ _ _ => obtain ⟨_, _, _, _, _, _, hd, _⟩ := hOp
                                  exact nomatch (hD kD).symm.trans hd
  | pool hPool =>
    cases hPool with
    | mk hOp =>
      cases ‹AbstractPoolOp› with
      | depositInsurance kD _ _ _ _ => obtain ⟨_, _, _, _, hd, _⟩ := hOp
                                       exact nomatch (hD kD).symm.trans hd
      | withdrawInsurance kD _ _ _ _ => obtain ⟨_, _, _, _, hd, _⟩ := hOp
                                        exact nomatch (hD kD).symm.trans hd
      | depositBuffer kD _ _ _ _ => obtain ⟨_, _, _, _, hd, _⟩ := hOp
                                    exact nomatch (hD kD).symm.trans hd
      | withdrawBuffer kD _ _ _ _ => obtain ⟨_, _, _, _, hd, _⟩ := hOp
                                     exact nomatch (hD kD).symm.trans hd
      | startWindDown kM => obtain ⟨_, hm, _⟩ := hOp
                            exact nomatch (hM kM).symm.trans hm

/-! ## 3. Pure Layer-2 Preservation Proof for All 14 Core Opcodes -/

/-- All 14 refined Core opcodes preserve `AbstractVaultBackingInv14` (pure Layer-2 math). -/
theorem abstractCore14Step_preserves_vaultBackingInv (dexKey : Pubkey) (w w' : AbstractWorld)
    (hI : AbstractVaultBackingInv14 dexKey w) (hStep : AbstractCore14Step dexKey w w')
    (hSingle : ∀ k d, w'.dex k = some d → k = dexKey) :
    AbstractVaultBackingInv14 dexKey w' := by
  rcases hI with ⟨hNoD, hNoM, hNoP⟩ | ⟨pflKeys, mktKeys, hI, hPSome, hMSome⟩
  · cases hStep with
    | core9 hC9 => exact absurd (core9_impossible_preGenesis hNoD hNoM hC9) id
    | admin hAdm =>
      cases hAdm with
      | mk hOp =>
        cases ‹AbstractAdminOp› with
        | initDex kD kV kM bump dec freeze =>
          obtain ⟨_, _, _, rfl⟩ := hOp
          obtain rfl : kD = dexKey := hSingle kD _ (mapUpdate_self ..)
          refine Or.inr ⟨[], [], ⟨hSingle, List.nodup_nil, List.nodup_nil,
            (fun k _ hp _ => nomatch (hNoP k).symm.trans hp),
            (fun k _ hm _ => nomatch (hNoM k).symm.trans hm),
            ⟨_, 0, mapUpdate_self .., (rfl : (0 : Nat) = 0), mapUpdate_self .., Nat.zero_le _, rfl, rfl, rfl⟩⟩,
            (fun _ h => by cases h), (fun _ h => by cases h)⟩
        | createMarket kD _ _ => obtain ⟨_, hd, _⟩ := hOp
                                 exact nomatch (hNoD kD).symm.trans hd
        | createPortfolio kD _ _ => obtain ⟨_, hd, _⟩ := hOp
                                    exact nomatch (hNoD kD).symm.trans hd
        | updateOracle kM _ => obtain ⟨_, hm, _⟩ := hOp
                               exact nomatch (hNoM kM).symm.trans hm
        | claimReward kD _ _ _ _ => obtain ⟨_, _, _, _, hd, _⟩ := hOp
                                    exact nomatch (hNoD kD).symm.trans hd
  · cases hStep with
    | core9 hC9 =>
      obtain ⟨hPS', hMS'⟩ := core9_preserves_isSome hPSome hMSome hC9
      exact Or.inr ⟨pflKeys, mktKeys, abstractCore9Step_preserves_vaultBackingInv dexKey pflKeys mktKeys w w' hI hC9,
        hPS', hMS'⟩
    | admin hAdm =>
      obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hCap0, hIns0, hBuf0⟩ := hI.dexBacked
      cases hAdm with
      | mk hOp =>
        cases ‹AbstractAdminOp› with
        | initDex kD _ _ _ _ _ =>
          obtain ⟨hNoD, _, _, rfl⟩ := hOp
          obtain rfl : kD = dexKey := hSingle kD _ (mapUpdate_self ..)
          exact nomatch hNoD.symm.trans hD0
        | createMarket kD kM mNew =>
          obtain ⟨d, hD, hNoM, _, _, hInsZ, hBufZ, _, _, rfl⟩ := hOp
          obtain rfl := hI.singleDex kD d hD
          obtain rfl := Option.some.inj (hD.symm.trans hD0)
          have hNotM := not_mem_of_none hMSome hNoM
          refine Or.inr ⟨pflKeys, kM :: mktKeys, ⟨hSingle, hI.nodupPfls, List.nodup_cons.mpr ⟨hNotM, hI.nodupMkts⟩,
            hI.trackedPfls, fun k m hm hmd => by
              dsimp only at hm
              by_cases hk : k = kM
              · exact hk ▸ List.mem_cons_self
              · rw [mapUpdate_ne _ _ hk] at hm
                exact List.mem_cons_of_mem kM (hI.trackedMkts k m hm hmd),
            ⟨{ d with nextMarketId := d.nextMarketId + 1 }, vBal0, mapUpdate_self .., hCon0, hV0, hVLe0, hCap0,
              (sumMap_cons_zero (g := fun m : Market => m.insurance.toNat)
                hNotM (congrArg UInt64.toNat hInsZ)).trans hIns0,
              (sumMap_cons_zero (g := fun m : Market => m.buffer.toNat)
                hNotM (congrArg UInt64.toNat hBufZ)).trans hBuf0⟩⟩,
            hPSome, fun k hk => by
              dsimp only
              rcases List.mem_cons.mp hk with rfl | hTl
              · rw [mapUpdate_self]
                rfl
              · exact isSome_mapUpdate (hMSome k hTl)⟩
        | createPortfolio kD kP kOwn =>
          obtain ⟨d, hD, hNoP, rfl⟩ := hOp
          obtain rfl := hI.singleDex kD d hD
          have hNotP := not_mem_of_none hPSome hNoP
          refine Or.inr ⟨kP :: pflKeys, mktKeys, ⟨hI.singleDex, List.nodup_cons.mpr ⟨hNotP, hI.nodupPfls⟩, hI.nodupMkts,
            fun k p hp hpd => by
              dsimp only at hp
              by_cases hk : k = kP
              · exact hk ▸ List.mem_cons_self
              · rw [mapUpdate_ne _ _ hk] at hp
                exact List.mem_cons_of_mem kP (hI.trackedPfls k p hp hpd),
            hI.trackedMkts, ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0,
              (sumMap_cons_zero (g := fun q : PortfolioState => q.hdr.capital.toNat + q.hdr.totalLockedMm.toNat)
                hNotP rfl).trans hCap0, hIns0, hBuf0⟩⟩,
            fun k hk => by
              dsimp only
              rcases List.mem_cons.mp hk with rfl | hTl
              · rw [mapUpdate_self]
                rfl
              · exact isSome_mapUpdate (hPSome k hTl), hMSome⟩
        | updateOracle kM mNew =>
          obtain ⟨m, hM, _, _, _, hDexEq, _, hInsEq, hBufEq, _, _, _, _, _, rfl⟩ := hOp
          have hEq {g : Market → Nat} (hg : g mNew = g m) :
              sumMap (mapUpdate w.markets kM mNew) g mktKeys = sumMap w.markets g mktKeys := by
            by_cases hMem : kM ∈ mktKeys
            · have := sumMap_upd (g := g) (v' := mNew) hI.nodupMkts hMem hM
              omega
            · unfold sumMap
              exact congrArg List.sum (List.map_congr_left fun x hx => by
                have hne : x ≠ kM := fun h => hMem (h ▸ hx)
                rw [mapUpdate_ne _ _ hne])
          exact Or.inr ⟨pflKeys, mktKeys, ⟨hI.singleDex, hI.nodupPfls, hI.nodupMkts, hI.trackedPfls,
            tracked_upd hI.trackedMkts hM hDexEq,
            ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hCap0,
              (hEq (congrArg UInt64.toNat hInsEq)).trans hIns0,
              (hEq (congrArg UInt64.toNat hBufEq)).trans hBuf0⟩⟩,
            hPSome, fun k hk => isSome_mapUpdate (hMSome k hk)⟩
        | claimReward kD kM _ _ amt =>
          obtain ⟨d, m, _, _, hD, hM, hV, hMD, hDV, hNe, _, _, hVLe, _, _, hConS, rfl⟩ := hOp
          obtain rfl := hI.singleDex kD d hD
          obtain rfl := Option.some.inj (hD.symm.trans hD0)
          obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
          have h2 := u64_sub_nat hVLe
          exact Or.inr ⟨pflKeys, mktKeys,
            inv_of_mkt_step hI hD hM hMD rfl (hConS hCon0)
              (by dsimp only
                  rw [hDV, mapUpdate_ne _ _ (Ne.symm hNe), mapUpdate_self])
              (by dsimp only
                  omega) hCap0 rfl rfl,
            hPSome, fun k hk => isSome_mapUpdate (hMSome k hk)⟩

/-! ## 4. Three-Line Lift to Arbitrary Compiled `AccountDb` Traces -/

/-- **Compiled 14-Op Trace Vault Backing Theorem**: `AbstractVaultBackingInv14` holds across
    arbitrary single-DEX compiled `AccountDb` traces of all 14 Core opcodes — lifted via `sim_lifts_inv`. -/
theorem compiled_core14_trace_vaultBackingInv (progId dexKey : Pubkey) (hCpi : VerifyCpiHandler)
    {c₀ cₙ : AccountDb} {w₀ : AbstractWorld}
    (hR₀ : AbsRel progId c₀ w₀) (hI₀ : AbstractVaultBackingInv14 dexKey w₀)
    (hTr : AbstractTrace (fun c₁ c₂ => CompiledCore14Step progId dexKey hCpi c₁ c₂ ∧
      ∀ k a, c₂.accts k = some a → IsDexAcct progId a → k = dexKey) c₀ cₙ) :
    ∃ wₙ, AbsRel progId cₙ wₙ ∧ AbstractVaultBackingInv14 dexKey wₙ :=
  sim_lifts_inv (AStep := fun w₁ w₂ => AbstractCore14Step dexKey w₁ w₂ ∧ ∀ k d, w₂.dex k = some d → k = dexKey)
    (CStep := fun c₁ c₂ => CompiledCore14Step progId dexKey hCpi c₁ c₂ ∧
      ∀ k a, c₂.accts k = some a → IsDexAcct progId a → k = dexKey)
    (fun _ _ _ hR hS => let ⟨w', hR', hA⟩ := compiled_core14_refines progId dexKey hCpi _ _ _ hR hS.1
      ⟨w', hR', hA, fun k d hd => hS.2 k _ ((hR'.dexRel k d).mp hd).choose_spec.1
        ((hR'.dexRel k d).mp hd).choose_spec.2.1⟩)
    (fun w w' hI hS => abstractCore14Step_preserves_vaultBackingInv dexKey w w' hI hS.1 hS.2) hR₀ hI₀ hTr

/-! ## 5. Concrete Non-Vacuity Witnesses (Pre-Genesis & Post-Genesis) -/

/-- Pre-genesis empty world satisfies `AbstractVaultBackingInv14` for any `dexKey`. -/
theorem core14_demo_empty_vaultBackingInv (dexKey : Pubkey) :
    AbstractVaultBackingInv14 dexKey
      { slot := 0, dex := fun _ => none, markets := fun _ => none
        portfolios := fun _ => none, splBalances := fun _ => none } :=
  Or.inl ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Post-genesis concrete `witnessWorld` satisfies `AbstractVaultBackingInv14`. -/
theorem core14_demo_witness_vaultBackingInv :
    AbstractVaultBackingInv14 witnessDexKey witnessWorld :=
  Or.inr ⟨[], [], pool_demo_witness_vaultBackingInv, (fun _ h => by cases h), (fun _ h => by cases h)⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCore14Demo."

end Percolator.Verify.AbstractCore14Demo
