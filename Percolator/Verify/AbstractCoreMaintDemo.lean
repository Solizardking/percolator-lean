/-
  Percolator.Verify.AbstractCoreMaintDemo
  Milestone M6a Two-Tier Refinement Demo for Core Maintenance Ops (Op 22, Op 15, Op 13):
  1. Proves in pure Layer-2 math (ZERO `SvmState`, ZERO `ByteArray`, ZERO pointers) that
     `AbstractMaintStep` preserves `AbstractMaintInv` (`DexBucketsConserved`,
     `splVault ≥ dex.vaultBalance`, `MktGlobalInv`) AND `FrozenMarketsPreserved`.
  2. Proves in pure Layer-2 math that Op 22 (`setPortfolioMatcher`) and Op 15
     (`closePortfolio`, `closeMarket`) also preserve `AbstractVaultBackingInv`.
  3. Lifts to arbitrary compiled `AccountDb` traces via `sim_lifts_inv`.
  4. Concrete non-vacuity witness on `AbstractCoreWitness.witnessWorld`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreMaintBridge
import Percolator.Verify.AbstractCoreMaintOps
import Percolator.Verify.AbstractCorePoolInv
import Percolator.Verify.AbstractCoreWitness
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreMaintDemo

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreMaintBridge
open Percolator.Verify.AbstractCoreMaintOps Percolator.Verify.AbstractCorePoolInv
open Percolator.Verify.AbstractCoreWitness

/-! ## 1. Pure Layer-2 Maintenance Invariant & Frozen-Market Preservation -/

/-- Pure Layer-2 maintenance invariant: unique DEX, every live market satisfies
    `MktGlobalInv`, DEX 5-bucket conservation holds, and SPL vault backs `dex.vaultBalance`. -/
structure AbstractMaintInv (dexKey : Pubkey) (w : AbstractWorld) : Prop where
  singleDex : ∀ k d, w.dex k = some d → k = dexKey
  mktGlobal : ∀ k m, w.markets k = some m → MktGlobalInv m
  dexBacked : ∃ d vBal,
    w.dex dexKey = some d ∧ DexBucketsConserved d ∧
    w.splBalances d.vaultPda = some vBal ∧ d.vaultBalance.toNat ≤ vBal

/-- Frozen market parameters are immutable across every surviving market. -/
def FrozenMarketsPreserved (w₀ w : AbstractWorld) : Prop :=
  ∀ k m₀ m, w₀.markets k = some m₀ → w.markets k = some m →
    mktFrozenFields m = mktFrozenFields m₀

/-- Pure Layer-2 proof: `AbstractMaintStep` preserves `AbstractMaintInv`. -/
theorem abstractMaintStep_preserves_maintInv (dexKey : Pubkey) (w w' : AbstractWorld)
    (hI : AbstractMaintInv dexKey w) (hStep : AbstractMaintStep w w') :
    AbstractMaintInv dexKey w' := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0⟩ := hI.dexBacked
  obtain ⟨op, hOp⟩ := hStep
  cases op with
  | setPortfolioMatcher _ _ _ =>
    obtain ⟨_, _, _, rfl⟩ := hOp
    exact ⟨hI.singleDex, hI.mktGlobal, hI.dexBacked⟩
  | closePortfolio _ _ =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hOp
    exact ⟨hI.singleDex, hI.mktGlobal, hI.dexBacked⟩
  | closeMarket kM =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hOp
    refine ⟨hI.singleDex, fun k m hm => ?_, hI.dexBacked⟩
    dsimp only at hm
    by_cases hEq : k = kM
    · subst hEq
      rw [mapRemove_self] at hm
      cases hm
    · rw [mapRemove_ne _ hEq] at hm
      exact hI.mktGlobal k m hm
  | clearDeadLeg kD kM _ =>
    obtain ⟨d, m, _, d', m', _, hD, hM, _, _, _, _, _, _, _, hKeep, _, _, rfl⟩ := hOp
    obtain rfl := hI.singleDex kD d hD
    obtain rfl := Option.some.inj (hD.symm.trans hD0)
    obtain ⟨hMI', _, _, hVP', hVB', hCon'⟩ := hKeep (hI.mktGlobal kM m hM) hCon0
    refine ⟨singleDex_upd hI.singleDex, fun k mk hmk => ?_,
      ⟨d', vBal0, mapUpdate_self .., hCon', hVP' ▸ hV0, hVB' ▸ hVLe0⟩⟩
    dsimp only at hmk
    by_cases hEq : k = kM
    · subst hEq
      rw [mapUpdate_self] at hmk
      cases hmk
      exact hMI'
    · rw [mapUpdate_ne _ _ hEq] at hmk
      exact hI.mktGlobal k mk hmk

/-- Pure Layer-2 proof: `AbstractMaintStep` preserves `AbstractMaintInv ∧ FrozenMarketsPreserved`. -/
theorem abstractMaintStep_preserves_frozen (dexKey : Pubkey) (w₀ w w' : AbstractWorld)
    (hI : AbstractMaintInv dexKey w ∧ FrozenMarketsPreserved w₀ w)
    (hStep : AbstractMaintStep w w') :
    AbstractMaintInv dexKey w' ∧ FrozenMarketsPreserved w₀ w' := by
  refine ⟨abstractMaintStep_preserves_maintInv dexKey w w' hI.1 hStep, ?_⟩
  obtain ⟨d0, _, hD0, hCon0, _, _⟩ := hI.1.dexBacked
  obtain ⟨op, hOp⟩ := hStep
  cases op with
  | setPortfolioMatcher _ _ _ =>
    obtain ⟨_, _, _, rfl⟩ := hOp
    exact hI.2
  | closePortfolio _ _ =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hOp
    exact hI.2
  | closeMarket kM =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hOp
    intro k m₀ m hm₀ hm
    dsimp only at hm
    by_cases hEq : k = kM
    · subst hEq
      rw [mapRemove_self] at hm
      cases hm
    · rw [mapRemove_ne _ hEq] at hm
      exact hI.2 k m₀ m hm₀ hm
  | clearDeadLeg kD kM _ =>
    obtain ⟨d, m, _, d', m', _, hD, hM, _, _, _, _, _, _, _, hKeep, _, _, rfl⟩ := hOp
    obtain rfl := hI.1.singleDex kD d hD
    obtain rfl := Option.some.inj (hD.symm.trans hD0)
    obtain ⟨_, hFrz, _, _, _, _⟩ := hKeep (hI.1.mktGlobal kM m hM) hCon0
    intro k m₀ mk hm₀ hmk
    dsimp only at hmk
    by_cases hEq : k = kM
    · subst hEq
      rw [mapUpdate_self] at hmk
      cases hmk
      exact hFrz.trans (hI.2 k m₀ m hm₀ hM)
    · rw [mapUpdate_ne _ _ hEq] at hmk
      exact hI.2 k m₀ mk hm₀ hmk

/-! ## 2. Pure Layer-2 `AbstractVaultBackingInv` Preservation for Op 22 & Op 15 -/

private theorem sumMap_remove_zero {α : Type} {f : Pubkey → Option α} {g : α → Nat}
    {ks : List Pubkey} {k : Pubkey} {v : α}
    (hOld : f k = some v) (hZero : g v = 0) :
    sumMap (mapRemove f k) g ks = sumMap f g ks := by
  unfold sumMap
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  by_cases hEq : x = k
  · subst hEq
    rw [mapRemove_self, hOld]
    exact hZero.symm
  · rw [mapRemove_ne _ hEq]

/-- Op 22 (`setPortfolioMatcher`) and Op 15 (`closePortfolio`, `closeMarket`) preserve
    `AbstractVaultBackingInv` in pure Layer-2 math. -/
theorem maintSimple_preserves_vaultBackingInv (dexKey : Pubkey)
    (pflKeys mktKeys : List Pubkey) (w w' : AbstractWorld)
    (hI : AbstractVaultBackingInv dexKey pflKeys mktKeys w)
    {op : AbstractMaintOp} (hSimple : ∀ kD kM kP, op ≠ .clearDeadLeg kD kM kP)
    (hOp : AbstractMaintOpStep op w w') :
    AbstractVaultBackingInv dexKey pflKeys mktKeys w' := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hCap0, hIns0, hBuf0⟩ := hI.dexBacked
  cases op with
  | setPortfolioMatcher kP _ newM =>
    obtain ⟨p, hP, _, rfl⟩ := hOp
    let p' : PortfolioState := { p with hdr := { p.hdr with matcherCtx := newM } }
    have hCap : portfolioCapitalSum { w with portfolios := mapUpdate w.portfolios kP p' } pflKeys =
        portfolioCapitalSum w pflKeys := by
      unfold portfolioCapitalSum sumMap
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      dsimp only
      by_cases hEq : x = kP
      · subst hEq
        rw [mapUpdate_self, hP]
        rfl
      · rw [mapUpdate_ne _ _ hEq]
    exact ⟨hI.singleDex, hI.nodupPfls, hI.nodupMkts,
      tracked_upd hI.trackedPfls hP rfl, hI.trackedMkts,
      ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hCap.trans hCap0, hIns0, hBuf0⟩⟩
  | closePortfolio kP _ =>
    obtain ⟨p, hP, _, hCapZ, hLmmZ, _, _, rfl⟩ := hOp
    have hZero : p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat = 0 := by
      rw [hCapZ, hLmmZ]
      rfl
    refine ⟨hI.singleDex, hI.nodupPfls, hI.nodupMkts, fun k q hq hqD => ?_, hI.trackedMkts,
      ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0,
        (sumMap_remove_zero (g := fun q : PortfolioState => q.hdr.capital.toNat + q.hdr.totalLockedMm.toNat)
          hP hZero).trans hCap0, hIns0, hBuf0⟩⟩
    dsimp only at hq
    by_cases hEq : k = kP
    · subst hEq
      rw [mapRemove_self] at hq
      cases hq
    · rw [mapRemove_ne _ hEq] at hq
      exact hI.trackedPfls k q hq hqD
  | closeMarket kM =>
    obtain ⟨m, hM, _, hInsZ, hBufZ, _, rfl⟩ := hOp
    have hIZ : m.insurance.toNat = 0 := by
      rw [hInsZ]
      rfl
    have hBZ : m.buffer.toNat = 0 := by
      rw [hBufZ]
      rfl
    refine ⟨hI.singleDex, hI.nodupPfls, hI.nodupMkts, hI.trackedPfls, fun k mk hmk hmkD => ?_,
      ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hCap0,
        (sumMap_remove_zero (g := fun x : Market => x.insurance.toNat) hM hIZ).trans hIns0,
        (sumMap_remove_zero (g := fun x : Market => x.buffer.toNat) hM hBZ).trans hBuf0⟩⟩
    dsimp only at hmk
    by_cases hEq : k = kM
    · subst hEq
      rw [mapRemove_self] at hmk
      cases hmk
    · rw [mapRemove_ne _ hEq] at hmk
      exact hI.trackedMkts k mk hmk hmkD
  | clearDeadLeg kD kM kP =>
    exact absurd rfl (hSimple kD kM kP)

/-! ## 3. Two-Line Lift to Arbitrary Compiled `AccountDb` Traces -/

/-- **Compiled Maintenance Trace Invariant**: `AbstractMaintInv` holds across arbitrary
    compiled `AccountDb` traces of Op 22, Op 15, and Op 13 — lifted via `sim_lifts_inv`! -/
theorem compiled_maint_trace_maintInv (progId dexKey : Pubkey) (hCpi : VerifyCpiHandler)
    {c₀ cₙ : AccountDb} {w₀ : AbstractWorld}
    (hR₀ : AbsRel progId c₀ w₀) (hI₀ : AbstractMaintInv dexKey w₀)
    (hTr : AbstractTrace (CompiledMaintSliceStep progId hCpi) c₀ cₙ) :
    ∃ wₙ, AbsRel progId cₙ wₙ ∧ AbstractMaintInv dexKey wₙ :=
  sim_lifts_inv (compiled_maint_slice_refines progId hCpi)
    (abstractMaintStep_preserves_maintInv dexKey) hR₀ hI₀ hTr

/-- **Compiled Maintenance Trace Frozen-Market Theorem**: `AbstractMaintInv` and
    `FrozenMarketsPreserved` hold across arbitrary compiled traces of Op 22, Op 15, Op 13! -/
theorem compiled_maint_trace_frozenMarkets (progId dexKey : Pubkey) (hCpi : VerifyCpiHandler)
    {c₀ cₙ : AccountDb} {w₀ : AbstractWorld}
    (hR₀ : AbsRel progId c₀ w₀) (hI₀ : AbstractMaintInv dexKey w₀)
    (hTr : AbstractTrace (CompiledMaintSliceStep progId hCpi) c₀ cₙ) :
    ∃ wₙ, AbsRel progId cₙ wₙ ∧ AbstractMaintInv dexKey wₙ ∧ FrozenMarketsPreserved w₀ wₙ :=
  sim_lifts_inv (compiled_maint_slice_refines progId hCpi)
    (abstractMaintStep_preserves_frozen dexKey w₀) hR₀
    ⟨hI₀, fun _ _ _ h1 h2 => by
      cases Option.some.inj (h1.symm.trans h2)
      rfl⟩ hTr

/-! ## 4. Concrete Non-Vacuity Witness on `AbstractCoreWitness.witnessWorld` -/

/-- Non-vacuity: `AbstractMaintInv` holds on `witnessWorld`. -/
theorem maint_demo_witness_inv : AbstractMaintInv witnessDexKey witnessWorld where
  singleDex := fun k d hd => by
    dsimp only [witnessWorld] at hd
    by_cases h : k = witnessDexKey
    · exact h
    · simp [h] at hd
  mktGlobal := fun _ _ hm => nomatch hm
  dexBacked := ⟨dexOf witnessDexAcct, 0, by simp [witnessWorld], witness_dex_ok.2.1,
    by simp [witnessWorld, witness_dex_ok.2.2.1],
    by rw [witness_dex_ok.2.2.2.1]
       exact Nat.zero_le _⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreMaintDemo."

end Percolator.Verify.AbstractCoreMaintDemo
