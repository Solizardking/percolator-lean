import Percolator.Verify.AbstractExactCoreSpecClaimResolved
import Percolator.Verify.TypedDustRouting
import LeanSVM.Verify.Hygiene
/-!
# Exact typed post-state of `handleClaimResolved` (Op 17) (Issue #171, keystone)

`sweepResolvedDust_exact` is the exact functional spec of the dust sweep on a resolved market
(`sweepQ`: the routing model `dustSweepSpec` once `totalPosPnl` is zero, the identity otherwise),
with its frame facts. `claim_exact` composes it with the handler factorization `ClaimRun`: the
post-state `Dex`, `Market`, `PortfolioHeader`, and every leg slot as pure functions of the typed
pre-state.
-/
namespace Percolator.Verify.AbstractExactCoreSpecClaimResolvedPost
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition AbstractTradeWire1 TypedDustRouting
open AbstractExactCoreSpecSettleModel AbstractExactCoreSpecRefreshLeg AbstractExactCoreSpecClaimResolved

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

/-- Exact `Dex` and `Market` after `sweepResolvedDust` on a resolved market: the dust routing once
    every claim is paid (`totalPosPnl = 0`), nothing otherwise. -/
def sweepQ (D : Dex) (M : Market) : Dex × Market :=
  if M.totalPosPnl = 0 then
    dustSweepSpec (decide (M.insuranceAuth ≠ Pubkey.zero)) (decide (M.bufferAuth ≠ Pubkey.zero))
      (decide (M.rewardRecipient ≠ Pubkey.zero)) D M
  else (D, M)

/-- With claims outstanding the sweep is the identity model. -/
theorem sweepQ_pos {D : Dex} {M : Market} (h : M.totalPosPnl ≠ 0) : sweepQ D M = (D, M) := by
  unfold sweepQ
  exact ite_eq_right h

/-- With every claim paid the sweep is the dust routing model. -/
theorem sweepQ_zero {D : Dex} {M : Market} (h : M.totalPosPnl = 0) :
    sweepQ D M = dustSweepSpec (decide (M.insuranceAuth ≠ Pubkey.zero)) (decide (M.bufferAuth ≠ Pubkey.zero))
      (decide (M.rewardRecipient ≠ Pubkey.zero)) D M := by
  unfold sweepQ
  exact ite_eq_left h

/-- Market fields no stage of the dust routing touches. -/
def SweepKeeps (a b : Market) : Prop :=
  b.kLong = a.kLong ∧ b.kShort = a.kShort ∧ b.oiLong = a.oiLong ∧ b.oiShort = a.oiShort ∧
  b.rawBasisLong = a.rawBasisLong ∧ b.rawBasisShort = a.rawBasisShort ∧ b.status = a.status ∧
  b.resolvedNum = a.resolvedNum ∧ b.resolvedDen = a.resolvedDen ∧ b.totalPosPnl = a.totalPosPnl

/-- `SweepKeeps` composes. -/
theorem SweepKeeps.trans {a b c : Market} (h1 : SweepKeeps a b) (h2 : SweepKeeps b c) : SweepKeeps a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2⟩

/-- The residual stage keeps the position, status, ratio and claim fields. -/
theorem stageResidual_keeps (a b : Bool) (D : Dex) (M : Market) : SweepKeeps M (stageResidual a b D M).2 := by
  unfold stageResidual
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The orphan-insurance stage keeps those fields and always clears `insFronted`. -/
theorem stageOrphanIns_keeps (a b : Bool) (D : Dex) (M : Market) :
    SweepKeeps M (stageOrphanIns a b D M).2 ∧ (stageOrphanIns a b D M).2.insFronted = 0 := by
  unfold stageOrphanIns
  repeat' split
  all_goals exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The orphan-buffer stage keeps those fields and `insFronted`. -/
theorem stageOrphanBuf_keeps (a b e : Bool) (D : Dex) (M : Market) :
    SweepKeeps M (stageOrphanBuf a b e D M).2 ∧ (stageOrphanBuf a b e D M).2.insFronted = M.insFronted := by
  unfold stageOrphanBuf
  repeat' split
  all_goals exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The whole dust routing keeps the position, status, ratio and claim fields, and clears
    `insFronted`. -/
theorem dustSweepSpec_keeps (a b e : Bool) (D : Dex) (M : Market) :
    SweepKeeps M (dustSweepSpec a b e D M).2 ∧ (dustSweepSpec a b e D M).2.insFronted = 0 := by
  unfold dustSweepSpec
  have h1 := stageResidual_keeps a e D M
  have h2 := stageOrphanIns_keeps a e (stageResidual a e D M).1 (stageResidual a e D M).2
  have h3 := stageOrphanBuf_keeps a b e (stageOrphanIns a e (stageResidual a e D M).1 (stageResidual a e D M).2).1
    (stageOrphanIns a e (stageResidual a e D M).1 (stageResidual a e D M).2).2
  exact ⟨(h1.trans h2.1).trans h3.1, h3.2.trans h2.2⟩

/-- `sweepQ` keeps the position, status, ratio and claim fields, and keeps `insFronted` at zero. -/
theorem sweepQ_keeps (D : Dex) (M : Market) :
    SweepKeeps M (sweepQ D M).2 ∧ (M.insFronted = 0 → (sweepQ D M).2.insFronted = 0) := by
  unfold sweepQ
  by_cases hM : M.totalPosPnl = 0
  · simp only [hM, ↓reduceIte]
    exact ⟨(dustSweepSpec_keeps _ _ _ D M).1, fun _ => (dustSweepSpec_keeps _ _ _ D M).2⟩
  · simp only [hM, ↓reduceIte]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun h => h⟩

/-- With claims outstanding `sweepResolvedDust` does not touch the state. -/
theorem sweepResolvedDust_noop {d m : Ptr} {s t : SvmState} (hPos : (Market.read s m).totalPosPnl ≠ 0)
    (h : sweepResolvedDust d m s = .ok () t) : t = s := by
  dsimp only [sweepResolvedDust] at h
  obtain ⟨v, s1, hGet, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (Market.get_totalPosPnl_ok_iff ..).mp hGet
  have hNe : ((Market.read s1 m).totalPosPnl == 0) = false := beq_false_of_ne hPos
  simp only [hNe, Bool.false_eq_true, ↓reduceIte] at h
  exact ((pure_ok_iff ..).mp h).2

/-- `sweepResolvedDust` on a resolved market refines `sweepQ` exactly and frames the portfolio. -/
theorem sweepResolvedDust_exact {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (hRes : (Market.read s m).status = STATUS_RESOLVED) (h : sweepResolvedDust d m s = .ok () t) :
    Dex.read t d = (sweepQ (Dex.read s d) (Market.read s m)).1 ∧
    Market.read t m = (sweepQ (Dex.read s d) (Market.read s m)).2 ∧
    PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  obtain ⟨-, hH, hL⟩ := sweepResolvedDust_id pf h
  by_cases hPos : (Market.read s m).totalPosPnl = 0
  · obtain ⟨⟨hD, hM⟩, -⟩ := resolved_dust_routing_exhaustive pf rfl rfl rfl hPos hRes h
    rw [sweepQ_zero hPos]
    exact ⟨hD, hM, hH, hL⟩
  · obtain rfl := sweepResolvedDust_noop hPos h
    rw [sweepQ_pos hPos]
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

/-- Op 17 exactly: with `q1 = claimQ` of the pre-state records, the post-state `Dex` and `Market` are
    `sweepQ` of `q1`, the header is `q1.hdr`, the claimed slot is zeroed exactly when releasable, and
    every other slot is untouched. -/
theorem claim_exact {u : DMPCtx c metas signers ix w.progId} {idx pay : UInt64} {sC : SvmState}
    (r : ClaimRun u hCpi sPost idx pay sC) :
    Dex.read sPost (u.b.dataPtr 0) = (sweepQ (claimQ (preQ u sC idx) pay (preQ u sC idx).leg.posPnl).dex
      (claimQ (preQ u sC idx) pay (preQ u sC idx).leg.posPnl).mkt).1 ∧
    Market.read sPost (u.b.dataPtr 1) = (sweepQ (claimQ (preQ u sC idx) pay (preQ u sC idx).leg.posPnl).dex
      (claimQ (preQ u sC idx) pay (preQ u sC idx).leg.posPnl).mkt).2 ∧
    PortfolioHeader.read sPost (u.b.dataPtr 2) = (claimQ (preQ u sC idx) pay (preQ u sC idx).leg.posPnl).hdr ∧
    (releasable (claimQ (preQ u sC idx) pay (preQ u sC idx).leg.posPnl).leg →
      Leg.read sPost (legPtrAt (u.b.dataPtr 2) idx) = zeroLeg) ∧
    (¬ releasable (claimQ (preQ u sC idx) pay (preQ u sC idx).leg.posPnl).leg →
      Leg.read sPost (legPtrAt (u.b.dataPtr 2) idx) =
        (claimQ (preQ u sC idx) pay (preQ u sC idx).leg.posPnl).leg) ∧
    ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
      Leg.read sPost (legPtrAt (u.b.dataPtr 2) j) = Leg.read sC (legPtrAt (u.b.dataPtr 2) j) := by
  have pf := u.pf
  have hi := r.hi
  obtain ⟨sA, sF, cA, free, sweep⟩ := r.body
  obtain ⟨-, hClr, hKeep, hOthF, hHdr, hDex, hMkt⟩ := freeLegIfEmpty_spec pf idx hi sA sF free
  rw [cA.rl] at hClr hKeep
  have hResF : (Market.read sF (u.b.dataPtr 1)).status = STATUS_RESOLVED := by
    rw [hMkt, cA.rm]
    exact r.status
  obtain ⟨hD, hM, hH, hL⟩ := sweepResolvedDust_exact pf hResF sweep
  rw [hDex, hMkt, cA.rd, cA.rm] at hD hM
  refine ⟨hD, hM, hH.trans (hHdr.trans cA.rh), fun hr => (hL idx hi).trans (hClr hr), fun hn => ?_,
    fun j hj hne => (hL j hj).trans ((hOthF j hj hne).trans (Ctx.other_leg pf hi hj hne.symm cA))⟩
  rw [hL idx hi, hKeep hn]
  exact cA.rl

end Percolator.Verify.AbstractExactCoreSpecClaimResolvedPost

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecClaimResolvedPost."
