import Percolator.Verify.AbstractExactCoreSpecRefreshLeg
import Percolator.Verify.AbstractExactCoreSpecSettle
import LeanSVM.Verify.Hygiene
/-!
# Exact typed post-state of `handleRefreshLeg` (Op 10) (Issue #171, keystone)

Composes the handler factorization `RefreshRun` with the exact kernel specs: the post-state
`Dex`, `Market`, `PortfolioHeader`, and every leg slot as pure functions of the typed pre-state.
-/
namespace Percolator.Verify.AbstractExactCoreSpecRefreshLegPost
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition AbstractTradeWire1
open AbstractExactCoreSpecSettleModel AbstractExactCoreSpecSettle AbstractExactCoreSpecRefreshLeg
open TypedPnlSolvent (poolNet)

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

/-- The typed records a `RefreshRun` starts from, read at `sC`. -/
def preQuad (u : DMPCtx c metas signers ix w.progId) (sC : SvmState) (idx : UInt64) : Quad :=
  ⟨Dex.read sC (u.b.dataPtr 0), Market.read sC (u.b.dataPtr 1), PortfolioHeader.read sC (u.b.dataPtr 2),
    Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)⟩

/-- Settle branch (`optFlag = 0`): the post-state is `settleQ` of the pre-state, with the settled
    slot zeroed exactly when it is releasable, and every other slot untouched. -/
theorem settle_exact {u : DMPCtx c metas signers ix w.progId} {idx slot : UInt64} {sC : SvmState}
    (r : RefreshRun u hCpi sPost idx slot sC) (h0 : optFlagOf ix = 0) :
    settleRet (preQuad u sC idx) = 0 ∧
    poolNet (settleQ (preQuad u sC idx) slot).mkt - poolNet (preQuad u sC idx).mkt =
      settleNet (preQuad u sC idx) ∧
    Dex.read sPost (u.b.dataPtr 0) = (settleQ (preQuad u sC idx) slot).dex ∧
    Market.read sPost (u.b.dataPtr 1) = (settleQ (preQuad u sC idx) slot).mkt ∧
    PortfolioHeader.read sPost (u.b.dataPtr 2) = (settleQ (preQuad u sC idx) slot).hdr ∧
    (releasable (settleQ (preQuad u sC idx) slot).leg →
      Leg.read sPost (legPtrAt (u.b.dataPtr 2) idx) = zeroLeg) ∧
    (¬ releasable (settleQ (preQuad u sC idx) slot).leg →
      Leg.read sPost (legPtrAt (u.b.dataPtr 2) idx) = (settleQ (preQuad u sC idx) slot).leg) ∧
    ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
      Leg.read sPost (legPtrAt (u.b.dataPtr 2) j) = Leg.read sC (legPtrAt (u.b.dataPtr 2) j) := by
  have pf := u.pf
  have hi := r.hi
  rcases r.body with ⟨hOpt, -⟩ | ⟨-, rr, sMid, settle, free⟩
  · rw [h0] at hOpt
    exact absurd hOpt (by decide)
  · obtain ⟨hret, hab, cq, hOthS, hnet⟩ :=
      settleAndRefreshLeg_exact pf hi slot false rr rfl rfl rfl rfl r.room settle
    obtain ⟨-, hClr, hKeep, hOthF, hHdr, hDex, hMkt⟩ := freeLegIfEmpty_spec pf idx hi sMid sPost free
    rw [cq.rl] at hClr hKeep
    have hz : settleRet (preQuad u sC idx) = 0 :=
      Classical.byContradiction fun hne => absurd (hab (hret ▸ hne)) (by decide)
    refine ⟨hz, hnet, hDex.trans cq.rd, hMkt.trans cq.rm, hHdr.trans cq.rh, hClr, fun hn => ?_,
      fun j hj hne => (hOthF j hj hne).trans (hOthS j hj hne)⟩
    rw [hKeep hn]
    exact cq.rl

/-- Probe branch (`optFlag = 2`): only `bankruptMark` and `lastRefreshSlot` of the found slot change. -/
theorem probe_exact {u : DMPCtx c metas signers ix w.progId} {idx slot : UInt64} {sC : SvmState}
    (r : RefreshRun u hCpi sPost idx slot sC) (h2 : optFlagOf ix = 2) :
    Dex.read sPost (u.b.dataPtr 0) = Dex.read sC (u.b.dataPtr 0) ∧
    Market.read sPost (u.b.dataPtr 1) = Market.read sC (u.b.dataPtr 1) ∧
    PortfolioHeader.read sPost (u.b.dataPtr 2) = PortfolioHeader.read sC (u.b.dataPtr 2) ∧
    Leg.read sPost (legPtrAt (u.b.dataPtr 2) idx) =
      { Leg.read sC (legPtrAt (u.b.dataPtr 2) idx) with bankruptMark := 1, lastRefreshSlot := slot } ∧
    ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
      Leg.read sPost (legPtrAt (u.b.dataPtr 2) j) = Leg.read sC (legPtrAt (u.b.dataPtr 2) j) := by
  have pf := u.pf
  have hi := r.hi
  have f := pf.leg hi
  rcases r.body with ⟨-, sM, s5, hmem, h1, hset⟩ | ⟨hOpt, -⟩
  · have c := (Ctx.init : Ctx sC sC (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)
      (legPtrAt (u.b.dataPtr 2) idx) _ _ _ _).stackOnly f hmem
    obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl h1
    have c := c.wL f (by decide) (by decide) (c.rl ▸ r1) w1
    obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl hset
    have c := c.wL f (by decide) (by decide) (c.rl ▸ r2) w2
    exact ⟨c.rd, c.rm, c.rh, c.rl, fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩
  · rw [h2] at hOpt
    exact absurd hOpt (by decide)

end Percolator.Verify.AbstractExactCoreSpecRefreshLegPost

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecRefreshLegPost."
