import Percolator.Verify.AbstractLiqMultiCoverC
namespace Percolator.Verify.AbstractLiqMultiCoverD
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs AbstractWindDownAndLiveness AbstractLiqMode1HelpersA AbstractLiqMode1HelpersB
  AbstractLiqMode1ExistsA AbstractLiqMode1ExistsB AbstractLiqMultiExistsA AbstractLiqMultiMode1A LeanSVM.Input
  LeanSVM.Verify.HandlerAuto AbstractLiqMultiCoverA AbstractLiqMultiCoverC
/-- Exact generalized multi-leg Mode 1 outcome: the target leg is cleared (its `rawBasis` and the
portfolio `totalMm` strictly drop, `activeLegCount` drops by one), every sibling leg is untouched,
the DEX pays the liquidation fee, the market loses one active leg, and the keeper holds the leg. -/
def MultiLegMode1GeneralPost {input : Ptr} {s : SvmState}
    (h : MultiLegMode1GeneralConditions input s) (post : SvmState) : Prop :=
  let pT := AccountView.dataPtr h.victim
  let pK := AccountView.dataPtr h.kp
  let kl := creditedLeg (keeperSettled h.LK (coverM1 h.M h.L) h.L.market h.slot) (coverM1 h.M h.L)
    h.L.side h.L.rawBasis
  let M' := bumped (coverM1 h.M h.L)
  2 ≤ activeLegCount h.sIn pT ∧ activeLegCount h.sIn pT ≤ 8 ∧
  activeLegCount post pT + 1 = activeLegCount h.sIn pT ∧
  (∃ fee : UInt64, fee.toNat = coverFeeNat h.H h.L h.M ∧
    Dex.read post (AccountView.dataPtr h.dex) = TypedLiqPhases.feeDex (coverD1 h.D h.L h.M) fee ∧
    Market.read post (AccountView.dataPtr h.mkt) = coverM1 h.M h.L ∧
    PortfolioHeader.read post pT =
      { coverFeeH h.H h.L h.M fee with
        totalMm := if (coverFeeH h.H h.L h.M fee).totalMm ≥ (coverFeeL h.H h.L h.M h.slot fee).cachedMm
          then (coverFeeH h.H h.L h.M fee).totalMm - (coverFeeL h.H h.L h.M h.slot fee).cachedMm
          else 0,
        totalIm := if (coverFeeH h.H h.L h.M fee).totalIm ≥ (coverFeeL h.H h.L h.M h.slot fee).cachedIm
          then (coverFeeH h.H h.L h.M fee).totalIm - (coverFeeL h.H h.L h.M h.slot fee).cachedIm
          else 0,
        capital := (coverFeeH h.H h.L h.M fee).capital + (coverFeeL h.H h.L h.M h.slot fee).lockedMm,
        totalLockedMm := (coverFeeH h.H h.L h.M fee).totalLockedMm -
          (coverFeeL h.H h.L h.M h.slot fee).lockedMm } ∧
    (PortfolioHeader.read post pT).totalMm.toNat < h.H.totalMm.toNat ∧
    Leg.read post (legPtrAt pT h.i) = zeroLeg ∧
    (Leg.read post (legPtrAt pT h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
      Leg.read post (legPtrAt pT j) = Leg.read h.sIn (legPtrAt pT j)) ∧
    (∃ nM nI : UInt64, nM.toNat = newMarginNat kl M' M'.mmBps ∧
      nI.toNat = newMarginNat kl M' M'.imBps ∧
      Leg.read post (legPtrAt pK h.k) =
        { kl with cachedMm := nM, cachedIm := nI, lastRefreshSlot := h.slot, bankruptMark := 0,
                  postOracle := if (coverM1 h.M h.L).lastOracleSlot == h.slot then 1 else 0,
                  lockedMm := nM }) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ h.k →
      Leg.read post (legPtrAt pK j) = Leg.read h.sIn (legPtrAt pK j)))
/-- The generalized Mode 1 remainder after the target settle, with the post-settle free capital
and locked margin read back from the settled records. -/
def multiLegMode1GenNext (dex mkt victim liqTok mint vault tokProg : AccountView) (pid : Ptr)
    (nAcc rawB freeCap legLock nM : UInt64) (side : UInt8) (slot mid i : UInt64) : SolanaM Unit := do
  let ctx ← multiLegMode1Setup mkt pid tokProg nAcc
  checkAllLegsFreshLoop (AccountView.dataPtr victim) ctx slot 0 false
  TypedLiqPhases.liqPostFresh dex mkt victim liqTok mint vault tokProg
    (legPtrAt (AccountView.dataPtr victim) i) 0 rawB 0 freeCap legLock nM 0 1 side
    (TypedLiqPhases.liqTail dex mkt victim tokProg pid nAcc 0 1 side rawB slot mid ctx i)
theorem multiLeg_mode1_general_wire_prefix {input : Ptr} {s : SvmState}
    (h : MultiLegMode1GeneralConditions input s)
    {t post : SvmState} {nM freeCap legLock : UInt64} {H' : PortfolioHeader} {L' : Leg}
    (settle : settleAndRefreshLeg (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) h.i h.slot false h.sIn = .ok 0 t)
    (ct : Ctx h.sIn t (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i)
      (coverD1 h.D h.L h.M) (coverM1 h.M h.L) H' L')
    (hc : H'.capital = freeCap) (hl : L'.lockedMm = legLock) (hm : L'.cachedMm = nM) (hp : L'.posPnl = 0)
    (next : multiLegMode1GenNext h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg h.pid h.nAcc
      h.L.rawBasis freeCap legLock nM h.L.side h.slot h.M.marketId h.i t = .ok () post) :
    Core.TradeAndLiqOps.handleLiquidate input s = .ok () post := by
  have sideBool : (h.L.side != SIDE_FLAT) = true := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have lt {a b : UInt64} (hab : a.toNat < b.toNat) : decide (a < b) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hab)
  refine bind_step h.unpack (bind_step h.num (bind_step h.mode (bind_step (guard (by decide)) (bind_step h.qty
    (bind_step h.checks (bind_step h.marketDex (bind_step h.victimDex (bind_step h.vaultMint
    (bind_step h.distinct (bind_step h.statusRead (bind_step (guard (by decide)) (bind_step h.clock
    (bind_step h.oracle (bind_step (fieldRun Market.marketId h.reads.rm) (bind_step h.scan
    (bind_step (guard (lt h.idx)) (bind_step h.marketKey (bind_step (fieldRun Leg.side h.reads.rl)
    (bind_step (fieldRun Leg.rawBasis h.reads.rl) (bind_step (guard (by simp [sideBool, lt (a := 0) h.risk]))
    ?_))))))))))))))))))))
  refine bind_step (TypedMultiMarketOutageExit.load_sideSel h.sIn (AccountView.dataPtr h.mkt) h.L.side
    Market.oiLongOff Market.oiShortOff h.M.oiLong h.M.oiShort (congrArg Market.oiLong h.reads.rm)
    (congrArg Market.oiShort h.reads.rm)) (bind_step (guard (lt (a := 0) h.liveOi)) (bind_step settle ?_))
  refine bind_step (fieldRun PortfolioHeader.capital ct.rh) (bind_step (fieldRun Leg.lockedMm ct.rl)
    (bind_step (fieldRun Leg.cachedMm ct.rl) (bind_step (fieldRun Leg.posPnl ct.rl) ?_)))
  rw [hc, hl, hm, hp]
  refine run_congr' ?_ next
  simp (config := {decide := true}) only [multiLegMode1GenNext, multiLegMode1Setup,
    TypedLiqPhases.liqPostFresh, TypedLiqPhases.liqFeeThen, TypedLiqPhases.liqTail, bind_assoc, pure_bind,
    TypedLiqPhases.ite_bind_solana, beq_self_eq_true, ↓reduceIte, Bool.true_or, Bool.or_true, Bool.false_or,
    decide_false, UInt64.sub_self, ge_iff_le, gt_iff_lt]
  all_goals rfl
/-- Stack-step mem preservation for `mulDiv64`, in `Below` form (mulDiv64 analogue of
`mulDiv64Ceil_belowSp`). -/
theorem mulDiv64_belowSp {a b d r : UInt64} {s t : SvmState} {W : Ptr → Prop}
    (room : StackRoom s 8) (run : LeanSVM.Math.mulDiv64 a b d s = .ok r t) :
    MemBelowSpOr s t W ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  obtain ⟨-, -, stk, mem⟩ := LeanSVM.Math.mulDiv64_ok_spec a b d r s t room.1 run
  refine ⟨fun x hx => mem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega))), ?_⟩
  rcases stk with h | h
  · exact Nat.le_of_eq (congrArg UInt64.toNat h)
  · rw [h, u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) room.1]
    omega
theorem fee_split_bounds (fee cap lock tlm : UInt64)
    (hle : fee.toNat ≤ cap.toNat + lock.toNat) (hl : lock.toNat ≤ tlm.toNat) :
    (TypedLiqPhases.feeFreeOf fee cap).toNat ≤ fee.toNat ∧
    (TypedLiqPhases.feeFreeOf fee cap).toNat ≤ cap.toNat ∧
    (fee - TypedLiqPhases.feeFreeOf fee cap).toNat ≤ lock.toNat ∧
    (fee - TypedLiqPhases.feeFreeOf fee cap).toNat ≤ tlm.toNat := by
  unfold TypedLiqPhases.feeFreeOf
  split
  · refine ⟨Nat.le_refl _, by u64_arith, by u64_arith, by u64_arith⟩
  · refine ⟨by u64_arith, Nat.le_refl _, by u64_arith, by u64_arith⟩
end Percolator.Verify.AbstractLiqMultiCoverD
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiCoverD."
