import Percolator.Verify.AbstractReduceOnlySpread
import Percolator.Verify.AbstractLiqMultiExistsL

/-! Matcher header/leg validation bridges and locked multi-leg freshness traversal. -/

namespace Percolator.Verify.AbstractReduceOnlyMultiFresh

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto Percolator Percolator.OracleAmmMatcher Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.AbstractWindDownTrace Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.AbstractLiqMultiExistsA Percolator.Verify.AbstractLiqMultiExistsB
open Percolator.Verify.AbstractLiqMultiExistsL Percolator.Verify.TypedMultiMarketOutageExit
open Percolator.Verify.AbstractReduceOnlyCoreHelpers
open Percolator.Verify.AbstractLiqForwardHelpers hiding settledLeg

theorem validateMatcherHeader_of_oracleAmm {d : Ptr} {reqSeq : UInt64} {t : SvmState}
    (hMag : t.readU32 (d + AmmOff.magic) = MAGIC_MRET) (hSt : t.readU32 (d + AmmOff.status) = 0)
    (hSeq : t.readU64 (d + AmmOff.seq) = reqSeq) :
    Core.TradeAndLiqOps.validateMatcherHeader d reqSeq t = .ok () t := by
  unfold Core.TradeAndLiqOps.validateMatcherHeader MatcherRetHeader.get_magic MatcherRetHeader.get_status
    MatcherRetHeader.get_seq loadU32 loadU64 rawLoadU32 rawLoadU64
  simp only [Bind.bind, SolanaM.bind, show MatcherRetHeader.magicOff = AmmOff.magic from rfl,
    show MatcherRetHeader.statusOff = AmmOff.status from rfl,
    show MatcherRetHeader.seqOff = AmmOff.seq from rfl, hMag, hSt, hSeq, beq_self_eq_true, Bool.and_self]
  exact (require_ok_iff ..).mpr ⟨rfl, rfl⟩
theorem validateMatcherLeg_of_oracleAmm {d maxQty limitPrice : UInt64} {takerIsBuying : UInt8} {t : SvmState}
    (hPx : 0 < (t.readU64 (d + AmmOff.quotesBase)).toNat ∧
      (t.readU64 (d + AmmOff.quotesBase)).toNat ≤ MAX_PRICE.toNat)
    (hFill : 0 < (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat ∧
      (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat ≤ maxQty.toNat)
    (hLim : limitPrice ≠ 0 → (takerIsBuying ≠ 0 → t.readU64 (d + AmmOff.quotesBase) ≤ limitPrice) ∧
      (takerIsBuying = 0 → limitPrice ≤ t.readU64 (d + AmmOff.quotesBase))) :
    Core.TradeAndLiqOps.validateMatcherLeg (d + AmmOff.quotesBase) maxQty limitPrice takerIsBuying t =
      .ok (t.readU64 (d + AmmOff.quotesBase), t.readU64 (d + (AmmOff.quotesBase + 8))) t := by
  have hReq : decide (t.readU64 (d + AmmOff.quotesBase) > 0) &&
      decide (t.readU64 (d + AmmOff.quotesBase) ≤ MAX_PRICE) &&
      decide (t.readU64 (d + (AmmOff.quotesBase + 8)) > 0) &&
      decide (t.readU64 (d + (AmmOff.quotesBase + 8)) ≤ maxQty) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    exact ⟨⟨⟨hPx.1, hPx.2⟩, hFill.1⟩, hFill.2⟩
  unfold Core.TradeAndLiqOps.validateMatcherLeg
  refine bind_step (show loadU64 (d + AmmOff.quotesBase) 0 t = .ok _ t from by
      simp only [loadU64, rawLoadU64, u64_add_0]) (bind_step
    (show loadU64 (d + AmmOff.quotesBase) 8 t = .ok _ t from by
      simp only [loadU64, rawLoadU64, u64_add_assoc]) (bind_step (guard hReq) ?_))
  by_cases hL0 : (limitPrice != 0) = true
  · have hNe := bne_iff_ne.mp hL0
    simp only [hL0, ↓reduceIte]
    by_cases hB : (takerIsBuying != 0) = true
    · exact (ite_eq_left hB) ▸ bind_step (guard (decide_eq_true ((hLim hNe).1 (bne_iff_ne.mp hB)))) rfl
    · exact (ite_eq_right hB) ▸ bind_step (guard (decide_eq_true ((hLim hNe).2 (by simpa using hB)))) rfl
  · exact (ite_eq_right hL0) ▸ rfl
def MatcherCoreAgree (dCtx dCtxCore fData mCore : Ptr) (tM sC : SvmState) : Prop :=
  (∀ x, inSpan fData PflOff.size x → sC.mem x = tM.mem x) ∧ (∀ x, inSpan mCore MktOff.size x → sC.mem x = tM.mem x) ∧
  (∀ x, inSpan (AccountView.keyPtr (fData - ABI.accDataOffset)) 32 x → sC.mem x = tM.mem x) ∧
  (∀ off : UInt64, off.toNat < 32 → sC.readU8 (dCtxCore + off) = tM.readU8 (dCtx + off))
theorem MatcherCoreAgree.response_readU32 {dCtx dCtxCore fData mCore : Ptr} {tM sC : SvmState}
    (h : MatcherCoreAgree dCtx dCtxCore fData mCore tM sC) (off : UInt64) (hOff : off.toNat + 4 ≤ 32) :
    sC.readU32 (dCtxCore + off) = tM.readU32 (dCtx + off) := by
  have byte (i : UInt64) (hi : i.toNat < 4) : sC.mem (dCtxCore + off + i) = tM.mem (dCtx + off + i) :=
    (u64_add_assoc dCtxCore off i ▸ u64_add_assoc dCtx off i ▸ h.2.2.2 (off + i)
      ((u64_add_toNat_noWrap (a := off) (b := i) (by omega)) ▸ by omega) : _)
  have hZero := byte 0 (by decide)
  simp only [u64_add_0] at hZero
  simp only [SvmState.readU32, hZero, byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]
theorem MatcherCoreAgree.response_readU64 {dCtx dCtxCore fData mCore : Ptr} {tM sC : SvmState}
    (h : MatcherCoreAgree dCtx dCtxCore fData mCore tM sC) (off : UInt64) (hOff : off.toNat + 8 ≤ 32) :
    sC.readU64 (dCtxCore + off) = tM.readU64 (dCtx + off) := by
  have hHi : (off + 4).toNat + 4 ≤ 32 := by
    rw [u64_add_toNat_noWrap (a := off) (b := 4) (by
      change off.toNat + 4 < 2 ^ 64
      omega)]
    change off.toNat + 4 + 4 ≤ 32
    omega
  simp only [SvmState.readU64, u64_add_assoc, h.response_readU32 off (by omega), h.response_readU32 (off + 4) hHi]
theorem checkAllLegsFreshLoop_locked_compose (p freshCtx curSlot idx : UInt64) (s : SvmState)
    (P : Nat → SvmState → Prop) (initial : P idx.toNat s) (nonzero : freshCtx ≠ 0)
    (skip : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t → P (j.toNat + 1) t)
    (fresh : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = curSlot)
    (locked : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.bankruptMark = 0 ∧ l.cachedMm ≤ l.lockedMm)
    (live : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT →
      ∃ u, verifyLegMktFresh p (legPtrAt p j) freshCtx curSlot true t = .ok () u ∧ P (j.toNat + 1) u) :
    ∃ t, checkAllLegsFreshLoop p freshCtx curSlot idx true s = .ok () t ∧ P (max idx.toNat 8) t := by
  rw [checkAllLegsFreshLoop]
  by_cases hi : idx ≥ MAX_LEGS
  · exact ⟨s, by simp [hi], (Nat.max_eq_left (ge8_of_ge hi)).symm ▸ initial⟩
  · simp only [hi, ↓reduceDIte]
    have h8 := lt8_of_not_ge hi
    have hSucc := succ_toNat h8
    have next (t) (ht : P (idx.toNat + 1) t) := checkAllLegsFreshLoop_locked_compose p freshCtx curSlot (idx + 1) t P
      (hSucc.symm ▸ ht) nonzero (fun j u hj => skip j u (by omega)) (fun j u hj => fresh j u (by omega))
      (fun j u hj => locked j u (by omega)) (fun j u hj => live j u (by omega))
    have endIdx : max (idx + 1).toNat 8 = max idx.toNat 8 := by omega
    by_cases ha : (Leg.read s (legPtrAt p idx)).active = 0
    · obtain ⟨t, run, post⟩ := next s (skip idx s (Nat.le_refl _) h8 initial)
      have hab : ¬ (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true := fun h => absurd ha (bne_iff_ne.mp h)
      exact ⟨t, by svm_fwd using [run], endIdx ▸ post⟩
    · have hab := bne_iff_ne.mpr ha
      by_cases hs : (Leg.read s (legPtrAt p idx)).side = SIDE_FLAT
      · obtain ⟨t, run, post⟩ := next s (skip idx s (Nat.le_refl _) h8 initial)
        have hsb : ¬ (s.readU8 (legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true :=
          fun h => absurd hs (bne_iff_ne.mp h)
        exact ⟨t, by svm_fwd using [run], endIdx ▸ post⟩
      · have hl := locked idx s (Nat.le_refl _) h8 initial ha hs
        have hlock : (s.readU8 (legPtrAt p idx + Leg.bankruptMarkOff) == 0 && decide (s.readU64 (legPtrAt p idx +
          Leg.lockedMmOff) ≥ s.readU64 (legPtrAt p idx + Leg.cachedMmOff))) = true :=
          (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr hl.1, decide_eq_true hl.2⟩
        have htb := beq_iff_eq.mpr (fresh idx s (Nat.le_refl _) h8 initial ha hs)
        obtain ⟨u, check, hu⟩ := live idx s (Nat.le_refl _) h8 initial ha hs
        obtain ⟨t, run, post⟩ := next u hu
        have hsb := bne_iff_ne.mpr hs
        have hcb := bne_iff_ne.mpr nonzero
        exact ⟨t, by svm_fwd using [check, run], endIdx ▸ post⟩
termination_by 8 - idx.toNat
decreasing_by exact Nat.sub_lt_sub_left (by omega) ((succ_toNat (lt8_of_not_ge hi)).symm ▸ Nat.lt_succ_self _)
theorem verifyLegMktFresh_locked_below {p lp ctx slot : Ptr} {s t : SvmState}
    (room : StackRoom s 40) (run : verifyLegMktFresh p lp ctx slot true s = .ok () t) :
    AbstractLiqMode1ExistsB.Below s t (fun _ => False) :=
  have frame : AccountFrameAuto.StepFrame (fun _ => False) 40 s t := by
    unfold verifyLegMktFresh verifyLegFreshAgainstMkt at run
    svm_symexec +split run using [AbstractTradeAndLiqSpecs.findMktInArrLoop_pure,
      AbstractTradeAndLiqSpecs.findMktInTrailLoop_readback, effQtyCeil, Specs.margin_frame, Specs.ceilSat_frame]
    all_goals subst_vars
    all_goals first | exact by svm_step_compose | exact AccountFrameAuto.StepFrame.refl _ _ _
  ⟨frame.mem, frame.spLe⟩
def LockedPortfolio (p ctx cur : Ptr) (s : SvmState) : Prop :=
  s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ ∀ t, AbstractLiqMode1ExistsB.Below s t (fun _ => False) → ∀ j : UInt64,
    j.toNat < 8 → (Leg.read t (legPtrAt p j)).active ≠ 0 → (Leg.read t (legPtrAt p j)).side ≠ SIDE_FLAT →
      let l := Leg.read t (legPtrAt p j)
      l.lastRefreshSlot = cur ∧ l.bankruptMark = 0 ∧ l.cachedMm ≤ l.lockedMm ∧ ∃ sup : SuppliedLiveLeg p
        (legPtrAt p j) ctx cur t, l.cachedIm.toNat = newMarginNat l (Market.read t (AccountView.dataPtr sup.market))
          (Market.read t (AccountView.dataPtr sup.market)).imBps

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyMultiFresh."

end Percolator.Verify.AbstractReduceOnlyMultiFresh
