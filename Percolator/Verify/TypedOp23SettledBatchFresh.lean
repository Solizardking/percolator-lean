import Percolator.Verify.TypedOp23SettledBatchMktPres

/-!
Non-vacuous `freshCtx` stack-bound, 5-word `freshCtx` preservation, and previously-processed slot
outcome helpers for `TypedOp23SettledBatchFrame` and `TypedOp23SettledBatchDerive` (#145 Astra P1 #1).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledBatchFresh
open Percolator.Verify.AbstractReduceOnlyMatcherFront Percolator.Verify.AbstractReduceOnlyMatcherCpi

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23SettledBatchModel Percolator.Verify.TypedOp23SettledBatchMktFrame
open Percolator.Verify.TypedOp23SettledBatchHyps Percolator.Verify.TypedOp23SettledBatchInv

/-- Stack bound `t.stackSp ≤ O.freshCtx` derived from `Below u t`, `I.hSp`, and `O.freshAbove`. -/
theorem batch_sp_le_fresh {f : MatcherFront} {sLoop sN u t : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} {hn : n ≤ f.k.toNat}
    (I : BatchLoopInv B n hn sN) (idx : Fin f.k.toNat)
    (hSpU : u.stackSp = sN.stackSp) {W : Ptr → Prop} (hBt : Below u t W) :
    t.stackSp.toNat ≤ (B.off idx).freshCtx.toNat := by
  have h1 := hBt.2
  have h2 := I.hSp
  have h3 := (B.off idx).argsAbove
  have h4 := (B.off idx).freshAbove
  rw [hSpU] at h1
  omega

/-- All 5 `u64` words of `(B.off i).freshCtx` are preserved across `matcherOfferWrite` + `Below u t`. -/
theorem batch_freshMem_preserved {f : MatcherFront} {sLoop sN u t : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} (hn : n < f.k.toNat)
    (I : BatchLoopInv B n (Nat.le_of_lt hn) sN) (i : Fin f.k.toNat)
    (hWr : matcherOfferWrite (B.off ⟨n, hn⟩).o (B.off ⟨n, hn⟩).px0 (B.off ⟨n, hn⟩).fq0 sN = .ok () u)
    (hSpU : u.stackSp = sN.stackSp)
    (hBt : Below u t (QuadWall f.dData (AccountView.dataPtr (B.off ⟨n, hn⟩).o.mkt)
      (offerLongPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)
      (offerShortPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)))
    (c : UInt64) (hc : c.toNat + 8 ≤ 40) :
    t.readU64 ((B.off i).freshCtx + c) = sLoop.readU64 ((B.off i).freshCtx + c) := by
  let idx : Fin f.k.toNat := ⟨n, hn⟩
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hCtxHi := B.ctxHi
  have hFHi := (B.off i).freshHi
  have hFAb := (B.off i).freshAbove
  have hAAb := (B.off i).argsAbove
  have hEqA := batch_argsBuf_eq B i idx
  have hAdd : ((B.off i).freshCtx + c).toNat = (B.off i).freshCtx.toNat + c.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hTight := (matcherOfferWrite_facts_general (bound := (B.off i).freshCtx.toNat)
    (by
      rw [← hEqA]
      exact hFAb)
    (by omega) hWr).1
  have hAfterCore : t.readU64 ((B.off i).freshCtx + c) = u.readU64 ((B.off i).freshCtx + c) :=
    readU64_of_below_above hBt
      (by
        rw [hSpU, hAdd]
        have := I.hSp
        omega)
      (by omega)
      (fun x hx hw => batch_ctx_not_wall B (by
        have := hx.2
        have h8 : (8 : UInt64).toNat = 8 := rfl
        omega) (quadWall_sub_batchWall idx (B.off idx).o.mode (B.off idx).o.takerIsLong hw))
  have hAfterWr : u.readU64 ((B.off i).freshCtx + c) = sN.readU64 ((B.off i).freshCtx + c) :=
    hTight.readU64_eq_of_disj (by omega) (by omega) (fun _ _ h => h.elim)
  exact hAfterCore.trans (hAfterWr.trans (I.hFreshMem i c hc))

/-- Previously processed offer `r < n`'s leg slot in portfolio `p` retains its derived post-trade
    leg across `matcherOfferWrite` + `hSib` (since offer slots are pairwise disjoint). -/
theorem batch_done_leg_preserved {f : MatcherFront} {sLoop sN u t : SvmState}
    {B : BatchStep0Hyps f sLoop} {n : Nat} (hn : n < f.k.toNat)
    (hWrMem : MemStackOr sN u (fun _ => False))
    {p : Ptr} {sl : UInt64} {slotOf : Fin f.k.toNat → UInt64} {postLeg : Fin f.k.toNat → Leg}
    (hPf : PFrame f.dData (AccountView.dataPtr (B.off ⟨n, hn⟩).o.mkt) p)
    (hSl : slotOf ⟨n, hn⟩ = sl)
    (hDisj : ∀ a b : Fin f.k.toNat, a ≠ b → slotOf a ≠ slotOf b)
    (hHi : ∀ r : Fin f.k.toNat, (slotOf r).toNat < 8)
    (hDoneInv : ∀ r : Fin f.k.toNat, r.val < n → Leg.read sN (legPtrAt p (slotOf r)) = postLeg r)
    (hSib : ∀ k : UInt64, k.toNat < 8 → k ≠ sl → Leg.read t (legPtrAt p k) = Leg.read u (legPtrAt p k))
    (r : Fin f.k.toNat) (hr : r.val < n) :
    Leg.read t (legPtrAt p (slotOf r)) = postLeg r := by
  have hNe : r ≠ ⟨n, hn⟩ := fun e => by
    have := congrArg Fin.val e
    dsimp only at this
    omega
  exact (hSib (slotOf r) (hHi r) (hSl ▸ hDisj r ⟨n, hn⟩ hNe)).trans
    ((Leg.read_eq_of_memStackOr (hPf.leg (hHi r)).vl hWrMem fun _ _ h => h).trans (hDoneInv r hr))

private theorem hiTakerSlot {f : MatcherFront} {sLoop : SvmState} (B : BatchStep0Hyps f sLoop)
    (r : Fin f.k.toNat) : (B.off r).takerSlot.toNat < 8 := by
  unfold BatchStep0Offer.takerSlot
  split
  · exact (B.off r).hiS
  · exact (B.off r).hiL

private theorem hiLpSlot {f : MatcherFront} {sLoop : SvmState} (B : BatchStep0Hyps f sLoop)
    (r : Fin f.k.toNat) : (B.off r).lpSlot.toNat < 8 := by
  unfold BatchStep0Offer.lpSlot
  split
  · exact (B.off r).hiL
  · exact (B.off r).hiS

/-- Previously processed offer `r < n` legs on `pL` for `multiGateL`. -/
theorem batch_done_leg_L {f : MatcherFront} {sLoop sN u t : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} (hn : n < f.k.toNat)
    (I : BatchLoopInv B n (Nat.le_of_lt hn) sN) (hWrMem : MemStackOr sN u (fun _ => False))
    (hSib : ∀ k : UInt64, k.toNat < 8 → k ≠ (B.off ⟨n, hn⟩).slotL →
      Leg.read t (legPtrAt (offerLongPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode
        (B.off ⟨n, hn⟩).o.takerIsLong) k) =
      Leg.read u (legPtrAt (offerLongPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode
        (B.off ⟨n, hn⟩).o.takerIsLong) k))
    (r : Fin f.k.toNat) (hr : r.val < n) :
    let O := B.off ⟨n, hn⟩
    let pL := offerLongPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
    let sl := if offerTakerBuys O.o.mode O.o.takerIsLong then (B.off r).lpSlot else (B.off r).takerSlot
    Leg.read t (legPtrAt pL sl) =
      if offerTakerBuys O.o.mode O.o.takerIsLong then
        batchPostLpLeg sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun q => (B.off q).toFold) r
      else batchPostTakerLeg sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun q => (B.off q).toFold) r := by
  dsimp only
  cases hb : offerTakerBuys (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong
  · simp only [offerLongPfl, hb, Bool.false_eq_true, ↓reduceIte] at hSib ⊢
    have hPf := (B.off ⟨n, hn⟩).quad.pfL
    simp only [offerLongPfl, hb, Bool.false_eq_true, ↓reduceIte] at hPf
    exact batch_done_leg_preserved hn hWrMem hPf
      (by simp only [BatchStep0Offer.takerSlot, hb, Bool.false_eq_true, ↓reduceIte])
      B.slotDisjTaker (hiTakerSlot B) I.hDoneTaker hSib r hr
  · simp only [offerLongPfl, hb, ↓reduceIte] at hSib ⊢
    have hPf := (B.off ⟨n, hn⟩).quad.pfL
    simp only [offerLongPfl, hb, ↓reduceIte] at hPf
    exact batch_done_leg_preserved hn hWrMem hPf
      (by simp only [BatchStep0Offer.lpSlot, hb, ↓reduceIte])
      B.slotDisjLp (hiLpSlot B) I.hDoneLp hSib r hr

/-- Previously processed offer `r < n` legs on `pS` for `multiGateS`. -/
theorem batch_done_leg_S {f : MatcherFront} {sLoop sN u t : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} (hn : n < f.k.toNat)
    (I : BatchLoopInv B n (Nat.le_of_lt hn) sN) (hWrMem : MemStackOr sN u (fun _ => False))
    (hSib : ∀ k : UInt64, k.toNat < 8 → k ≠ (B.off ⟨n, hn⟩).slotS →
      Leg.read t (legPtrAt (offerShortPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode
        (B.off ⟨n, hn⟩).o.takerIsLong) k) =
      Leg.read u (legPtrAt (offerShortPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode
        (B.off ⟨n, hn⟩).o.takerIsLong) k))
    (r : Fin f.k.toNat) (hr : r.val < n) :
    let O := B.off ⟨n, hn⟩
    let pS := offerShortPfl f.takerData f.lpData O.o.mode O.o.takerIsLong
    let sl := if offerTakerBuys O.o.mode O.o.takerIsLong then (B.off r).takerSlot else (B.off r).lpSlot
    Leg.read t (legPtrAt pS sl) =
      if offerTakerBuys O.o.mode O.o.takerIsLong then
        batchPostTakerLeg sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun q => (B.off q).toFold) r
      else batchPostLpLeg sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun q => (B.off q).toFold) r := by
  dsimp only
  cases hb : offerTakerBuys (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong
  · simp only [offerShortPfl, hb, Bool.false_eq_true, ↓reduceIte] at hSib ⊢
    have hPf := (B.off ⟨n, hn⟩).quad.pfS
    simp only [offerShortPfl, hb, Bool.false_eq_true, ↓reduceIte] at hPf
    exact batch_done_leg_preserved hn hWrMem hPf
      (by simp only [BatchStep0Offer.lpSlot, hb, Bool.false_eq_true, ↓reduceIte])
      B.slotDisjLp (hiLpSlot B) I.hDoneLp hSib r hr
  · simp only [offerShortPfl, hb, ↓reduceIte] at hSib ⊢
    have hPf := (B.off ⟨n, hn⟩).quad.pfS
    simp only [offerShortPfl, hb, ↓reduceIte] at hPf
    exact batch_done_leg_preserved hn hWrMem hPf
      (by simp only [BatchStep0Offer.takerSlot, hb, ↓reduceIte])
      B.slotDisjTaker (hiTakerSlot B) I.hDoneTaker hSib r hr

/-- Step update for `hDoneTaker` / `hDoneLp` from `n` to `n + 1`. -/
theorem batch_done_step {f : MatcherFront} {sLoop sN sNext : SvmState}
    (_B : BatchStep0Hyps f sLoop) {n : Nat} (hn : n < f.k.toNat)
    {p : Ptr} {slotOf : Fin f.k.toNat → UInt64} {postLeg : Fin f.k.toNat → Leg}
    (hDisj : ∀ a b : Fin f.k.toNat, a ≠ b → slotOf a ≠ slotOf b)
    (hHi : ∀ r : Fin f.k.toNat, (slotOf r).toNat < 8)
    (hPrev : ∀ r : Fin f.k.toNat, r.val < n → Leg.read sN (legPtrAt p (slotOf r)) = postLeg r)
    (hSib : ∀ j : UInt64, j.toNat < 8 → j ≠ slotOf ⟨n, hn⟩ →
      Leg.read sNext (legPtrAt p j) = Leg.read sN (legPtrAt p j))
    (hNow : Leg.read sNext (legPtrAt p (slotOf ⟨n, hn⟩)) = postLeg ⟨n, hn⟩)
    (r : Fin f.k.toNat) (hr : r.val < n + 1) :
    Leg.read sNext (legPtrAt p (slotOf r)) = postLeg r := by
  by_cases hlt : r.val < n
  · have hNe : r ≠ ⟨n, hn⟩ := fun e => by
      have := congrArg Fin.val e
      dsimp only at this
      omega
    exact (hSib (slotOf r) (hHi r) (hDisj r ⟨n, hn⟩ hNe)).trans (hPrev r hlt)
  · have heq : r = ⟨n, hn⟩ := Fin.ext (show r.val = n by omega)
    subst heq
    exact hNow

/-- Direct step update for `BatchLoopInv.hDoneTaker`. -/
theorem batch_doneTaker_step {f : MatcherFront} {sLoop sN sNext : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} (hn : n < f.k.toNat)
    (I : BatchLoopInv B n (Nat.le_of_lt hn) sN)
    (hSib : ∀ j : UInt64, j.toNat < 8 → j ≠ (B.off ⟨n, hn⟩).takerSlot →
      Leg.read sNext (legPtrAt f.takerData j) = Leg.read sN (legPtrAt f.takerData j))
    (hOut : SettledTradeOutcome f.dData (AccountView.dataPtr (B.off ⟨n, hn⟩).o.mkt)
      (offerLongPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)
      (offerShortPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)
      (B.off ⟨n, hn⟩).fq0 (B.off ⟨n, hn⟩).px0 sLoop.slot
      (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)).1
      (B.off ⟨n, hn⟩).M0
      (batchHdrL (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)).2.1
        (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)).2.2
        (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)
      (batchHdrS (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)).2.1
        (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)).2.2
        (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)
      (B.off ⟨n, hn⟩).LL0 (B.off ⟨n, hn⟩).LS0 (B.off ⟨n, hn⟩).slotL (B.off ⟨n, hn⟩).slotS sNext) :
    ∀ r : Fin f.k.toNat, r.val < n + 1 →
      Leg.read sNext (legPtrAt f.takerData (B.off r).takerSlot) =
        batchPostTakerLeg sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun q => (B.off q).toFold) r :=
  batch_done_step B hn B.slotDisjTaker (hiTakerSlot B) I.hDoneTaker hSib (by
    unfold batchPostTakerLeg BatchStep0Offer.takerSlot
    by_cases hb : offerTakerBuys (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong = true
    · simpa only [BatchStep0Offer.toFold, hb, ↓reduceIte, offerShortPfl] using hOut.2.2.2.2.2.1
    · simpa only [BatchStep0Offer.toFold, hb, Bool.false_eq_true, ↓reduceIte, offerLongPfl]
        using hOut.2.2.2.2.1)

/-- Direct step update for `BatchLoopInv.hDoneLp`. -/
theorem batch_doneLp_step {f : MatcherFront} {sLoop sN sNext : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} (hn : n < f.k.toNat)
    (I : BatchLoopInv B n (Nat.le_of_lt hn) sN)
    (hSib : ∀ j : UInt64, j.toNat < 8 → j ≠ (B.off ⟨n, hn⟩).lpSlot →
      Leg.read sNext (legPtrAt f.lpData j) = Leg.read sN (legPtrAt f.lpData j))
    (hOut : SettledTradeOutcome f.dData (AccountView.dataPtr (B.off ⟨n, hn⟩).o.mkt)
      (offerLongPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)
      (offerShortPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)
      (B.off ⟨n, hn⟩).fq0 (B.off ⟨n, hn⟩).px0 sLoop.slot
      (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)).1
      (B.off ⟨n, hn⟩).M0
      (batchHdrL (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)).2.1
        (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)).2.2
        (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)
      (batchHdrS (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)).2.1
        (batchFold sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun r => (B.off r).toFold) n (Nat.le_of_lt hn)).2.2
        (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)
      (B.off ⟨n, hn⟩).LL0 (B.off ⟨n, hn⟩).LS0 (B.off ⟨n, hn⟩).slotL (B.off ⟨n, hn⟩).slotS sNext) :
    ∀ r : Fin f.k.toNat, r.val < n + 1 →
      Leg.read sNext (legPtrAt f.lpData (B.off r).lpSlot) =
        batchPostLpLeg sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun q => (B.off q).toFold) r :=
  batch_done_step B hn B.slotDisjLp (hiLpSlot B) I.hDoneLp hSib (by
    unfold batchPostLpLeg BatchStep0Offer.lpSlot
    by_cases hb : offerTakerBuys (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong = true
    · simpa only [BatchStep0Offer.toFold, hb, ↓reduceIte, offerLongPfl] using hOut.2.2.2.2.1
    · simpa only [BatchStep0Offer.toFold, hb, Bool.false_eq_true, ↓reduceIte, offerShortPfl]
        using hOut.2.2.2.2.2.1)

end Percolator.Verify.TypedOp23SettledBatchFresh

#print axioms Percolator.Verify.TypedOp23SettledBatchFresh.batch_freshMem_preserved
#print axioms Percolator.Verify.TypedOp23SettledBatchFresh.batch_done_leg_preserved
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledBatchFresh."
