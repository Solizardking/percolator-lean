import Percolator.Verify.AbstractOp23SettledBatchMktPres

/-!
Non-vacuous `freshCtx` stack-bound, 5-word `freshCtx` preservation, and previously-processed slot
outcome helpers for `AbstractOp23SettledBatchFrame` and `AbstractOp23SettledBatchDerive` (#145 Astra P1 #1).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledBatchFresh
open Percolator.Verify.AbstractReduceOnlyMatcherFront Percolator.Verify.AbstractReduceOnlyMatcherCpi

open LeanSVM LeanSVM.Verify Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.AbstractOp23SettledBatchModel Percolator.Verify.AbstractOp23SettledBatchHyps
open Percolator.Verify.AbstractOp23SettledBatchInv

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
  have hNe : r ≠ ⟨n, hn⟩ := Fin.ne_of_val_ne (Nat.ne_of_lt hr)
  exact (hSib (slotOf r) (hHi r) (hSl ▸ hDisj r ⟨n, hn⟩ hNe)).trans
    ((Leg.read_eq_of_memStackOr (hPf.leg (hHi r)).vl hWrMem fun _ _ h => h).trans (hDoneInv r hr))

/-- A slot untouched by offers `r ≤ n` keeps its `sLoop` leg across `matcherOfferWrite` + `hSib`. -/
private theorem batch_untouched_leg {f : MatcherFront} {sLoop sN u t : SvmState}
    {B : BatchStep0Hyps f sLoop} {n : Nat} (hn : n < f.k.toNat)
    (hWrMem : MemStackOr sN u (fun _ => False))
    {p : Ptr} {sl : UInt64} {slotOf : Fin f.k.toNat → UInt64}
    (hPf : PFrame f.dData (AccountView.dataPtr (B.off ⟨n, hn⟩).o.mkt) p)
    (hSl : slotOf ⟨n, hn⟩ = sl)
    (hUntInv : ∀ j : UInt64, j.toNat < 8 → (∀ r : Fin f.k.toNat, r.val < n → slotOf r ≠ j) →
      Leg.read sN (legPtrAt p j) = Leg.read sLoop (legPtrAt p j))
    (hSib : ∀ k : UInt64, k.toNat < 8 → k ≠ sl → Leg.read t (legPtrAt p k) = Leg.read u (legPtrAt p k))
    {j : UInt64} (hj : j.toNat < 8)
    (hUnt : ∀ r : Fin f.k.toNat, r.val ≤ n → slotOf r ≠ j) :
    Leg.read t (legPtrAt p j) = Leg.read sLoop (legPtrAt p j) :=
  (hSib j hj (Ne.symm (hSl ▸ hUnt ⟨n, hn⟩ (Nat.le_refl _)))).trans
    ((Leg.read_eq_of_memStackOr (hPf.leg hj).vl hWrMem fun _ _ h => h).trans
      (hUntInv j hj fun r hr => hUnt r (Nat.le_of_lt hr)))

/-- Role alignment of one offer: a two-sided fact about its (long, short) portfolio/slot pairs is
    the same fact about its (taker, lp) pairs, with the per-side values swapped when the taker buys. -/
theorem offer_roles {f : MatcherFront} {sLoop : SvmState} {i : Fin f.k.toNat}
    (O : BatchStep0Offer f sLoop i) {α β : Type} (Q : Ptr → UInt64 → α → β → Prop) (a a' : α) (b b' : β) :
    (Q (offerLongPfl f.takerData f.lpData O.o.mode O.o.takerIsLong) O.slotL a b ∧
      Q (offerShortPfl f.takerData f.lpData O.o.mode O.o.takerIsLong) O.slotS a' b') ↔
    (Q f.takerData O.takerSlot (if offerTakerBuys O.o.mode O.o.takerIsLong then a' else a)
        (if offerTakerBuys O.o.mode O.o.takerIsLong then b' else b) ∧
      Q f.lpData O.lpSlot (if offerTakerBuys O.o.mode O.o.takerIsLong then a else a')
        (if offerTakerBuys O.o.mode O.o.takerIsLong then b else b')) := by
  unfold BatchStep0Offer.takerSlot BatchStep0Offer.lpSlot offerLongPfl offerShortPfl
  cases offerTakerBuys O.o.mode O.o.takerIsLong
  · exact Iff.rfl
  · exact and_comm

/-- Both role slots of every offer are in range. -/
theorem batch_slot_hi {f : MatcherFront} {sLoop : SvmState} (B : BatchStep0Hyps f sLoop)
    (r : Fin f.k.toNat) : (B.off r).takerSlot.toNat < 8 ∧ (B.off r).lpSlot.toNat < 8 :=
  (offer_roles (B.off r) (fun _ sl (_ : Unit) (_ : Unit) => sl.toNat < 8) () () () ()).mp
    ⟨(B.off r).hiL, (B.off r).hiS⟩

/-- Leg frame of both portfolios across offer `n` (`matcherOfferWrite` then a core run `u → t` that keeps
    sibling legs): legs of processed offers `r < n` hold their post-trade values and every slot
    untouched by offers `r ≤ n` still holds its `sLoop` leg, in the `multiGateL` / `multiGateS` form. -/
theorem batch_role_legs {f : MatcherFront} {sLoop sN u t : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} (hn : n < f.k.toNat)
    (I : BatchLoopInv B n (Nat.le_of_lt hn) sN) (hWrMem : MemStackOr sN u (fun _ => False)) :
    let O := B.off ⟨n, hn⟩
    let Q := fun (p : Ptr) (sl : UInt64) (slotOf : Fin f.k.toNat → UInt64) (post : Fin f.k.toNat → Leg) =>
      (∀ k : UInt64, k.toNat < 8 → k ≠ sl → Leg.read t (legPtrAt p k) = Leg.read u (legPtrAt p k)) →
      (∀ r : Fin f.k.toNat, r.val < n → Leg.read t (legPtrAt p (slotOf r)) = post r) ∧
      ∀ j : UInt64, j.toNat < 8 → (∀ r : Fin f.k.toNat, r.val ≤ n → slotOf r ≠ j) →
        Leg.read t (legPtrAt p j) = Leg.read sLoop (legPtrAt p j)
    Q (offerLongPfl f.takerData f.lpData O.o.mode O.o.takerIsLong) O.slotL
      (fun r => if offerTakerBuys O.o.mode O.o.takerIsLong then (B.off r).lpSlot else (B.off r).takerSlot)
      (fun r => if offerTakerBuys O.o.mode O.o.takerIsLong then
          batchPostLpLeg sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun q => (B.off q).toFold) r
        else batchPostTakerLeg sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun q => (B.off q).toFold) r) ∧
    Q (offerShortPfl f.takerData f.lpData O.o.mode O.o.takerIsLong) O.slotS
      (fun r => if offerTakerBuys O.o.mode O.o.takerIsLong then (B.off r).takerSlot else (B.off r).lpSlot)
      (fun r => if offerTakerBuys O.o.mode O.o.takerIsLong then
          batchPostTakerLeg sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun q => (B.off q).toFold) r
        else batchPostLpLeg sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun q => (B.off q).toFold) r) := by
  intro O Q
  obtain ⟨pfT, pfP⟩ := (offer_roles O (fun p _ (_ : Unit) (_ : Unit) =>
    PFrame f.dData (AccountView.dataPtr O.o.mkt) p) () () () ()).mp ⟨O.quad.pfL, O.quad.pfS⟩
  have key : Q f.takerData O.takerSlot (fun r => (B.off r).takerSlot)
        (batchPostTakerLeg sLoop.slot B.D0 B.Ht0 B.Hlp0 fun q => (B.off q).toFold) ∧
      Q f.lpData O.lpSlot (fun r => (B.off r).lpSlot)
        (batchPostLpLeg sLoop.slot B.D0 B.Ht0 B.Hlp0 fun q => (B.off q).toFold) :=
    ⟨fun hSib => ⟨batch_done_leg_preserved hn hWrMem pfT rfl B.slotDisjTaker
        (fun q => (batch_slot_hi B q).1) I.hDoneTaker hSib,
      fun _ hj hUnt => batch_untouched_leg hn hWrMem pfT rfl I.hUntTaker hSib hj hUnt⟩,
    fun hSib => ⟨batch_done_leg_preserved hn hWrMem pfP rfl B.slotDisjLp
        (fun q => (batch_slot_hi B q).2) I.hDoneLp hSib,
      fun _ hj hUnt => batch_untouched_leg hn hWrMem pfP rfl I.hUntLp hSib hj hUnt⟩⟩
  refine (offer_roles O Q _ _ _ _).mpr ?_
  revert key
  cases offerTakerBuys O.o.mode O.o.takerIsLong
  all_goals exact id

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
  · have hNe : r ≠ ⟨n, hn⟩ := Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
    exact (hSib (slotOf r) (hHi r) (hDisj r ⟨n, hn⟩ hNe)).trans (hPrev r hlt)
  · have heq : r = ⟨n, hn⟩ := Fin.ext (show r.val = n by omega)
    subst heq
    exact hNow

end Percolator.Verify.AbstractOp23SettledBatchFresh

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledBatchFresh."
