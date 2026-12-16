import Percolator.Verify.AbstractCompanionSuite
import Percolator.Verify.TypedEwmaAndOcoSpecs
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCompanionOco
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.CPI LeanSVM.Math Percolator LimitMatcher
open LeanSVM.Verify.StructFrameAuto LeanSVM.Verify.DispatchFrameTactic LeanSVM.Verify.MultiAccountFrameAuto

private def OrderBytes (d x : Ptr) : Prop := d.toNat + 256 ≤ x.toNat ∧ x.toNat < d.toNat + 896
private theorem orderAddr {d j : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) :
    (orderPtrAt d j).toNat = d.toNat + 256 + j.toNat * 80 ∧ j.toNat < 8 := by
  have h := UInt64.lt_iff_toNat_lt.mp hj
  simp only [orderPtrAt, BookOff.ordersBase, BookOff.orderStride, MAX_ORDERS, UInt64.toNat_add,
    UInt64.toNat_mul, UInt64.reduceToNat] at h ⊢
  omega
theorem orderBounds {d j : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) :
    d.toNat + 256 ≤ (orderPtrAt d j).toNat ∧ (orderPtrAt d j).toNat + 80 ≤ d.toNat + 896 := by
  obtain ⟨_, _⟩ := orderAddr hd hj
  omega
theorem orderSep {d j sib : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64)
    (hj : j < MAX_ORDERS) (hs : sib < MAX_ORDERS) (hne : sib ≠ j) :
    (orderPtrAt d sib).toNat + 80 ≤ (orderPtrAt d j).toNat ∨
      (orderPtrAt d j).toNat + 80 ≤ (orderPtrAt d sib).toNat := by
  obtain ⟨_, _⟩ := orderAddr hd hj
  obtain ⟨_, _⟩ := orderAddr hd hs
  have : sib.toNat ≠ j.toNat := fun e => hne (UInt64.toNat_inj.mp e)
  omega
private theorem orderIn {d j off w : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS)
    (ho : off.toNat + w.toNat ≤ 80) (hw : 0 < w.toNat) : (orderPtrAt d j + off).toNat + w.toNat ≤ 2 ^ 64 ∧
    ∀ x, inSpan (orderPtrAt d j + off) w x → OrderBytes d x := by
  obtain ⟨a, _⟩ := orderAddr hd hj
  have e : (orderPtrAt d j + off).toNat = d.toNat + 256 + j.toNat * 80 + off.toNat := by
    rw [UInt64.toNat_add, a, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, fun x hx => ?_⟩
  simp only [inSpan, OrderBytes] at hx ⊢
  omega
private theorem orderByte {d j off : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS)
    (ho : off.toNat < 80) (v : UInt8) : WritesWithin (OrderBytes d) (storeU8 (orderPtrAt d j) off v) :=
  (WritesWithin.storeU8 _ _ v).weaken (orderIn hd hj (w := 1) ho (by decide)).2
private theorem orderWord {d j off : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS)
    (ho : off.toNat + 8 ≤ 80) (v : UInt64) : WritesWithin (OrderBytes d) (storeU64 (orderPtrAt d j) off v) :=
  have o := orderIn hd hj (w := 8) ho (by decide)
  (WritesWithin.storeU64 _ _ v o.1).weaken o.2
private theorem guardFrame {m : SolanaM Unit} {R : UInt64 → Prop} {c : Bool} {e : UInt64}
    (h : c = true → WritesWithin R m) : WritesWithin R (SolanaM.require c e >>= fun _ => m) :=
  fun s _ t run => h (bind_require_ok run).1 s () t (bind_require_ok run).2
private theorem readFrame {α : Type} {R : UInt64 → Prop} {m : SolanaM α} [SvmPeel.PureOp m] : WritesWithin R m :=
  WritesWithin.of_pureM_any _ (SvmPeel.PureOp.pureM (m := m))
private theorem clearSlotFrame {d j : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) :
    WritesWithin (OrderBytes d) (clearOrderSlot d j) := by
  have o := orderIn hd hj (off := 0) (w := 80) (by decide) (by decide)
  have zero : WritesWithin (OrderBytes d) (zeroWords (orderPtrAt d j) 0 10) :=
    (WritesWithin.zeroWords _ 0 10 o.1 (by decide)).weaken o.2
  intro s _ t h
  unfold clearOrderSlot at h
  svm_symexec +split h
  all_goals first
    | exact zero _ () _ hzero
    | exact memEqOutside_trans (zero _ () _ hzero)
        (orderByte (off := OrdOff.ocoLink) hd hc_1.1 (by decide) OCO_NONE s () _ ((storeU8_ok_iff ..).mpr hs₁))
private theorem clearAllFrame {d : Ptr} (hd : d.toNat + 896 ≤ 2 ^ 64) (i : UInt64) :
    WritesWithin (OrderBytes d) (clearAllOrdersLoop d i) := by
  induction i using clearAllOrdersLoop.induct with
  | case1 i hi ih => rw [clearAllOrdersLoop, dite_eq_left hi]
                     exact WritesWithin.seqRight (clearSlotFrame hd hi) ih
  | case2 i hi => rw [clearAllOrdersLoop, dite_eq_right hi]
                  exact WritesWithin.pure _ _

/-- The three owner operations share the same authentication and preserve all pinned book keys. -/
theorem limitMatcher_place_and_cancel_require_owner_signer
    {input : Ptr} {s t : SvmState} {ctx owner : AccountView} {ix : LeanSVM.ByteSlice} {prog : Ptr}
    (parsed : parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, prog) s)
    (hd : ctx.dataPtr.toNat + 896 ≤ 2 ^ 64)
    (run : handlePlaceOrder input s = .ok () t ∨ handleCancelOrder input s = .ok () t ∨
      handleCancelAll input s = .ok () t) : s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s owner.keyPtr = readPubkey s (ctx.dataPtr + BookOff.owner) ∧
    (∀ x, x.toNat < ctx.dataPtr.toNat + 256 → t.mem x = s.mem x) ∧
    readPubkey t (ctx.dataPtr + BookOff.owner) = readPubkey s (ctx.dataPtr + BookOff.owner) ∧
    readPubkey t (ctx.dataPtr + BookOff.percolatorProg) = readPubkey s (ctx.dataPtr + BookOff.percolatorProg) ∧
    readPubkey t (ctx.dataPtr + BookOff.dex) = readPubkey s (ctx.dataPtr + BookOff.dex) := by
  suffices out : s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s owner.keyPtr = readPubkey s (ctx.dataPtr + BookOff.owner) ∧
      memEqOutside t.mem s.mem (OrderBytes ctx.dataPtr) by
    have key (off : Ptr) (ho : off.toNat + 32 ≤ 256) :
        readPubkey t (ctx.dataPtr + off) = readPubkey s (ctx.dataPtr + off) := by
      have hn := u64_add_toNat_noWrap (a := ctx.dataPtr) (b := off) (by omega)
      exact readPubkey_eq_of_mem_eq_outside (by omega) out.2.2 fun x hx h => by
        simp only [inSpan, OrderBytes, UInt64.reduceToNat] at hx h
        omega
    exact ⟨out.1, out.2.1, fun x hx => out.2.2 x (fun h => absurd h.1 (Nat.not_le.mpr hx)),
      key _ (by decide), key _ (by decide), key _ (by decide)⟩
  rcases run with h | h | h
  all_goals
    first | unfold handlePlaceOrder at h | unfold handleCancelOrder at h | unfold handleCancelAll at h
    svm_symexec h
    cases parsed.symm.trans hparse
    refine ⟨by assumption, by assumption, ?_⟩
  · refine (?_ : WritesWithin (OrderBytes ctx.dataPtr) _) s () t h
    repeat' first
      | with_reducible apply WritesWithin.seqRight (clearSlotFrame hd ?_)
      | with_reducible exact WritesWithin.pure _ _
      | with_reducible apply WritesWithin.ite
        all_goals intro _
      | with_reducible apply guardFrame
        intro _
      | with_reducible apply WritesWithin.seqRight (orderByte hd ?_ ?_ _)
      | with_reducible apply WritesWithin.seqRight (orderWord hd ?_ ?_ _)
      | with_reducible apply orderByte hd ?_ ?_ _
      | with_reducible apply WritesWithin.bind readFrame
        intro _
    all_goals first | decide | assumption | simp_all
  · exact clearSlotFrame hd hreq_7 s () t h
  · exact clearAllFrame hd 0 s () t h

def ocoCommit (d q slot mid rem fill price now : UInt64) (typ : UInt8) : SolanaM Bool := do
  let order := orderPtrAt d slot
  let link ← loadU8 order OrdOff.ocoLink
  let left := rem - fill
  storeU64 order OrdOff.remainingQty left
  if left == 0 then
    storeU8 order OrdOff.active 0
    storeU8 order OrdOff.ocoLink OCO_NONE
  if typ == OrdType.twap then storeU64 order OrdOff.lastFillSlot now
  let sibling := link.toUInt64
  if sibling < MAX_ORDERS && sibling != slot then
    let p := orderPtrAt d sibling
    if (← loadU8 p OrdOff.active) != 0 && (← loadU64 p OrdOff.marketId) == mid then
      let qty ← loadU64 p OrdOff.remainingQty
      let qty' := qty - (if fill < qty then fill else qty)
      storeU64 p OrdOff.remainingQty qty'
      if qty' == 0 then
        storeU8 p OrdOff.active 0
        storeU8 p OrdOff.ocoLink OCO_NONE
        storeU8 order OrdOff.ocoLink OCO_NONE
      else if left == 0 then storeU8 p OrdOff.ocoLink OCO_NONE
  storeU64 d q price
  storeU64 d (q + 8) fill
  return true

/-- First partial fill of a stop/take-profit/trailing order latches `OrdFlag.triggered`, then commits. -/
def latchCommit (d q slot mid rem fill price now : UInt64) (typ fl : UInt8) (stop : Bool) : SolanaM Bool := do
  if rem - fill > 0 && !((fl &&& OrdFlag.triggered) != 0) && stop then
    storeU8 (orderPtrAt d slot) OrdOff.flags (fl ||| OrdFlag.triggered)
  ocoCommit d q slot mid rem fill price now typ

private theorem noEarlyFalse {c : Prop} [Decidable c] {m : SolanaM Bool} {s t : SvmState}
    (h : (if c then pure false else m) s = .ok true t) : ¬ c ∧ m s = .ok true t := by
  simpa [do_ite_ok_iff, pure_ok_iff] using h
private theorem latchPeel {d q slot mid rem fill price now : UInt64} {typ fl : UInt8} {stop : Bool} {s t : SvmState}
    (h : latchCommit d q slot mid rem fill price now typ fl stop s = .ok true t) :
    ∃ s1, ocoCommit d q slot mid rem fill price now typ s1 = .ok true t := by
  unfold latchCommit at h
  by_cases hc : (rem - fill > 0 && !((fl &&& OrdFlag.triggered) != 0) && stop) = true
  · obtain ⟨_, st, _, h⟩ := (bind_ok_iff ..).mp (by simpa [hc] using h)
    exact ⟨st, h⟩
  · exact ⟨s, by simpa [hc] using h⟩
private theorem fillDone {d q j mid now rem fill price : UInt64} {typ fl : UInt8} {stop : Bool} {s before t : SvmState}
    (act : s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0)
    (h : (if (fill == 0) = true then pure false else latchCommit d q j mid rem fill price now typ fl stop)
      before = .ok true t) :
    ∃ before rem fill price typ, s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 ∧ fill ≠ 0 ∧
      ocoCommit d q j mid rem fill price now typ before = .ok true t :=
  let ⟨s1, c⟩ := latchPeel (noEarlyFalse h).2
  ⟨s1, rem, fill, price, typ, act, fun e => (noEarlyFalse h).1 (beq_iff_eq.mpr e), c⟩
private theorem fillCommit {d o q j now : UInt64} {s t : SvmState}
    (h : tryFillOrderSlot d o q j now s = .ok true t) : ∃ before rem fill price typ,
    s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 ∧ fill ≠ 0 ∧
      ocoCommit d q j (s.readU64 (o + 8)) rem fill price now typ before = .ok true t := by
  obtain ⟨act, h⟩ := noEarlyFalse h
  replace act := fun e => act (beq_iff_eq.mpr e)
  repeat' first
    | exact fillDone act h
    | exact False.elim (Bool.noConfusion ((pure_ok_iff ..).mp h).1)
    | replace h := (noEarlyFalse h).2
    | obtain ⟨_, _, _, h⟩ := step_bind h
    | obtain ⟨_, h⟩ | ⟨_, h⟩ := (do_ite_ok_iff ..).mp h
private theorem subMin (r f : UInt64) : (r - (if f < r then f else r)).toNat = r.toNat - min f.toNat r.toNat := by
  split
  all_goals svm_u64_arith

theorem limitMatcher_oco_sync_reduces_sibling {d o q j now : UInt64} {s t : SvmState}
    (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) (hq : q.toNat + 16 ≤ 144)
    (h : tryFillOrderSlot d o q j now s = .ok true t) : ∃ before rem fill price typ,
    ocoCommit d q j (s.readU64 (o + 8)) rem fill price now typ before = .ok true t ∧
    s.readU8 (orderPtrAt d j + OrdOff.active) ≠ 0 ∧ 0 < fill.toNat ∧
    let sib := (before.readU8 (orderPtrAt d j + OrdOff.ocoLink)).toUInt64
    let p := orderPtrAt d sib
    let r := before.readU64 (p + OrdOff.remainingQty)
    sib < MAX_ORDERS → sib ≠ j → before.readU8 (p + OrdOff.active) ≠ 0 →
    before.readU64 (p + OrdOff.marketId) = s.readU64 (o + 8) → t.readU64 (d + (q + 8)) = fill ∧
    (t.readU64 (p + OrdOff.remainingQty)).toNat = r.toNat - min fill.toNat r.toNat ∧
    (r ≤ fill → t.readU64 (p + OrdOff.remainingQty) = 0 ∧ t.readU8 (p + OrdOff.active) = 0) := by
  obtain ⟨u, rem, fill, price, typ, hu, hf, commit⟩ := fillCommit h
  refine ⟨u, rem, fill, price, typ, commit, hu, Nat.pos_of_ne_zero (fun hn => hf (UInt64.toNat_inj.mp hn)), ?_⟩
  dsimp only
  intro hs hn ha hm
  unfold ocoCommit at commit
  svm_symexec +split commit
  all_goals
    generalize (u.readU8 (orderPtrAt d j + OrdOff.ocoLink)).toUInt64 = sib at *
    have sep := orderSep hd hj hs hn
    have bS := orderBounds hd hs
    generalize orderPtrAt d sib = ps at *
    first
      | exact absurd ⟨fun e => ha ((Eq.symm (by svm_frame_close)).trans e), (by svm_frame_close : _ = _).trans hm⟩ hc_2
      | let witness {st : SvmState} (_ : st.readU8 (ps + OrdOff.active) ≠ 0) := st
        have eR : (witness hc_2.1).readU64 (ps + OrdOff.remainingQty) = u.readU64 (ps + OrdOff.remainingQty) := by
          dsimp only [witness]
          svm_frame_close
        dsimp only [witness] at eR
        simp only [eR] at *
        generalize u.readU64 (ps + OrdOff.remainingQty) = r at *
        refine ⟨by svm_frame_close, ?_, fun hr => ?_⟩
        · rw [show t.readU64 (ps + OrdOff.remainingQty) = r - (if fill < r then fill else r) by svm_frame_close, subMin]
        · have z : r - (if fill < r then fill else r) = 0 := by simp [UInt64.not_lt.mpr hr]
          first | exact absurd z hc_3 | exact ⟨(by svm_frame_close : _ = _).trans z, by svm_frame_close⟩

private theorem ocoCommit_order_frame {d q j mid rem fill price now : UInt64} {typ : UInt8} {before t : SvmState}
    (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) (hq : q.toNat + 16 ≤ 144)
    (h : ocoCommit d q j mid rem fill price now typ before = .ok true t) :
    t.readU8 (orderPtrAt d j + OrdOff.flags) = before.readU8 (orderPtrAt d j + OrdOff.flags) ∧
    t.readU64 (orderPtrAt d j + OrdOff.remainingQty) = rem - fill := by
  unfold ocoCommit at h
  svm_symexec +split h
  all_goals
    have bJ := orderBounds hd hj
    try
      have hsn : (before.readU8 (orderPtrAt d j + OrdOff.ocoLink)).toUInt64 < MAX_ORDERS ∧
          (before.readU8 (orderPtrAt d j + OrdOff.ocoLink)).toUInt64 ≠ j := by assumption
      have bS := orderBounds hd hsn.1
      have sep := orderSep hd hj hsn.1 hsn.2
      generalize orderPtrAt d (before.readU8 (orderPtrAt d j + OrdOff.ocoLink)).toUInt64 = ps at *
    generalize orderPtrAt d j = pj at *
    exact ⟨by svm_frame_close, by svm_frame_close⟩
private theorem fillDoneL {d q j mid now rem fill price : UInt64} {typ fl : UInt8} {stop : Bool} {before t : SvmState}
    (hs : stop = true)
    (h : (if (fill == 0) = true then pure false else latchCommit d q j mid rem fill price now typ fl stop) before =
      .ok true t) : ∃ before fill price typ,
      latchCommit d q j mid rem fill price now typ fl true before = .ok true t := by
  subst hs
  exact ⟨before, fill, price, typ, (noEarlyFalse h).2⟩
open Lean Elab Tactic Meta in
local elab "cont_ite " h:ident : tactic => withMainContext do
  let some (_, lhs, _) := (← instantiateMVars (← getLocalDeclFromUserName h.getId).type).eq? | throwError "ci"
  if (← whnfCore lhs.appFn!).isAppOf ``ite then evalTactic (← `(tactic| replace $h:ident := (noEarlyFalse $h).2))
  else throwError "ci"
local macro "fill_loop " h:ident : tactic => `(tactic| repeat' first
  | exact fillDoneL (by decide) $h | exact False.elim (Bool.noConfusion ((pure_ok_iff ..).mp $h).1)
  | cont_ite $h | obtain ⟨_, _, _, $h:ident⟩ := (bind_ok_iff ..).mp $h
  | obtain ⟨_, $h:ident⟩ | ⟨_, $h:ident⟩ := (do_ite_ok_iff ..).mp $h)

/-- The first partial fill of an untriggered stop/take-profit/trailing order persists `OrdFlag.triggered`. -/
theorem tryFillOrderSlot_partial_stop_latches_triggered {d o q j now : UInt64} {s t : SvmState}
    (hd : d.toNat + 896 ≤ 2 ^ 64) (hj : j < MAX_ORDERS) (hq : q.toNat + 16 ≤ 144)
    (h : tryFillOrderSlot d o q j now s = .ok true t)
    (hu : s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.triggered = 0)
    (hk : s.readU8 (orderPtrAt d j + OrdOff.orderType) = OrdType.stopLoss ∨
      s.readU8 (orderPtrAt d j + OrdOff.orderType) = OrdType.takeProfit ∨
      s.readU8 (orderPtrAt d j + OrdOff.orderType) = OrdType.trailingStop)
    (hpart : t.readU64 (orderPtrAt d j + OrdOff.remainingQty) ≠ 0) :
    t.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.triggered ≠ 0 := by
  have hLatch : ∃ b fill price typ, latchCommit d q j (s.readU64 (o + 8))
      (s.readU64 (orderPtrAt d j + OrdOff.remainingQty)) fill price now typ
      (s.readU8 (orderPtrAt d j + OrdOff.flags)) true b = .ok true t := by
    unfold tryFillOrderSlot at h
    repeat (first | svm_peel_step_ext h | cont_ite h)
    obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
    have h := AbstractCompanionSuite.optionalFillChecks h
    rcases hk with hT | hT | hT
    all_goals
      rw [hT] at h
      simp only [OrdType.stopLoss, OrdType.takeProfit, OrdType.trailingStop, OrdType.limit,
        beq_self_eq_true, ↓reduceIte] at h
      fill_loop h
  obtain ⟨b, fill, price, typ, hl⟩ := hLatch
  unfold latchCommit at hl
  by_cases hc : (s.readU64 (orderPtrAt d j + OrdOff.remainingQty) - fill > 0 &&
      !((s.readU8 (orderPtrAt d j + OrdOff.flags) &&& OrdFlag.triggered) != 0) && true) = true
  · obtain ⟨_, st, hst, hrest⟩ := (bind_ok_iff ..).mp (by simpa [hc] using hl)
    obtain ⟨hf, _⟩ := ocoCommit_order_frame hd hj hq hrest
    rw [hf, (storeU8_ok_iff ..).mp hst, readU8_writeU8_same]
    generalize s.readU8 (orderPtrAt d j + OrdOff.flags) = x
    revert x
    decide
  · exfalso
    have hr := (ocoCommit_order_frame hd hj hq (by simpa [hc] using hl)).2
    have hpos : (s.readU64 (orderPtrAt d j + OrdOff.remainingQty) - fill > 0) = true := by
      rw [← hr]
      simpa [UInt64.pos_iff_ne_zero] using hpart
    exact hc (by simp [hpos, hu])

end Percolator.Verify.AbstractCompanionOco

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompanionOco."
