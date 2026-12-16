import Percolator.Verify.AbstractExactCoreSpecTradeStack
import Percolator.Verify.AbstractWindDownBookTradeFrame
import Percolator.Verify.AbstractMode4BothImModes
import LeanSVM.Verify.Hygiene

/-!
# One `tradeCore` call of the compiled netting kernel `tradeNettedCore`

`tradeNettedCore` runs `tradeCore` up to three times on a stack-allocated sub-args block. `Call` records
one such run with the block contents pinned at its entry state, and `Netted` is the netting decision of
the kernel as a chain of optional stages (close, hand-off, open), generic in the per-call relation.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecNettedCall

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.AbstractTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.AbstractExactCoreSpecTradeStack (Stk)

/-- The three sub-args words `tradeNettedCore` writes once and every `tradeCore` call reads back. -/
structure Pins (u : SvmState) (sub key : Ptr) (px fc : UInt64) : Prop where
  key : u.readU64 (sub + TradeArgs.mktKeyOff) = key
  px : u.readU64 (sub + TradeArgs.execPriceOff) = px
  fc : u.readU64 (sub + TradeArgs.freshCtxOff) = fc

/-- One `tradeCore` call of the netting: from `s` the mode and quantity stores reach the call-entry state
    `u` (stack-only), whose sub-args block reads `(key, md, q, px, fc)`, and `tradeCore` runs to `t`. -/
structure Call (d m pL pS sub key : Ptr) (px fc cur : UInt64) (md : UInt8) (q : UInt64)
    (s u t : SvmState) : Prop where
  mem : MemStackOr s u (fun _ => False)
  spEq : u.stackSp = s.stackSp
  slot : u.slot = cur
  mode : u.readU8 (sub + TradeArgs.modeOff) = md
  qty : u.readU64 (sub + TradeArgs.qtyOff) = q
  pins : Pins u sub key px fc
  room : StackRoom u 1056
  run : tradeCore d m pL pS sub u = .ok () t

/-- The smaller of two words, in the compiled form `if a < b then a else b`. -/
def minW (a b : UInt64) : UInt64 := if a < b then a else b

theorem minW_le_left (a b : UInt64) : (minW a b).toNat ≤ a.toNat := by
  unfold minW
  split
  · exact Nat.le_refl _
  · exact Nat.le_of_not_lt fun x => ‹¬ a < b› (UInt64.lt_iff_toNat_lt.mpr x)

theorem eq_zero_of_not_pos {a : UInt64} (h : ¬ a > 0) : a = 0 := by
  exact UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos fun x => h (UInt64.lt_iff_toNat_lt.mpr x))

/-- Case split of a successful run of a conditional. -/
theorem ite_run {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α} {r : α} {s t : SvmState}
    (h : (if c then a else b) s = .ok r t) : (c ∧ a s = .ok r t) ∨ (¬ c ∧ b s = .ok r t) := by
  split at h
  · exact Or.inl ⟨‹c›, h⟩
  · exact Or.inr ⟨‹¬ c›, h⟩

/-- No-wrap facts of the netting split `qty = cBoth + cHo + rem2`. -/
theorem split_nat {qty cBoth cHo : UInt64} (h1 : cBoth.toNat ≤ qty.toNat)
    (h2 : cHo.toNat ≤ (qty - cBoth).toNat) :
    cBoth.toNat + cHo.toNat + (qty - cBoth - cHo).toNat = qty.toNat := by
  have e1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)
  have e2 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h2)
  omega

variable {d m pL pS sub key : Ptr} {px fc cur q : UInt64} {md : UInt8} {s u t : SvmState} {n : Nat}

/-- A word of the sub-args block (above the stack pointer) survives a `QuadWall`-framed kernel. -/
theorem readU64_above (qf : QuadFrame d m pL pS) {off : UInt64} (ho : off.toNat + 8 ≤ 40)
    (hLo : s.stackSp.toNat ≤ sub.toNat) (hHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hMem : SymExec.MemBelowSpOr s t (QuadWall d m pL pS)) :
    t.readU64 (sub + off) = s.readU64 (sub + off) := by
  have hm : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have e : (sub + off).toNat = sub.toNat + off.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  refine HandlerAuto.MemBelowBoundOr.readU64_eq_of_disj hMem (by omega) (by omega) fun x hx hw => ?_
  have hlt : x.toNat < STACK_MEM_HI.toNat := by
    simp only [inSpan, UInt64.reduceToNat] at hx
    omega
  rcases hw with hd | hm | h1 | h2
  · exact absurd hlt (Nat.not_lt.mpr (Nat.le_trans qf.pfL.vd.1 hd.1))
  · exact absurd hlt (Nat.not_lt.mpr (Nat.le_trans qf.pfL.vm.1 hm.1))
  · exact absurd hlt (Nat.not_lt.mpr (Nat.le_trans qf.pfL.vp.1 h1.1))
  · exact absurd hlt (Nat.not_lt.mpr (Nat.le_trans qf.pfS.vp.1 h2.1))

theorem Pins.above (qf : QuadFrame d m pL pS) (p : Pins s sub key px fc)
    (hLo : s.stackSp.toNat ≤ sub.toNat) (hHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hMem : SymExec.MemBelowSpOr s t (QuadWall d m pL pS)) : Pins t sub key px fc :=
  ⟨(readU64_above qf (by decide) hLo hHi hMem).trans p.key,
    (readU64_above qf (by decide) hLo hHi hMem).trans p.px,
    (readU64_above qf (by decide) hLo hHi hMem).trans p.fc⟩

/-- Walk invariant of `tradeNettedCore` between calls: the sub-args block sits above the stack pointer
    with its three persistent words pinned, the slot is `cur`, and `n` bytes of stack remain. -/
structure At (s : SvmState) (sub key : Ptr) (px fc cur : UInt64) (n : Nat) : Prop where
  lo : s.stackSp.toNat ≤ sub.toNat
  hi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat
  room : n ≤ s.stackSp.toNat
  slot : s.slot = cur
  pins : Pins s sub key px fc

/-- A stack-only step keeps the walk invariant. -/
theorem At.stk (qf : QuadFrame d m pL pS) {k : Nat} (a : At s sub key px fc cur n)
    (f : SymExec.SymFrame (fun _ => False) s t) (st : StackStep s t k) :
    At t sub key px fc cur (n - k) ∧ Stk s t k := by
  have hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := a.lo
    have := a.hi
    omega
  have lo := a.room
  have st' := st
  unfold StackStep at st'
  exact ⟨⟨Nat.le_trans st.2 a.lo, a.hi, by omega, f.slotEq.trans a.slot,
    a.pins.above qf a.lo a.hi (f.mem.weaken fun _ hx => hx.elim)⟩, f.mem.to_memStackOr hi, st⟩

/-- What one `tradeCore` call of the netting leaves behind: its stack bound, the persistent sub-args
    words, and (for the non-final modes) the slot. -/
theorem Call.post (qf : QuadFrame d m pL pS) (c : Call d m pL pS sub key px fc cur md q s u t)
    (hLo : s.stackSp.toNat ≤ sub.toNat) (hHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hmd : md = 0 ∨ md = 1 ∨ md = 2 ∨ md = 3) :
    StackStep s t 1056 ∧ Pins t sub key px fc ∧ (md ≠ 0 → t.slot = cur) := by
  have pins := c.pins.above qf (c.spEq ▸ hLo) hHi (AbstractWindDownBookTradeFrame.core_frame qf c.room c.run)
  rcases hmd with e | e | e | e
  · obtain ⟨-, -, st⟩ := AbstractMode4BothImCore.tradeCore_mode0_im qf c.room (c.mode.trans e) c.run
    exact ⟨AbstractKernelInvPfl.StackStep.of_eq c.spEq st, pins, fun h => absurd e h⟩
  · obtain ⟨-, -, st, sl⟩ := AbstractMode4BothImModes.tradeCore_mode1_nonInc qf c.room (c.mode.trans e) c.run
    exact ⟨AbstractKernelInvPfl.StackStep.of_eq c.spEq st, pins, fun _ => sl.trans c.slot⟩
  · obtain ⟨-, -, st, sl⟩ := AbstractMode4BothImModes.tradeCore_mode23_im_nonInc qf c.room
      (Or.inl (c.mode.trans e)) c.run
    exact ⟨AbstractKernelInvPfl.StackStep.of_eq c.spEq st, pins, fun _ => sl.trans c.slot⟩
  · obtain ⟨-, -, st, sl⟩ := AbstractMode4BothImModes.tradeCore_mode23_im_nonInc qf c.room
      (Or.inr (c.mode.trans e)) c.run
    exact ⟨AbstractKernelInvPfl.StackStep.of_eq c.spEq st, pins, fun _ => sl.trans c.slot⟩

/-- The walk invariant after a non-final `tradeCore` call. -/
theorem At.after (qf : QuadFrame d m pL pS) (a : At s sub key px fc cur n)
    (c : Call d m pL pS sub key px fc cur md q s u t) (hmd : md = 1 ∨ md = 2 ∨ md = 3) :
    At t sub key px fc cur (n - 1056) ∧ StackStep s t 1056 := by
  obtain ⟨st, pins, sl⟩ := c.post qf a.lo a.hi (Or.inr hmd)
  have lo := a.room
  have st' := st
  unfold StackStep at st'
  refine ⟨⟨Nat.le_trans st.2 a.lo, a.hi, by omega, sl ?_, pins⟩, st⟩
  rintro rfl
  rcases hmd with e | e | e
  all_goals exact absurd e (by decide)

/-- The per-call relation of the factoring: some call-entry state `u` with a `Call` record. -/
def CallC (d m key : Ptr) (px fc cur : UInt64) (sub pL pS : Ptr) (md : UInt8) (q : UInt64)
    (s t : SvmState) : Prop := ∃ u, Call d m pL pS sub key px fc cur md q s u t

/-- Peel the mode and quantity stores and one `tradeCore` call off a continuation. -/
theorem sub_call {α : Type} {k : Unit → SolanaM α} {r : α} (a : At s sub key px fc cur n) (hn : 1056 ≤ n)
    (run : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore d m pL pS sub >>= k) s = .ok r t) :
    ∃ u s', Call d m pL pS sub key px fc cur md q s u s' ∧ k () s' = .ok r t := by
  have hSubLo := a.lo
  have hSubHi := a.hi
  svm_symexec run 2
  obtain ⟨_, s', hc, run⟩ := (bind_ok_iff ..).mp run
  have esp : s₂.stackSp = s.stackSp := UInt64.toNat_inj.mp (Nat.le_antisymm hstack.2 hstack.1)
  have lo := a.room
  have espN := congrArg UInt64.toNat esp
  refine ⟨s₂, s', ⟨(show SymExec.MemBelowBoundOr STACK_MEM_HI.toNat s s₂ (fun _ => False) by
      svm_frame_close).to_memStackOr (Nat.le_refl _), esp, hframe.slotEq.trans a.slot, by svm_frame_close,
    by svm_frame_close, ⟨?_, ?_, ?_⟩, ⟨by omega, by omega⟩, hc⟩, run⟩
  · exact (show s₂.readU64 (sub + TradeArgs.mktKeyOff) = s.readU64 (sub + TradeArgs.mktKeyOff) by
      svm_frame_close).trans a.pins.key
  · exact (show s₂.readU64 (sub + TradeArgs.execPriceOff) = s.readU64 (sub + TradeArgs.execPriceOff) by
      svm_frame_close).trans a.pins.px
  · exact (show s₂.readU64 (sub + TradeArgs.freshCtxOff) = s.readU64 (sub + TradeArgs.freshCtxOff) by
      svm_frame_close).trans a.pins.fc

/-- The same peel for the close call, whose stores also write `allowWideClose`. -/
theorem sub_call1 {α : Type} {k : Unit → SolanaM α} {r : α} {wide : UInt8} (a : At s sub key px fc cur n)
    (hn : 1056 ≤ n)
    (run : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_allowWideClose sub wide >>= fun _ =>
      TradeArgs.set_qty sub q >>= fun _ => tradeCore d m pL pS sub >>= k) s = .ok r t) :
    ∃ u s', Call d m pL pS sub key px fc cur md q s u s' ∧ k () s' = .ok r t := by
  have hSubLo := a.lo
  have hSubHi := a.hi
  svm_symexec run 3
  obtain ⟨_, s', hc, run⟩ := (bind_ok_iff ..).mp run
  have esp : s₃.stackSp = s.stackSp := UInt64.toNat_inj.mp (Nat.le_antisymm hstack.2 hstack.1)
  have lo := a.room
  have espN := congrArg UInt64.toNat esp
  refine ⟨s₃, s', ⟨(show SymExec.MemBelowBoundOr STACK_MEM_HI.toNat s s₃ (fun _ => False) by
      svm_frame_close).to_memStackOr (Nat.le_refl _), esp, hframe.slotEq.trans a.slot, by svm_frame_close,
    by svm_frame_close, ⟨?_, ?_, ?_⟩, ⟨by omega, by omega⟩, hc⟩, run⟩
  · exact (show s₃.readU64 (sub + TradeArgs.mktKeyOff) = s.readU64 (sub + TradeArgs.mktKeyOff) by
      svm_frame_close).trans a.pins.key
  · exact (show s₃.readU64 (sub + TradeArgs.execPriceOff) = s.readU64 (sub + TradeArgs.execPriceOff) by
      svm_frame_close).trans a.pins.px
  · exact (show s₃.readU64 (sub + TradeArgs.freshCtxOff) = s.readU64 (sub + TradeArgs.freshCtxOff) by
      svm_frame_close).trans a.pins.fc

end Percolator.Verify.AbstractExactCoreSpecNettedCall

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecNettedCall."
