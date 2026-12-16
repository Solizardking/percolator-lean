import Percolator.Verify.AbstractExactCoreSpecNettedCap
import LeanSVM.Verify.Hygiene

/-!
# Factoring compiled `tradeNettedCore` into its `tradeCore` calls

`tradeNettedCore_split` walks the compiled netting kernel backward from a successful run and returns the
netting decision as a `Netted` chain of `Call`s on the stack-allocated sub-args block.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecNettedSplit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.AbstractTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.AbstractExactCoreSpecTradeStack (Stk)
open Percolator.Verify.AbstractExactCoreSpecNettedCall Percolator.Verify.AbstractExactCoreSpecNettedCap

variable {C : Ptr → Ptr → Ptr → UInt8 → UInt64 → SvmState → SvmState → Prop}
variable {d m pB pS args sub key : Ptr} {px fc cur mid rem1 rem2 : UInt64} {s s' t : SvmState} {n : Nat}

/-- Close stage: one mode-1 call (seller's long against buyer's short) when `cBoth > 0`. -/
def CloseStage (C : Ptr → Ptr → UInt8 → UInt64 → SvmState → SvmState → Prop) (pB pS : Ptr)
    (cBoth : UInt64) (s0 s1 : SvmState) : Prop :=
  (0 < cBoth ∧ C pS pB 1 cBoth s0 s1) ∨ (cBoth = 0 ∧ s1 = s0)

/-- Hand-off stage on the remainder `rem1`: after re-reading both close caps (exactly), one mode-2 call (seller's
    long to the buyer), else one mode-3 call (buyer's short to the seller), else nothing. `cHo` is the
    quantity handed off. -/
def HoStage (C : Ptr → Ptr → UInt8 → UInt64 → SvmState → SvmState → Prop) (m pB pS : Ptr)
    (mid rem1 cHo : UInt64) (s1 s2 : SvmState) : Prop :=
  (rem1 = 0 ∧ cHo = 0 ∧ s2 = s1) ∨
  (0 < rem1 ∧ ∃ remS remB sc sd, CapRun m pS mid SIDE_LONG s1 remS sc ∧
    CapRun m pB mid SIDE_SHORT sc remB sd ∧ Stk s1 sd 16 ∧
    ((0 < remS ∧ cHo = minW rem1 remS ∧ C pS pB 2 cHo sd s2) ∨
     (remS = 0 ∧ 0 < remB ∧ cHo = minW rem1 remB ∧ C pB pS 3 cHo sd s2) ∨
     (remS = 0 ∧ remB = 0 ∧ cHo = 0 ∧ s2 = sd)))

/-- Open stage: one mode-0 call (buyer long, seller short) on the final remainder `rem2`. -/
def OpenStage (C : Ptr → Ptr → UInt8 → UInt64 → SvmState → SvmState → Prop) (pB pS : Ptr)
    (rem2 : UInt64) (s2 s' : SvmState) : Prop :=
  (0 < rem2 ∧ C pB pS 0 rem2 s2 s') ∨ (rem2 = 0 ∧ s' = s2)

/-- `tradeNettedCore` after the close stage and the hand-off stage (verbatim kernel join point). -/
def tailJp (d m pB pS sub : Ptr) (rem2 : UInt64) : SolanaM Unit :=
  if rem2 > 0 then do
    TradeArgs.set_mode sub 0
    TradeArgs.set_qty sub rem2
    tradeCore d m pB pS sub
  else pure ()

/-- `tradeNettedCore` after the close stage (verbatim kernel join point). -/
def nettedTail (d m pB pS sub : Ptr) (mid rem1 : UInt64) : SolanaM Unit :=
  if rem1 > 0 then do
    let remS ← legCloseCapU64 m pS mid SIDE_LONG
    let remB ← legCloseCapU64 m pB mid SIDE_SHORT
    if remS > 0 then do
      TradeArgs.set_mode sub 2
      TradeArgs.set_qty sub (if rem1 < remS then rem1 else remS)
      tradeCore d m pS pB sub
      tailJp d m pB pS sub (rem1 - if rem1 < remS then rem1 else remS)
    else if remB > 0 then do
      TradeArgs.set_mode sub 3
      TradeArgs.set_qty sub (if rem1 < remB then rem1 else remB)
      tradeCore d m pB pS sub
      tailJp d m pB pS sub (rem1 - if rem1 < remB then rem1 else remB)
    else tailJp d m pB pS sub rem1
  else tailJp d m pB pS sub rem1

/-- A `legCloseCapU64` run is stack-only and keeps the walk invariant. -/
theorem At.cap (qf : QuadFrame d m pB pS) {p : Ptr} {side : UInt8} {r : UInt64} (a : At s sub key px fc cur n)
    (hn : 8 ≤ n) (run : legCloseCapU64 m p mid side s = .ok r t) :
    At t sub key px fc cur (n - 8) ∧ Stk s t 8 ∧ CapRun m p mid side s r t := by
  have lo := a.lo
  have hi := a.hi
  have room := a.room
  obtain ⟨f, st⟩ := AbstractOpenStepNet.legCloseCapU64_frame (by omega) (by omega) run
  exact ⟨(a.stk qf f st).1, (a.stk qf f st).2, legCloseCapU64_exact ⟨by omega, by omega⟩ run⟩

theorem jp_split (qf : QuadFrame d m pB pS) (a : At s sub key px fc cur n) (hn : 1056 ≤ n)
    (h : tailJp d m pB pS sub rem2 s = .ok () t) :
    OpenStage (CallC d m key px fc cur sub) pB pS rem2 s t ∧ StackStep s t 1056 := by
  unfold tailJp at h
  split at h
  next hp =>
    obtain ⟨u, t', c, hk⟩ := sub_call (k := pure) a hn (by simpa only [bind_pure] using h)
    cases hk
    exact ⟨Or.inl ⟨hp, u, c⟩, (c.post qf a.lo a.hi (Or.inl rfl)).1⟩
  next hp =>
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨Or.inr ⟨eq_zero_of_not_pos hp, rfl⟩, StackStep.refl _ _⟩

theorem tail_split (qf : QuadFrame d m pB pS) (a : At s sub key px fc cur n) (hn : 2128 ≤ n)
    (h : nettedTail d m pB pS sub mid rem1 s = .ok () t) :
    ∃ cHo s2, HoStage (CallC d m key px fc cur sub) m pB pS mid rem1 cHo s s2 ∧
      OpenStage (CallC d m key px fc cur sub) pB pS (rem1 - cHo) s2 t ∧ cHo.toNat ≤ rem1.toNat ∧
      StackStep s t 2128 := by
  unfold nettedTail at h
  split at h
  next hp =>
    obtain ⟨remS, sc, capS, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨remB, sd, capB, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨a1, k1, r1⟩ := At.cap qf a (by omega) capS
    obtain ⟨a2, k2, r2⟩ := At.cap qf a1 (by omega) capB
    have k := k1.trans k2
    split at h
    next hS =>
      obtain ⟨u, s2, c, h⟩ := sub_call a2 (by omega) h
      obtain ⟨a3, st3⟩ := a2.after qf.swap c (Or.inr (Or.inl rfl))
      obtain ⟨o, st4⟩ := jp_split qf a3 (by omega) h
      exact ⟨minW rem1 remS, s2, Or.inr ⟨hp, remS, remB, sc, sd, r1, r2, k, Or.inl ⟨hS, rfl, u, c⟩⟩, o,
        minW_le_left _ _, ((k.2.trans st3).trans st4).mono (by omega)⟩
    next hS =>
      split at h
      next hB =>
        obtain ⟨u, s2, c, h⟩ := sub_call a2 (by omega) h
        obtain ⟨a3, st3⟩ := a2.after qf c (Or.inr (Or.inr rfl))
        obtain ⟨o, st4⟩ := jp_split qf a3 (by omega) h
        exact ⟨minW rem1 remB, s2, Or.inr ⟨hp, remS, remB, sc, sd, r1, r2, k,
          Or.inr (Or.inl ⟨eq_zero_of_not_pos hS, hB, rfl, u, c⟩)⟩, o, minW_le_left _ _,
          ((k.2.trans st3).trans st4).mono (by omega)⟩
      next hB =>
        obtain ⟨o, st4⟩ := jp_split qf a2 (by omega) h
        exact ⟨0, sd, Or.inr ⟨hp, remS, remB, sc, sd, r1, r2, k,
          Or.inr (Or.inr ⟨eq_zero_of_not_pos hS, eq_zero_of_not_pos hB, rfl, rfl⟩)⟩,
          by simpa only [UInt64.sub_zero] using o, Nat.zero_le _, (k.2.trans st4).mono (by omega)⟩
  next hp =>
    obtain ⟨o, st⟩ := jp_split qf a (by omega) h
    exact ⟨0, s, Or.inl ⟨eq_zero_of_not_pos hp, rfl, rfl⟩, by simpa only [UInt64.sub_zero] using o,
      Nat.zero_le _, st.mono (by omega)⟩

/-- The quantity closed bilaterally: `min qty (min closeB closeS)`, in the compiled form. -/
def netBoth (qty closeB closeS : UInt64) : UInt64 := minW qty (minW closeB closeS)

/-- The netting decision of `tradeNettedCore` from `s` to `s'` on market id `mid` and quantity `qty`,
    generic in the per-call relation `C sub pL pS mode q`: both close caps are read (`CapRun` pins their
    exact values), the sub-args block `sub` is allocated at the stack pointer of `s0` (stack-only up to
    `s0`), then the close, hand-off and open stages run in order on `cBoth`, `cHo` and
    `qty - cBoth - cHo`, which add up to `qty` without wrapping. -/
def Netted (C : Ptr → Ptr → Ptr → UInt8 → UInt64 → SvmState → SvmState → Prop) (m pB pS : Ptr)
    (mid qty : UInt64) (s s' : SvmState) : Prop :=
  ∃ closeB closeS sa sb sub s0 s1 s2 cHo,
    CapRun m pB mid SIDE_SHORT s closeB sa ∧ CapRun m pS mid SIDE_LONG sa closeS sb ∧ Stk s s0 56 ∧ sub = s0.stackSp ∧
    CloseStage (C sub) pB pS (netBoth qty closeB closeS) s0 s1 ∧
    HoStage (C sub) m pB pS mid (qty - netBoth qty closeB closeS) cHo s1 s2 ∧
    OpenStage (C sub) pB pS (qty - netBoth qty closeB closeS - cHo) s2 s' ∧
    (netBoth qty closeB closeS).toNat + cHo.toNat + (qty - netBoth qty closeB closeS - cHo).toNat =
      qty.toNat

/-- Map the per-call relation of a `Netted` chain (each stage supplies its orientation and mode). -/
theorem Netted.imp {C C' : Ptr → Ptr → Ptr → UInt8 → UInt64 → SvmState → SvmState → Prop} {qty : UInt64}
    (fwd : ∀ sub md q u t, md = 0 ∨ md = 3 → C sub pB pS md q u t → C' sub pB pS md q u t)
    (swp : ∀ sub md q u t, md = 1 ∨ md = 2 → C sub pS pB md q u t → C' sub pS pB md q u t)
    (h : Netted C m pB pS mid qty s s') : Netted C' m pB pS mid qty s s' := by
  obtain ⟨closeB, closeS, sa, sb, sub, s0, s1, s2, cHo, capB, capS, k0, es, cl, ho, op, sum⟩ := h
  refine ⟨closeB, closeS, sa, sb, sub, s0, s1, s2, cHo, capB, capS, k0, es, ?_, ?_, ?_, sum⟩
  · exact cl.imp (fun x => ⟨x.1, swp _ _ _ _ _ (Or.inl rfl) x.2⟩) id
  · refine ho.imp id fun ⟨hp, remS, remB, sc, sd, cS, cB, k, x⟩ => ⟨hp, remS, remB, sc, sd, cS, cB, k, ?_⟩
    exact x.imp (fun y => ⟨y.1, y.2.1, swp _ _ _ _ _ (Or.inr rfl) y.2.2⟩)
      (Or.imp (fun y => ⟨y.1, y.2.1, y.2.2.1, fwd _ _ _ _ _ (Or.inr rfl) y.2.2.2⟩) id)
  · exact op.imp (fun x => ⟨x.1, fwd _ _ _ _ _ (Or.inl rfl) x.2⟩) id

/-- Factoring of compiled `tradeNettedCore`: a successful run is a `Netted` chain of `tradeCore` calls
    on the sub-args block, every call entered with the caller's market key, exec price, fresh context and
    slot, and the whole run spends at most 3368 bytes of stack. -/
theorem tradeNettedCore_split (qf : QuadFrame d m pB pS) (room : StackRoom s 3368)
    (h : tradeNettedCore d m pB pS args s = .ok () s') :
    0 < s.readU64 (args + TradeArgs.qtyOff) ∧
    Netted (CallC d m (s.readU64 (args + TradeArgs.mktKeyOff)) (s.readU64 (args + TradeArgs.execPriceOff))
      (s.readU64 (args + TradeArgs.freshCtxOff)) s.slot) m pB pS (s.readU64 (m + Market.marketIdOff))
      (s.readU64 (args + TradeArgs.qtyOff)) s s' ∧ StackStep s s' 3368 := by
  have hLo := room.1
  have hHi := room.2
  unfold tradeNettedCore at h
  svm_symexec h 7
  obtain ⟨closeB, sa, capB, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨closeS, sb, capS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨fa, sta⟩ := AbstractOpenStepNet.legCloseCapU64_frame (by omega) hHi capB
  have sta' := sta
  unfold StackStep at sta'
  obtain ⟨fb, stb⟩ := AbstractOpenStepNet.legCloseCapU64_frame (by omega) (by omega) capS
  have stb' := stb
  unfold StackStep at stb'
  svm_symexec h 4
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have st0 := hstack
  unfold StackStep at st0
  have esp : sb₄.stackSp.toNat = subArgs.toNat := by
    rw [hsb₄, hsb₃, hsb₂, hsb₁]
    rfl
  have hSubHi : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat := by omega
  have mem0 : MemStackOr sb sb₄ (fun _ => False) :=
    (show SymExec.MemBelowBoundOr STACK_MEM_HI.toNat sb sb₄ (fun _ => False) by
      svm_frame_close).to_memStackOr (Nat.le_refl _)
  have a0 : At sb₄ subArgs (s.readU64 (args + TradeArgs.mktKeyOff)) (s.readU64 (args + TradeArgs.execPriceOff))
      (s.readU64 (args + TradeArgs.freshCtxOff)) s.slot 3312 :=
    ⟨by omega, hSubHi, by omega, hframe.slotEq.trans (fb.slotEq.trans fa.slotEq),
      ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close⟩⟩
  have k0 : Stk s sb₄ 56 := ⟨(fa.mem.to_memStackOr hHi).trans_same ((fb.mem.to_memStackOr (by omega)).trans_same
    mem0), ((sta.trans stb).trans hstack).mono (by omega)⟩
  rcases ite_run h with ⟨hpos, h⟩ | ⟨hpos, h⟩
  · obtain ⟨u, s1, c, h⟩ := sub_call1 a0 (by omega) h
    obtain ⟨a1, st1⟩ := a0.after qf.swap c (Or.inl rfl)
    obtain ⟨cHo, s2, ho, op, le, st2⟩ := tail_split (mid := s.readU64 (m + Market.marketIdOff))
      (rem1 := s.readU64 (args + TradeArgs.qtyOff) - netBoth (s.readU64 (args + TradeArgs.qtyOff)) closeB closeS)
      qf a1 (by omega) h
    exact ⟨hreq, ⟨closeB, closeS, sa, sb, subArgs, sb₄, s1, s2, cHo, legCloseCapU64_exact ⟨by omega, hHi⟩ capB,
      legCloseCapU64_exact ⟨by omega, by omega⟩ capS, k0, (UInt64.toNat_inj.mp esp).symm,
      Or.inl ⟨hpos, u, c⟩, ho, op,
      split_nat (minW_le_left _ _) le⟩, ((k0.2.trans st1).trans st2).mono (by omega)⟩
  · obtain ⟨cHo, s2, ho, op, le, st2⟩ := tail_split (mid := s.readU64 (m + Market.marketIdOff))
      (rem1 := s.readU64 (args + TradeArgs.qtyOff) - netBoth (s.readU64 (args + TradeArgs.qtyOff)) closeB closeS)
      qf a0 (by omega) h
    exact ⟨hreq, ⟨closeB, closeS, sa, sb, subArgs, sb₄, sb₄, s2, cHo, legCloseCapU64_exact ⟨by omega, hHi⟩ capB,
      legCloseCapU64_exact ⟨by omega, by omega⟩ capS, k0,
      (UInt64.toNat_inj.mp esp).symm, Or.inr ⟨eq_zero_of_not_pos hpos, rfl⟩, ho, op, split_nat (minW_le_left _ _) le⟩,
      (k0.2.trans st2).mono (by omega)⟩

end Percolator.Verify.AbstractExactCoreSpecNettedSplit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecNettedSplit."
