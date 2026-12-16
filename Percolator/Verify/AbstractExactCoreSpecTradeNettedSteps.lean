import Percolator.Verify.AbstractExactCoreSpecTradeHandoffStep
import Percolator.Verify.AbstractOpenOwnerTradeCore
import LeanSVM.Verify.Hygiene
/-!
# Exact steps of `tradeNettedCore` (Issue #171, keystone)

`legCloseCapU64_exact` pins the result of `legCloseCapU64` as a pure function of the typed market
and the found leg. `sub_run` / `sub_run1` step one `tradeCore` sub-call of `tradeNettedCore` once:
the exact contents of the stack-resident sub-args struct at call time, the fact that the
`TradeArgs.set_*` writes touch the stack only, the stack room of the call, and the preservation of
the once-written fields (`mktKey`, `execPrice`, `freshCtx`) across the call.
-/
namespace Percolator.Verify.AbstractExactCoreSpecTradeNettedSteps
open LeanSVM LeanSVM.Verify Percolator LeanSVM.Verify.MathSpecs AbstractTradeWire3 AbstractPoolBucketTradeRules
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs AbstractExactCoreSpecSpread AbstractExactCoreSpecTradeHandoffSteps

/-- Effective close-out quantity of a leg record `L` on side `side` against market `M`: the value
    `legCloseCapU64` computes once the leg slot is found. -/
def legCapNat (M : Market) (L : Leg) (side : UInt8) : Nat :=
  if L.side ≠ side then 0 else if L.rawBasis = 0 then 0
  else if (if side = SIDE_LONG then M.oiLong else M.oiShort) = 0 ∨
      (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) = 0 then 0
  else sideCapNat (if side = SIDE_LONG then M.oiLong else M.oiShort)
    (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) L.rawBasis

/-- The side-indexed raw loads of `legCloseCapU64` are the typed market fields. -/
theorem cap_reads (s : SvmState) (m : Ptr) (side : UInt8) :
    s.readU64 (m + if (side == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) =
      (if side = SIDE_LONG then (Market.read s m).oiLong else (Market.read s m).oiShort) ∧
    s.readU64 (m + if (side == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) =
      (if side = SIDE_LONG then (Market.read s m).rawBasisLong else (Market.read s m).rawBasisShort) := by
  constructor
  · by_cases h : side = SIDE_LONG
    · subst h
      simp [Market.read]
    · simp [Market.read, h]
  · by_cases h : side = SIDE_LONG
    · subst h
      simp [Market.read]
    · simp [Market.read, h]

/-- `legCloseCapU64` is stack-only below the stack pointer. -/
theorem legCap_frame {m p mid : Ptr} {side : UInt8} {r : UInt64} {s t : SvmState}
    (hSp : StackRoom s 8) (h : legCloseCapU64 m p mid side s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  svm_symexec +split h using [legCloseCapU64, findLeg_rule]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

/-- Exact result of `legCloseCapU64`: zero when no leg of the market is found, else `legCapNat` of
    the typed market and the found leg. The slot stays existential, pinned by its lookup. -/
theorem legCloseCapU64_exact {m p mid : Ptr} {side : UInt8} {r : UInt64} {s t : SvmState}
    (room : StackRoom s 8) (h : legCloseCapU64 m p mid side s = .ok r t) :
    ∃ slot, findLegLoop p mid 0 s = .ok slot s ∧ StepOK s t 8 ∧
      r.toNat = if slot ≥ MAX_LEGS then 0 else legCapNat (Market.read s m) (Leg.read s (legPtrAt p slot)) side := by
  unfold legCloseCapU64 at h
  obtain ⟨slot, hFind, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨AbstractLiqMode1Base.findLegLoop_pureM _ _ _⟩) h
  refine ⟨slot, hFind, ?_⟩
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨c1, h⟩ | ⟨c1, h⟩
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨StepOK.refl _ _, (ite_eq_left c1).symm⟩
  rw [ite_eq_right c1]
  unfold legCapNat
  obtain ⟨sd, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl : sd = (Leg.read s (legPtrAt p slot)).side := ((loadU8_ok_iff ..).mp e).1
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨c2, h⟩ | ⟨c2, h⟩
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨StepOK.refl _ _, (ite_eq_left (bne_iff_ne.mp c2)).symm⟩
  rw [ite_eq_right (fun e => c2 (bne_iff_ne.mpr e))]
  obtain ⟨rl, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl : rl = (Leg.read s (legPtrAt p slot)).rawBasis := ((loadU64_ok_iff ..).mp e).1
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨c3, h⟩ | ⟨c3, h⟩
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨StepOK.refl _ _, (ite_eq_left (beq_iff_eq.mp c3)).symm⟩
  rw [ite_eq_right (fun e => c3 (beq_iff_eq.mpr e))]
  obtain ⟨oi, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl := ((loadU64_ok_iff ..).mp e).1
  obtain ⟨rw, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl := ((loadU64_ok_iff ..).mp e).1
  rw [(cap_reads s m side).1, (cap_reads s m side).2] at h
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨c4, h⟩ | ⟨c4, h⟩
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨StepOK.refl _ _,
      (ite_eq_left ((Bool.or_eq_true_iff.mp c4).imp beq_iff_eq.mp beq_iff_eq.mp)).symm⟩
  rw [ite_eq_right (fun e => c4 (Bool.or_eq_true_iff.mpr (e.imp beq_iff_eq.mpr beq_iff_eq.mpr)))]
  unfold sideCapNat
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨c5, h⟩ | ⟨c5, h⟩
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    rw [ite_eq_left (beq_iff_eq.mp c5)]
    exact ⟨StepOK.refl _ _, minU_toNat _ _⟩
  · obtain ⟨q, s0, hq, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, hqv, st⟩ := mulDiv64_step room hq
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    rw [ite_eq_right (fun e' => c5 (beq_iff_eq.mpr e')), ← hqv]
    exact ⟨st, minU_toNat _ _⟩

/-- Address of a `TradeArgs` field of a stack-resident struct. -/
theorem off_toNat {sub off : Ptr} (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat) (ho : off.toNat ≤ 40) :
    (sub + off).toNat = sub.toNat + off.toNat := by
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]

/-- A step that keeps the 40 bytes of a stack-resident `TradeArgs` keeps its typed read. -/
theorem args_read_eq {sub : Ptr} {s t : SvmState} (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (h : ∀ x : UInt64, sub.toNat ≤ x.toNat → x.toNat < sub.toNat + 40 → t.mem x = s.mem x) :
    TradeArgs.read t sub = TradeArgs.read s sub := by
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have e0 := off_toNat (off := TradeArgs.mktKeyOff) hSubHi (by decide)
  have e1 := off_toNat (off := TradeArgs.modeOff) hSubHi (by decide)
  have e2 := off_toNat (off := TradeArgs.allowWideCloseOff) hSubHi (by decide)
  have e3 := off_toNat (off := TradeArgs.qtyOff) hSubHi (by decide)
  have e4 := off_toNat (off := TradeArgs.execPriceOff) hSubHi (by decide)
  have e5 := off_toNat (off := TradeArgs.freshCtxOff) hSubHi (by decide)
  have o0 : TradeArgs.mktKeyOff.toNat = 0 := rfl
  have o1 : TradeArgs.modeOff.toNat = 8 := rfl
  have o2 : TradeArgs.allowWideCloseOff.toNat = 9 := rfl
  have o3 : TradeArgs.qtyOff.toNat = 16 := rfl
  have o4 : TradeArgs.execPriceOff.toNat = 24 := rfl
  have o5 : TradeArgs.freshCtxOff.toNat = 32 := rfl
  have key : ∀ (p : Ptr) (w : Nat), sub.toNat ≤ p.toNat → p.toNat + w ≤ sub.toNat + 40 →
      ∀ x, inSpanNat p w x → t.mem x = s.mem x := fun p w h1 h2 x hx => by
    unfold inSpanNat at hx
    exact h x (by omega) (by omega)
  unfold TradeArgs.read
  congr 1
  · exact readU64_eq_of_mem_agree (by omega) (key _ 8 (by omega) (by omega))
  · exact readU8_eq_of_mem_agree (key _ 1 (by omega) (by omega))
  · exact readU8_eq_of_mem_agree (key _ 1 (by omega) (by omega))
  · exact readU64_eq_of_mem_agree (by omega) (key _ 8 (by omega) (by omega))
  · exact readU64_eq_of_mem_agree (by omega) (key _ 8 (by omega) (by omega))
  · exact readU64_eq_of_mem_agree (by omega) (key _ 8 (by omega) (by omega))

/-- A step below the stack pointer that otherwise only writes the four accounts keeps a
    `TradeArgs` struct living above the stack pointer. -/
theorem args_kept {d m pA pB sub : Ptr} (qf : QuadFrame d m pA pB) {s t : SvmState}
    (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hMem : SymExec.MemBelowSpOr s t (QuadWall d m pA pB)) : TradeArgs.read t sub = TradeArgs.read s sub := by
  refine args_read_eq hSubHi fun x h1 h2 => hMem x ?_
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHd := qf.pfL.vd.1
  have hHm := qf.pfL.vm.1
  have hHl := qf.pfL.vp.1
  have hHs := qf.pfS.vp.1
  rintro (hlt | hd | hm | hl | hs)
  · omega
  · exact absurd hd.1 (by omega)
  · exact absurd hm.1 (by omega)
  · exact absurd hl.1 (by omega)
  · exact absurd hs.1 (by omega)

/-- Public frame of `tradeCore` in every mode: writes below the stack pointer and inside the four
    accounts only, using at most 1056 bytes of stack. -/
theorem core_frame {d m pA pB args : Ptr} (qf : QuadFrame d m pA pB) {s t : SvmState} (room : StackRoom s 1056)
    (h : tradeCore d m pA pB args s = .ok () t) :
    SymExec.SymFrame (QuadWall d m pA pB) s t ∧ StackStep s t 1056 :=
  have r := AbstractOpenOwnerTradeCore.tradeCore_ownersKept (Q := ⟨d, m, fun b => cond b pA pB⟩) qf room h
  ⟨r.1, r.2.1⟩

/-- The fields of the sub-args struct that a mode / quantity rewrite leaves alone: the three
    `tradeNettedCore` writes once, and the current wide-close flag `aw`. -/
def ArgsKept (sub : Ptr) (key : UInt64) (aw : UInt8) (px fc : UInt64) (s : SvmState) : Prop :=
  (TradeArgs.read s sub).mktKey = key ∧ (TradeArgs.read s sub).allowWideClose = aw ∧
  (TradeArgs.read s sub).execPrice = px ∧ (TradeArgs.read s sub).freshCtx = fc

/-- One `tradeCore` sub-call of `tradeNettedCore` from `s` to `u`: the `TradeArgs.set_*` stack writes
    lead to the call state `c` (same stack pointer and slot, memory changed on the stack only, so all
    four account regions are untouched), where the sub-args struct reads exactly `A`. -/
def SubRun (d m pA pB sub : Ptr) (A : TradeArgs) (s u : SvmState) : Prop :=
  ∃ c, TradeArgs.read c sub = A ∧ MemStackOr s c (fun _ => False) ∧ c.stackSp = s.stackSp ∧ c.slot = s.slot ∧
    StackRoom c 1056 ∧ tradeCore d m pA pB sub c = .ok () u

/-- A mode / quantity rewrite of the sub-args followed by `tradeCore`, stepped once. -/
theorem sub_run {d m pA pB sub : Ptr} (qf : QuadFrame d m pA pB) {md aw : UInt8} {key q px fc : UInt64}
    {k : Unit → SolanaM Unit} {s t : SvmState} (room : StackRoom s 1056)
    (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (inv : ArgsKept sub key aw px fc s)
    (run : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore d m pA pB sub >>= k) s = .ok () t) :
    ∃ u, SubRun d m pA pB sub ⟨key, md, aw, q, px, fc⟩ s u ∧
      StackStep s u 1056 ∧ ArgsKept sub key aw px fc u ∧ k () u = .ok () t := by
  have hHi := room.2
  have hLo := room.1
  svm_symexec run 2
  obtain ⟨_, u, hc, run⟩ := (bind_ok_iff ..).mp run
  have e1 : s₂.readU8 (sub + TradeArgs.modeOff) = md := by svm_frame_close
  have e2 : s₂.readU64 (sub + TradeArgs.qtyOff) = q := by svm_frame_close
  have e3 : s₂.readU64 (sub + TradeArgs.mktKeyOff) = s.readU64 (sub + TradeArgs.mktKeyOff) := by svm_frame_close
  have e4 : s₂.readU8 (sub + TradeArgs.allowWideCloseOff) = s.readU8 (sub + TradeArgs.allowWideCloseOff) := by
    svm_frame_close
  have e5 : s₂.readU64 (sub + TradeArgs.execPriceOff) = s.readU64 (sub + TradeArgs.execPriceOff) := by
    svm_frame_close
  have e6 : s₂.readU64 (sub + TradeArgs.freshCtxOff) = s.readU64 (sub + TradeArgs.freshCtxOff) := by
    svm_frame_close
  have hF : SymExec.MemBelowBoundOr STACK_MEM_HI.toNat s s₂ (fun _ => False) := by svm_frame_close
  have hSp : s₂.stackSp = s.stackSp := UInt64.toNat_inj.mp (Nat.le_antisymm hstack.2 hstack.1)
  have rc : StackRoom s₂ 1056 := ⟨hSp ▸ hLo, hSp ▸ hHi⟩
  obtain ⟨fr, st⟩ := core_frame qf rc hc
  have rd : TradeArgs.read s₂ sub = ⟨key, md, aw, q, px, fc⟩ := by
    unfold TradeArgs.read
    rw [e1, e2, e3, e4, e5, e6, show s.readU64 (sub + TradeArgs.mktKeyOff) = key from inv.1,
      show s.readU8 (sub + TradeArgs.allowWideCloseOff) = aw from inv.2.1,
      show s.readU64 (sub + TradeArgs.execPriceOff) = px from inv.2.2.1,
      show s.readU64 (sub + TradeArgs.freshCtxOff) = fc from inv.2.2.2]
  have kept := args_kept qf (hSp ▸ hSubLo) hSubHi fr.mem
  refine ⟨u, ⟨s₂, rd, hF.to_memStackOr (Nat.le_refl _), hSp, hframe.slotEq, rc, hc⟩,
    KernelSpecs.stackStep_mono (hstack.trans st) (by decide), ?_, run⟩
  unfold ArgsKept
  rw [kept, rd]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The mode-1 rewrite of the sub-args (mode, wide-close flag, quantity) followed by `tradeCore`. -/
theorem sub_run1 {d m pA pB sub : Ptr} (qf : QuadFrame d m pA pB) {aw : UInt8} {key q px fc : UInt64}
    {k : Unit → SolanaM Unit} {s t : SvmState} (room : StackRoom s 1056)
    (hSubLo : s.stackSp.toNat ≤ sub.toNat) (hSubHi : sub.toNat + 40 ≤ STACK_MEM_HI.toNat)
    {aw0 : UInt8} (inv : ArgsKept sub key aw0 px fc s)
    (run : (TradeArgs.set_mode sub 1 >>= fun _ => TradeArgs.set_allowWideClose sub aw >>= fun _ =>
      TradeArgs.set_qty sub q >>= fun _ => tradeCore d m pA pB sub >>= k) s = .ok () t) :
    ∃ u, SubRun d m pA pB sub ⟨key, 1, aw, q, px, fc⟩ s u ∧
      StackStep s u 1056 ∧ ArgsKept sub key aw px fc u ∧ k () u = .ok () t := by
  have hHi := room.2
  have hLo := room.1
  svm_symexec run 3
  obtain ⟨_, u, hc, run⟩ := (bind_ok_iff ..).mp run
  have e1 : s₃.readU8 (sub + TradeArgs.modeOff) = 1 := by svm_frame_close
  have e2 : s₃.readU64 (sub + TradeArgs.qtyOff) = q := by svm_frame_close
  have e3 : s₃.readU64 (sub + TradeArgs.mktKeyOff) = s.readU64 (sub + TradeArgs.mktKeyOff) := by svm_frame_close
  have e4 : s₃.readU8 (sub + TradeArgs.allowWideCloseOff) = aw := by svm_frame_close
  have e5 : s₃.readU64 (sub + TradeArgs.execPriceOff) = s.readU64 (sub + TradeArgs.execPriceOff) := by
    svm_frame_close
  have e6 : s₃.readU64 (sub + TradeArgs.freshCtxOff) = s.readU64 (sub + TradeArgs.freshCtxOff) := by
    svm_frame_close
  have hF : SymExec.MemBelowBoundOr STACK_MEM_HI.toNat s s₃ (fun _ => False) := by svm_frame_close
  have hSp : s₃.stackSp = s.stackSp := UInt64.toNat_inj.mp (Nat.le_antisymm hstack.2 hstack.1)
  have rc : StackRoom s₃ 1056 := ⟨hSp ▸ hLo, hSp ▸ hHi⟩
  obtain ⟨fr, st⟩ := core_frame qf rc hc
  have rd : TradeArgs.read s₃ sub = ⟨key, 1, aw, q, px, fc⟩ := by
    unfold TradeArgs.read
    rw [e1, e2, e3, e4, e5, e6]
    exact congr (congr (congrArg (TradeArgs.mk · 1 aw q) inv.1) inv.2.2.1) inv.2.2.2
  have kept := args_kept qf (hSp ▸ hSubLo) hSubHi fr.mem
  refine ⟨u, ⟨s₃, rd, hF.to_memStackOr (Nat.le_refl _), hSp, hframe.slotEq, rc, hc⟩,
    KernelSpecs.stackStep_mono (hstack.trans st) (by decide), ?_, run⟩
  unfold ArgsKept
  rw [kept, rd]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A successful `tradeCore` was called with a mode in `0 .. 3`. -/
theorem tradeCore_mode {d m pL pS args : Ptr} {s t : SvmState} (h : tradeCore d m pL pS args s = .ok () t) :
    s.readU8 (args + TradeArgs.modeOff) = 0 ∨ s.readU8 (args + TradeArgs.modeOff) = 1 ∨
    s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3 := by
  by_cases h0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · exact Or.inl h0
  by_cases h1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · exact Or.inr (Or.inl h1)
  by_cases h2 : s.readU8 (args + TradeArgs.modeOff) = 2
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : s.readU8 (args + TradeArgs.modeOff) = 3
  · exact Or.inr (Or.inr (Or.inr h3))
  obtain ⟨_, -, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, e, h⟩ := SvmPeel.bind_pureM_ok h
  obtain rfl := ((loadU8_ok_iff ..).mp e).1
  obtain ⟨_, -, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, -, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, -, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, -, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨_, -, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, s1, -, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, -, h⟩ := SvmPeel.bind_pureM_ok h
  rw [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3] at h
  cases h

end Percolator.Verify.AbstractExactCoreSpecTradeNettedSteps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeNettedSteps."
