import Percolator.Verify.AbstractWindDownLosingComplete
import Percolator.Verify.AbstractTradeWire3
import LeanSVM.Verify.Hygiene

/-!
# Core spec definitions below the universal towers

Low-level leaf holding the few definitions and frame lemmas that the exact `Core` specs share with the
market-sum, pool-bucket, `oi <= rawBasis` and debt towers: `OiLeRawMkt` with its `ROiRaw`/`QOiRaw` frame on
`[m + 208, m + 240)`, `LegWellFormed`, the `getClockSlot` step rule and the stack-only
`settleAndRefreshLeg` step. It imports none of those towers, so the exact specs can sit below them.
The original modules re-export every name declared here.
-/

namespace Percolator.Verify.AbstractCoreSpecDefs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs TypedChainComposition
open AbstractTradeWire1 AbstractTradeWire3 AbstractWindDownLosingComplete
open AgaveAuto TxCommitFrame FrameAuto SymExec SvmPeel Classical

/-- Per-market invariant: open interest never exceeds raw basis on either side. -/
def OiLeRawMkt (m : Market) : Prop :=
  m.oiLong.toNat ≤ m.rawBasisLong.toNat ∧ m.oiShort.toNat ≤ m.rawBasisShort.toNat

/-- `OiLeRawMkt` implies `RawOi` (zero raw basis forces zero open interest on both sides). -/
theorem OiLeRawMkt.toRawOi {m : Market} (h : OiLeRawMkt m) : RawOi m := by
  refine ⟨fun hl => ?_, fun hs => ?_⟩
  · have h1 := h.1
    rw [hl, UInt64.toNat_zero] at h1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_zero]
    omega
  · have h2 := h.2
    rw [hs, UInt64.toNat_zero] at h2
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_zero]
    omega
/-- Equality of the four OI / rawBasis fields between two markets. -/
def OiRawEq (M1 M2 : Market) : Prop :=
  M2.oiLong = M1.oiLong ∧ M2.oiShort = M1.oiShort ∧
  M2.rawBasisLong = M1.rawBasisLong ∧ M2.rawBasisShort = M1.rawBasisShort

theorem OiRawEq.toOiLeRaw {M1 M2 : Market} (eq : OiRawEq M1 M2) (h : OiLeRawMkt M1) :
    OiLeRawMkt M2 := by
  unfold OiLeRawMkt at *
  rw [eq.1, eq.2.1, eq.2.2.1, eq.2.2.2]
  exact h

/-- The four OI / rawBasis fields occupy the contiguous 32-byte span `[m + 208, m + 240)`. -/
def ROiRaw (m x : Ptr) : Prop :=
  inSpan (m + 208) 32 x

/-- Memory agreement on the 32-byte OI / rawBasis span. -/
def QOiRaw (m : Ptr) (s t : SvmState) : Prop :=
  ∀ x, ROiRaw m x → t.mem x = s.mem x

theorem QOiRaw.toEq {m : Ptr} (vm : SpanValid m Market.size) {s t : SvmState} (q : QOiRaw m s t) :
    OiRawEq (Market.read s m) (Market.read t m) := by
  have rd : ∀ (o : UInt64) (hfit : o.toNat + 8 ≤ Market.size.toNat),
      208 ≤ o.toNat → o.toNat + 8 ≤ 240 →
      t.readU64 (m + o) = s.readU64 (m + o) := by
    intro o hfit hlo hhi
    have nw208 := (vm.field_noWrap (off := 208) (w := 32) (by decide)).1
    have nw := vm.field_noWrap hfit
    have c208 : (208 : UInt64).toNat = 208 := rfl
    have c32 : (32 : UInt64).toNat = 32 := rfl
    exact readU64_eq_of_mem_agree nw.2.1 fun x hx => by
      apply q x
      unfold inSpanNat at hx
      unfold ROiRaw inSpan
      omega
  refine ⟨rd Market.oiLongOff (by decide) (by decide) (by decide),
    rd Market.oiShortOff (by decide) (by decide) (by decide),
    rd Market.rawBasisLongOff (by decide) (by decide) (by decide),
    rd Market.rawBasisShortOff (by decide) (by decide) (by decide)⟩

theorem clOiRaw {m : Ptr} (vm : SpanValid m Market.size) : Cl (ROiRaw m) (QOiRaw m) where
  ofMem h := h
  trans h1 h2 := fun x hx => (h2 x hx).trans (h1 x hx)
  nstack x hx := by
    have nw208 := (vm.field_noWrap (off := 208) (w := 32) (by decide)).1
    have hlo := vm.1
    unfold ROiRaw inSpan at hx
    omega

def NonOiRawOff (o w : UInt64) : Prop :=
  o.toNat + w.toNat ≤ Market.size.toNat ∧ (o.toNat + w.toNat ≤ 208 ∨ 240 ≤ o.toNat)

theorem safe_mkt_nonOiRaw {m o w : UInt64} (vm : SpanValid m Market.size) (h : NonOiRawOff o w) :
    (m + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (m + o) w x → ¬ ROiRaw m x := by
  have nw := vm.field_noWrap h.1
  have nw208 := (vm.field_noWrap (off := 208) (w := 32) (by decide)).1
  have c208 : (208 : UInt64).toNat = 208 := rfl
  have c32 : (32 : UInt64).toNat = 32 := rfl
  have h1 := h.2
  refine ⟨nw.2.1, fun x hx hr => ?_⟩
  unfold inSpan at hx
  unfold ROiRaw inSpan at hr
  omega

theorem safe_other_span_oiRaw {m b sz o w : UInt64} (vm : SpanValid m Market.size)
    (vb : SpanValid b sz) (hdisj : spansDisjoint b sz m Market.size)
    (hfit : o.toNat + w.toNat ≤ sz.toNat) :
    (b + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ ROiRaw m x := by
  have nw := vb.field_noWrap hfit
  refine ⟨nw.2.1, fun x hx hr => ?_⟩
  have hxb : inSpan b sz x := vb.inSpan_sub hfit hx
  have hxm : inSpan m Market.size x := vm.inSpan_sub (off := 208) (w := 32) (by decide) hr
  exact not_inSpan_of_spansDisjoint hdisj hxm hxb

theorem QOiRaw.of_memStackOr {m : Ptr} (vm : SpanValid m Market.size) {W : Ptr → Prop}
    {s t : SvmState} (f : MemStackOr s t W) (avoid : ∀ x, ROiRaw m x → ¬ W x) : QOiRaw m s t := by
  intro x hx
  have hlo := (clOiRaw vm).nstack x hx
  exact f x (not_or.mpr ⟨by omega, avoid x hx⟩)

theorem QOiRaw.of_stackOnly {m : Ptr} (vm : SpanValid m Market.size) {s t : SvmState}
    (f : MemStackOr s t (fun _ => False)) : QOiRaw m s t :=
  QOiRaw.of_memStackOr vm f fun _ _ h => h

theorem QOiRaw.of_disj_span {m b sz : Ptr} (vm : SpanValid m Market.size)
    (hdisj : spansDisjoint m Market.size b sz) {s t : SvmState}
    (f : MemStackOr s t (inSpan b sz)) : QOiRaw m s t :=
  QOiRaw.of_memStackOr vm f fun x hx hxb =>
    not_inSpan_of_spansDisjoint hdisj.symm (vm.inSpan_sub (off := 208) (w := 32) (by decide) hx) hxb

/-- Per-leg structural well-formedness on chain `c`. -/
def LegWellFormed (pid : Pubkey) (c : AccountDb) (l : Leg) : Prop :=
  (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
  (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
  (l.active ≠ 0 → ∃ m, c.accts l.market = some m ∧ (IsMktAcct pid m ∨ IsRetiredAcct pid m))

/-- `getClockSlot` step rule: a stack-only frame of depth 40 that hands the slot to the continuation. -/
theorem step_clock {s s' : SvmState} {α : Type} {k : UInt64 → SolanaM α} {r : α}
    (room : StackRoom s 41) (h : (Percolator.Core.Kernels.getClockSlot >>= k) s = .ok r s') :
    ∃ mid, mid.cpiHandler = s.cpiHandler ∧ mid.callerProgramId = s.callerProgramId ∧
      SymExec.SymFrame (fun _ => False) s mid ∧ StackStep s mid 40 ∧ k s.slot mid = .ok r s' := by
  obtain ⟨slot, mid, clock, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, stack, mem, slotEq⟩ := getClockSlot_stepB room clock
  have run := (kernelClock_iff ..).mp clock
  exact ⟨mid, SvmMetaPres.getClockSlot.cpiHandler run, SvmMetaPres.getClockSlot.callerProgramId run,
    ⟨mem, stack.2, slotEq⟩, stack, rest⟩

/-- Stack-only step of `settleAndRefreshLeg`: at most 56 bytes of stack, pointer restored. -/
theorem settle_step {d m p : Ptr} {s s' : SvmState} {i cur rr : UInt64} (pf : PFrame d m p)
    (hi : i.toNat < 8) (lo : 56 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : settleAndRefreshLeg d m p i cur false s = .ok rr s') : StackStep s s' 56 :=
  (settleAndRefreshLeg_frame pf hi ⟨lo, hHi⟩ h).stack

end Percolator.Verify.AbstractCoreSpecDefs

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreSpecDefs."
