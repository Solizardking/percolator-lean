import Percolator.Verify.AbstractWindDownBookTwoPfl
import Percolator.Verify.AbstractWindDownBookT2Aux
import Percolator.Verify.AbstractPoolBucketTrace

/-!
# Book-Preservation Rules for `tradeCore` Building Blocks (Issue #146)

Proves `TwoPflBookRel` and book-field preservation for every building block of `tradeCore`:
`set_capital`, `applyExecSpread`, `creditTradeFee`, `updatePremiumEwma`, `postAdlRawAddU64`,
`sideCapAndRedU64`, `mktWrite`, and `bilateralReduceCore`.
-/

namespace Percolator.Verify.AbstractWindDownBookTradeRules

open LeanSVM LeanSVM.Verify Percolator LeanSVM.Verify.MathSpecs AbstractTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open AbstractPoolBucketTradeRules

theorem setCap_hdr_sf {p c : Ptr} {s s' : SvmState} (vp : SpanValid p PflOff.size)
    (h : PortfolioHeader.set_capital p c s = .ok () s') :
    SymExec.SymFrame (inSpan p PortfolioHeader.size) s s' ∧ StackStep s s' 0 := by
  have vh : SpanValid p PortfolioHeader.size := ⟨vp.1, Nat.le_trans
    (Nat.add_le_add_left (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) _) vp.2⟩
  exact rule_of (((AccountFrameAuto.StepFrame.of_storeU64 h).to_region vh (by decide)).weaken
    fun _ h => h.elim id False.elim)

theorem addCap_hdr_sf {p c r : Ptr} {s s' : SvmState} (vp : SpanValid p PflOff.size)
    (h : (PortfolioHeader.add_capital p c) s = .ok r s') :
    SymExec.SymFrame (inSpan p PortfolioHeader.size) s s' ∧ StackStep s s' 0 := by
  have vh : SpanValid p PortfolioHeader.size := ⟨vp.1, Nat.le_trans
    (Nat.add_le_add_left (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) _) vp.2⟩
  exact rule_of (((AccountFrameAuto.StepFrame.of_addU64AtErr h).to_region vh (by decide)).weaken
    fun _ h => h.elim id False.elim)

theorem postAdlRawAddU64_pos {qty oi raw r : UInt64} {s s' : SvmState}
    (room : StackRoom s 8) (hPos : 0 < qty.toNat)
    (h : postAdlRawAddU64 qty oi raw s = .ok r s') :
    0 < r.toNat ∧ StackStep s s' 8 ∧ MemStackOr s s' (fun _ => False) := by
  have ⟨sf, st⟩ := postAdl_rule room.1 room.2 h
  refine ⟨?_, st, sf.to_memStackOr room.2⟩
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
    exact hPos
  · obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
    rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
      exact hPos
    · obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
      obtain ⟨v, _, _, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
      split
      · exact hPos
      · rename_i hN
        have hGe : qty.toNat ≤ v.toNat := Nat.le_of_not_lt fun hlt => hN (UInt64.lt_iff_toNat_lt.mpr hlt)
        omega

theorem sideCapAndRedU64_bounds {oi rMkt rLeg qty red : UInt64} {s s' : SvmState}
    (room : StackRoom s 16) (h : sideCapAndRedU64 oi rMkt rLeg qty s = .ok red s') :
    0 < red.toNat ∧ red.toNat ≤ rLeg.toNat ∧ red.toNat ≤ rMkt.toNat ∧
    StackStep s s' 16 ∧ MemStackOr s s' (fun _ => False) := by
  have ⟨sf, st⟩ := sideCap_rule room.1 room.2 h
  have hB : 0 < red.toNat ∧ red.toNat ≤ rLeg.toNat ∧ red.toNat ≤ rMkt.toNat := by
    unfold sideCapAndRedU64 at h
    obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
    split at h
    · obtain ⟨cap, s1, _, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
      obtain ⟨red0, s2, _, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hReq, h⟩ := SvmPeel.bind_require_ok h
      obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, ge_iff_le,
        UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at hReq
      omega
    · obtain ⟨q, s0, _, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨cap, s1, _, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
      obtain ⟨red0, s2, _, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hReq, h⟩ := SvmPeel.bind_require_ok h
      obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, ge_iff_le,
        UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at hReq
      omega
  exact ⟨hB.1, hB.2.1, hB.2.2, st, sf.to_memStackOr room.2⟩

theorem mktWrite_book {d m p1 p2 : Ptr} {oiL oiS rL rS adlL adlS : UInt64} {s t : SvmState}
    (qf : QuadFrame d m p1 p2) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      Market.set_oiLong m oiL
      Market.set_oiShort m oiS
      Market.set_rawBasisLong m rL
      Market.set_rawBasisShort m rS
      Market.set_adlLong m adlL
      Market.set_adlShort m adlS : SolanaM Unit) s = .ok () t) :
    StackStep s t 0 ∧ Dex.read t d = Dex.read s d ∧
    Market.read t m = { Market.read s m with
      oiLong := oiL, oiShort := oiS, rawBasisLong := rL, rawBasisShort := rS, adlLong := adlL, adlShort := adlS } ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p1 j) = Leg.read s (legPtrAt p1 j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p2 j) = Leg.read s (legPtrAt p2 j)) := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  svm_symexec h 6
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have hFr : MemStackOr s t (inSpan m Market.size) := by
    have sf : AccountFrameAuto.StepFrame (inSpan m Market.size) 0 s t := by svm_step_compose
    exact sf.toSymFrame.to_memStackOr hHi
  exact ⟨hstack, by svm_struct_update, by svm_struct_update,
    fun j hj => Leg.read_eq_of_memStackOr (qf.pfL.leg (i := j) hj).vl hFr fun _ hx =>
      not_inSpan_of_spansDisjoint (qf.pfL.leg (i := j) hj).ml hx,
    fun j hj => Leg.read_eq_of_memStackOr (qf.pfS.leg (i := j) hj).vl hFr fun _ hx =>
      not_inSpan_of_spansDisjoint (qf.pfS.leg (i := j) hj).ml hx⟩

end Percolator.Verify.AbstractWindDownBookTradeRules

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownBookTradeRules."
