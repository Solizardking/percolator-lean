import Percolator.Verify.TypedMarketBookTradeCoreNet

/-! Unified `tradeCore` (modes 0-3) and `tradeNettedCore` (mode 4) preservation of `TwoPflBookRel`. -/

namespace Percolator.Verify.TypedMarketBookTradeCore

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs TypedTradeWire3 TypedPoolBucketTradeRules
open Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.TradeAndLiqOps
open TypedMarketBookBase TypedMarketBookTwoPfl TypedMarketBookTradeRules TypedMarketBookTradeCore1
open TypedMarketBookTradeCore0 TypedMarketBookTradeCore1C TypedMarketBookTradeCore23
open TypedMarketBookTradeFrame

open TypedMarketBookTradeCoreNet
export TypedMarketBookTradeCoreNet (core_book netted_book)

theorem core_not_resolved {d m pL pS args : Ptr} {s s' : SvmState}
    (h : tradeCore d m pL pS args s = .ok () s') : (Market.read s m).status ≠ STATUS_RESOLVED := by
  unfold tradeCore at h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨mode, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨st, hst, h⟩ := SvmPeel.bind_pureM_ok h
  have hStEq : (Market.read s m).status = st := ((loadU8_ok_iff ..).mp hst).1.symm
  obtain ⟨_, s1, _, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
  rw [hStEq]
  by_cases m0 : (mode == 0) = true
  · rw [ite_eq_left m0] at h
    obtain ⟨hr, _⟩ := SvmPeel.bind_require_ok h
    rw [beq_iff_eq.mp hr]
    decide
  rw [ite_eq_right m0] at h
  by_cases m1 : (mode == 1) = true
  · rw [ite_eq_left m1] at h
    obtain ⟨hr, _⟩ := SvmPeel.bind_require_ok h
    rcases Bool.or_eq_true_iff.mp hr with h1 | h2
    · rw [beq_iff_eq.mp h1]
      decide
    · rw [beq_iff_eq.mp h2]
      decide
  rw [ite_eq_right m1] at h
  by_cases m23 : (mode == 2 || mode == 3) = true
  · rw [ite_eq_left m23] at h
    obtain ⟨hr, _⟩ := SvmPeel.bind_require_ok h
    rcases Bool.or_eq_true_iff.mp hr with h1 | h2
    · rw [beq_iff_eq.mp h1]
      decide
    · rw [beq_iff_eq.mp h2]
      decide
  rw [ite_eq_right m23] at h
  cases h

private theorem netted_not_resolved {d m pL pS args : Ptr} {s s' : SvmState}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 3368)
    (h : tradeNettedCore d m pL pS args s = .ok () s') :
    (Market.read s m).status ≠ STATUS_RESOLVED := by
  have hHi := room.2
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCap_rule]
  have hQtyPos : 0 < (s.readU64 (args + TradeArgs.qtyOff)).toNat :=
    UInt64.lt_iff_toNat_lt.mp hreq
  have hMem2 : SymExec.MemBelowSpOr s s₆ (fun _ => False) := by svm_frame_close
  have hM6 : Market.read s₆ m = Market.read s m :=
    Market.read_eq_of_memStackOr qf.pfL.vm (hMem2.to_memStackOr hHi) fun _ _ => id
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨hCb0, h⟩
  · svm_symexec h 3
    obtain ⟨_, _, hPos, _⟩ := (bind_ok_iff ..).mp h
    have hMem9 : SymExec.MemBelowSpOr s s₉ (fun _ => False) := by svm_frame_close
    have hM9 : Market.read s₉ m = Market.read s m :=
      Market.read_eq_of_memStackOr qf.pfL.vm (hMem9.to_memStackOr hHi) fun _ _ => id
    exact hM9 ▸ core_not_resolved hPos
  · have hCbZero : (if s.readU64 (args + TradeArgs.qtyOff) <
        (if closeB < closeS then closeB else closeS) then s.readU64 (args + TradeArgs.qtyOff)
      else if closeB < closeS then closeB else closeS) = 0 := by
      apply UInt64.toNat_inj.mp
      have h0 : ¬ (0 < _) := fun hlt => hCb0 (UInt64.lt_iff_toNat_lt.mpr hlt)
      simp only [UInt64.toNat_zero]
      omega
    have hRem1Pos : s.readU64 (args + TradeArgs.qtyOff) -
        (if s.readU64 (args + TradeArgs.qtyOff) < (if closeB < closeS then closeB else closeS)
          then s.readU64 (args + TradeArgs.qtyOff) else if closeB < closeS then closeB else closeS) > 0 := by
      rw [hCbZero, UInt64.sub_zero]
      exact hreq
    rw [ite_eq_left hRem1Pos] at h
    have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
    simp only [hA, UInt64.reduceToNat] at hstack
    have hr1 := room.1
    have hR6 : StackRoom s₆ 16 := ⟨by
        unfold StackStep at hstack
        omega,
      by
        unfold StackStep at hstack
        omega⟩
    svm_symexec h 2 using [legCap_rule]
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_symexec h 2
      obtain ⟨_, _, hCore, _⟩ := (bind_ok_iff ..).mp h
      have hM10 : Market.read s₁₀ m = Market.read s m :=
        Market.read_eq_of_memStackOr qf.pfL.vm ((show SymExec.MemBelowSpOr s s₁₀ (fun _ => False) by
          svm_frame_close).to_memStackOr hHi) fun _ _ => id
      exact hM10 ▸ core_not_resolved hCore
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_symexec h 2
      obtain ⟨_, _, hCore, _⟩ := (bind_ok_iff ..).mp h
      have hM10 : Market.read s₁₀ m = Market.read s m :=
        Market.read_eq_of_memStackOr qf.pfL.vm ((show SymExec.MemBelowSpOr s s₁₀ (fun _ => False) by
          svm_frame_close).to_memStackOr hHi) fun _ _ => id
      exact hM10 ▸ core_not_resolved hCore
    · rw [ite_eq_left hRem1Pos] at h
      svm_symexec h 2
      have hM10 : Market.read s₁₀ m = Market.read s m :=
        Market.read_eq_of_memStackOr qf.pfL.vm ((show SymExec.MemBelowSpOr s s₁₀ (fun _ => False) by
          svm_frame_close).to_memStackOr hHi) fun _ _ => id
      exact hM10 ▸ core_not_resolved h

theorem dispatch_book {d m pL pS args : Ptr} {mk : Pubkey} {s s' : SvmState} {mode : UInt8}
    (tl : Bool) (qf : QuadFrame d m pL pS) (room : StackRoom s 3368)
    (hK : MktKeyOk d m pL pS (s.readU64 (args + TradeArgs.mktKeyOff)) mk s)
    (run : (if mode == 4 then tradeNettedCore d m (cond tl pL pS) (cond tl pS pL) args
      else tradeCore d m (cond tl pL pS) (cond tl pS pL) args) s = .ok () s') :
    TwoPflBookRel d m pL pS mk s s' ∧ (Market.read s m).status ≠ STATUS_RESOLVED := by
  have qf' : QuadFrame d m (cond tl pL pS) (cond tl pS pL) := tl.casesOn qf.swap qf
  have hK' : MktKeyOk d m (cond tl pL pS) (cond tl pS pL) (s.readU64 (args + TradeArgs.mktKeyOff)) mk s :=
    tl.casesOn hK.swap hK
  have orient : TwoPflBookRel d m (cond tl pL pS) (cond tl pS pL) mk s s' →
      TwoPflBookRel d m pL pS mk s s' := tl.casesOn TwoPflBookRel.swap id
  rcases TypedTradeAndLiqSpecs.ifRun run with ⟨_, run⟩ | ⟨_, run⟩
  · exact ⟨orient (netted_book qf' room hK' run).2, netted_not_resolved qf' room run⟩
  · exact ⟨orient (core_book qf' (room.mono (by decide)) hK' run).2.1, core_not_resolved run⟩

#print axioms core_book
#print axioms netted_book
#print axioms dispatch_book

end Percolator.Verify.TypedMarketBookTradeCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTradeCore."
