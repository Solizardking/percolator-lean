/-
  Percolator.Verify.PromiseCoreTradeFootprints
  Write footprints of the Core trade kernels, built on `PromiseCoreKernelFootprints`.
  PROVED here, each from a successful kernel run and the stack room written in its statement:
  * `tradeCore` (modes 0, 1, 2, 3) and the netted `tradeNettedCore` write only inside
    `TradeW SolventW dex market pflL pflS`: the `Dex` record, both portfolio records and the market bytes
    outside the four oracle fields, `buffer` and `cumBadDebtPaid`.
  * the margin, freshness and close-cap kernels they call write no account byte at all.
  NOT proved here: anything about the values written, and no handler or `Core.dispatch` statement.
-/
import Percolator.Verify.PromiseCoreKernelFootprints
import Percolator.Verify.AbstractTradeAndLiqSpecsA

namespace Percolator.Verify.PromiseCoreTradeFootprints

open LeanSVM LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Verify.SvmPeel
open Percolator.Core.Kernels Percolator.Verify.PromiseCoreKernelFootprints

theorem applyExecSpread_foot {m p q qty px : UInt64} {c : Bool} {s t : SvmState} (hr : 16 ≤ s.stackSp.toNat)
    (h : applyExecSpread m p q qty px c s = .ok () t) :
    SymFrame (fun x => Rec p 976 x ∨ Rec q 976 x) s t ∧ StackStep s t 16 := by
  unfold applyExecSpread at h
  svm_symexec +split h
  all_goals foot_done

theorem creditTradeFee_foot {d m fee : UInt64} {s t : SvmState} (h : creditTradeFee d m fee s = .ok () t) :
    SymFrame (DMW SolventW d m) s t ∧ StackStep s t 0 := by
  unfold creditTradeFee at h
  svm_symexec +split h
  all_goals foot_done

theorem updatePremiumEwma_foot {m qty px mk oi : UInt64} {s t : SvmState}
    (h : updatePremiumEwma m qty px mk oi s = .ok () t) : SymFrame (SolventW m) s t ∧ StackStep s t 0 := by
  unfold updatePremiumEwma at h
  svm_symexec +split h
  all_goals foot_done

theorem creditLegRaw_foot {m p i add cur : UInt64} {sd : UInt8} {s t : SvmState} (hi : i < MAX_LEGS)
    (hr : 64 ≤ s.stackSp.toNat) (h : creditLegRaw m p i sd add cur s = .ok () t) :
    SymFrame (fun x => SolventW m x ∨ Rec p 976 x) s t ∧ StackStep s t 64 := by
  unfold creditLegRaw at h
  svm_symexec +split h using [syncLegMargins_foot]
  all_goals foot_done

theorem debitLegRaw_foot {m p i sub cur : UInt64} {s t : SvmState} (hi : i < MAX_LEGS)
    (hr : 64 ≤ s.stackSp.toNat) (h : debitLegRaw m p i sub cur s = .ok () t) :
    SymFrame (fun x => SolventW m x ∨ Rec p 976 x) s t ∧ StackStep s t 64 := by
  unfold debitLegRaw at h
  svm_symexec +split h using [syncLegMargins_foot]
  all_goals foot_done

theorem legCloseCap_foot {rb oi rw r : UInt64} {s t : SvmState} (hr : 8 ≤ s.stackSp.toNat)
    (h : legCloseCap rb oi rw s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  unfold legCloseCap at h
  svm_symexec +split h
  all_goals foot_done
theorem postAdlRawAddU64_foot {q oi rw r : UInt64} {s t : SvmState} (hr : 8 ≤ s.stackSp.toNat)
    (h : postAdlRawAddU64 q oi rw s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  unfold postAdlRawAddU64 at h
  svm_symexec +split h
  all_goals foot_done
theorem sideCapAndRedU64_foot {oi rm rl q r : UInt64} {s t : SvmState} (hr : 16 ≤ s.stackSp.toNat)
    (h : sideCapAndRedU64 oi rm rl q s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 16 := by
  unfold sideCapAndRedU64 at h
  svm_symexec +split h using [proportionalRawRedU64]
  all_goals foot_done
theorem computeMarginReq_foot {e mk bps r : UInt64} {s t : SvmState} (hr : 16 ≤ s.stackSp.toNat)
    (h : computeMarginReq e mk bps s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 16 := by
  unfold computeMarginReq at h
  svm_symexec +split h
  all_goals foot_done
theorem legCloseCapU64_foot {m p mid r : UInt64} {sd : UInt8} {s t : SvmState} (hr : 8 ≤ s.stackSp.toNat)
    (h : legCloseCapU64 m p mid sd s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  unfold legCloseCapU64 at h
  svm_symexec +split h
  all_goals foot_done

theorem bilateralReduceCore_foot {m p q i j qty rl rs cur : UInt64} {rq : Bool} {s t : SvmState}
    (hi : i < MAX_LEGS) (hj : j < MAX_LEGS) (hr : 160 ≤ s.stackSp.toNat)
    (h : bilateralReduceCore m p q i j qty rl rs cur rq s = .ok () t) :
    SymFrame (fun x => SolventW m x ∨ Rec p 976 x ∨ Rec q 976 x) s t ∧ StackStep s t 160 := by
  unfold bilateralReduceCore at h
  svm_symexec +split h using [deriveAdlU64_foot, legCloseCap_foot, debitLegRaw_foot]
  all_goals foot_done

theorem verifyLegFreshAgainstMkt_foot {pf lp mk pid cur : UInt64} {rl : Bool} {s t : SvmState}
    (hr : 48 ≤ s.stackSp.toNat) (h : verifyLegFreshAgainstMkt pf lp mk pid cur rl s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t 48 := by
  unfold verifyLegFreshAgainstMkt at h
  svm_symexec +split h using [effQtyCeil, computeMarginWithAdlFloor_foot, mulDiv64CeilSat_foot]
  all_goals foot_done

instance (a k i c : UInt64) : PureOp (findMktInArrLoop a k i c) :=
  ⟨AbstractTradeAndLiqSpecs.findMktInArrLoop_pure a k i c⟩
instance (cur k rem : UInt64) : PureOp (findMktInTrailLoop cur k rem) :=
  ⟨fun _ _ _ h => (AbstractTradeAndLiqSpecs.findMktInTrailLoop_readback h).1⟩

theorem verifyLegMktFresh_foot {pf lp fc cur : UInt64} {rl : Bool} {s t : SvmState} (hr : 48 ≤ s.stackSp.toNat)
    (h : verifyLegMktFresh pf lp fc cur rl s = .ok () t) : SymFrame (fun _ => False) s t ∧ StackStep s t 48 := by
  unfold verifyLegMktFresh at h
  svm_symexec +split h using [verifyLegFreshAgainstMkt_foot]
  all_goals foot_done

theorem checkAllLegsFreshLoop_foot (pf fc cur idx : UInt64) (rl : Bool) (s t : SvmState)
    (hr : (48 * (8 - idx.toNat) ≤ s.stackSp.toNat)) (h : checkAllLegsFreshLoop pf fc cur idx rl s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t (48 * (8 - idx.toNat)) := by
  rw [checkAllLegsFreshLoop] at h
  svm_symexec +split h using [verifyLegMktFresh_foot]
  · exact hpost ▸ ⟨SymFrame.refl _ _, StackStep.refl _ _⟩
  all_goals
    have i8 := Specs.lt8_of_not_ge hc
    have e := Specs.succ_toNat i8
    have room : 48 * (8 - (idx + 1).toNat) ≤ (by first | exact s₁ | exact s : SvmState).stackSp.toNat := by
      first
        | (simp only [StackStep] at hstack
           omega)
        | omega
    obtain ⟨f, st⟩ := checkAllLegsFreshLoop_foot pf fc cur (idx + 1) rl _ t room h
    refine ⟨by first | exact hframe.trans_false_left f | exact f, ?_⟩
    simp only [StackStep] at *
    omega
termination_by 8 - idx.toNat
decreasing_by
  all_goals omega

theorem requirePortfolioIm_foot {p fc cur : UInt64} {s t : SvmState} (hr : 384 ≤ s.stackSp.toNat)
    (h : requirePortfolioIm p fc cur s = .ok () t) : SymFrame (fun _ => False) s t ∧ StackStep s t 384 := by
  unfold requirePortfolioIm at h
  svm_symexec +split h using [checkAllLegsFreshLoop_foot]
  all_goals foot_done

theorem tradeCore_foot {d m p q a : UInt64} {s t : SvmState} (hr : 2048 ≤ s.stackSp.toNat)
    (h : tradeCore d m p q a s = .ok () t) : SymFrame (TradeW SolventW d m p q) s t ∧ StackStep s t 2048 := by
  unfold tradeCore at h
  svm_symexec +split h using [getClockSlot_foot, checkOracleFresh, findOrAllocLegSlot_foot,
    @settleAndRefreshLeg_foot, @applyExecSpread_foot, postAdlRawAddU64_foot, deriveAdlU64_foot, legCloseCap_foot,
    computeMarginReq_foot, creditTradeFee_foot, updatePremiumEwma_foot, creditLegRaw_foot, debitLegRaw_foot,
    requirePortfolioIm_foot, sideCapAndRedU64_foot, bilateralReduceCore_foot, freeLegIfEmpty_foot]
  all_goals first | cases h | foot_done

theorem tradeNettedCore_foot {d m p q a : UInt64} {s t : SvmState} (hr : 6400 ≤ s.stackSp.toNat)
    (h : tradeNettedCore d m p q a s = .ok () t) : SymFrame (TradeW SolventW d m p q) s t ∧ StackStep s t 6400 := by
  unfold tradeNettedCore at h
  svm_symexec +split h using [legCloseCapU64_foot, tradeCore_foot]
  all_goals
    have := hF₁.spLe
    have := hF₂.spLe
    rw [show (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat = 40 from rfl] at halloc
    exact ⟨hframe.weaken_below (by foot_sub [UInt64.toNat_sub _ subArgs]),
      KernelSpecs.stackStep_mono hstack (by decide)⟩

end Percolator.Verify.PromiseCoreTradeFootprints
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreTradeFootprints."
