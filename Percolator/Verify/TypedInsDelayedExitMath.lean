import Percolator.Verify.AbstractInsQueueNiTrace
import Percolator.Verify.TypedInsWithdrawExists
import LeanSVM.Verify.Hygiene

/-!
# Insurance/Buffer Delayed Exit Math & Unmatured Queue-NI Trace Summary (Issue #148)

Pure payout/cap arithmetic connecting `wdPayNat` to `proratedClaimPayout` and proving
`payout ≥ capLimit` (and `payout = exitCap` on full burn) whenever live NAV/share ratio
satisfies `nav0 * S1 ≤ cash1 * S0`, plus an unmatured summary over `#134`'s
`CompiledInsBufQueueTrace` (valid right after `RequestWithdraw`, before the delay unlocks).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitMath

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedBufferNavAndBounty Percolator.Verify.TypedBufferExitLiveness
open Percolator.Verify.AbstractCoreLiveInsBuf Percolator.Verify.AbstractCoreLiveClaim
open Percolator.Verify.AbstractCoreLiveTradeCore Percolator.Verify.TypedCorePoolNavComplete
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedWithdrawQueueNiAgave
open Percolator.Verify.AbstractInsQueueNiSteps Percolator.Verify.AbstractInsQueueNiOpp
open Percolator.Verify.AbstractInsQueueNiTrace Percolator.Verify.TypedInsWithdrawExists

/-! ### 1. Exact Prorated Cap & Live-Payout Inequalities -/

/-- Whenever `xCap = floor(req * nav0 / S0)` and `nav0 * S1 ≤ cash1 * S0`, the prorated
    exit cap `floor(burn * xCap / req)` never exceeds live pro-rata `floor(burn * cash1 / S1)`. -/
theorem prorated_cap_le_live_of_ratio {burn req nav0 cash1 S0 S1 xCap : Nat}
    (hReq : 0 < req) (hS0 : 0 < S0) (hS1 : 0 < S1)
    (hRatio : nav0 * S1 ≤ cash1 * S0) (hCap : xCap = req * nav0 / S0) :
    burn * xCap / req ≤ burn * cash1 / S1 := by
  rw [Nat.le_div_iff_mul_le hS1]
  have hReqS0 : 0 < req * S0 := Nat.mul_pos hReq hS0
  apply Nat.le_of_mul_le_mul_right (c := req * S0) _ hReqS0
  have h1 : burn * xCap / req * req ≤ burn * xCap := Nat.div_mul_le_self (burn * xCap) req
  have h2 : xCap * S0 ≤ req * nav0 := by
    rw [hCap]
    exact Nat.div_mul_le_self (req * nav0) S0
  calc
    burn * xCap / req * S1 * (req * S0)
        = (burn * xCap / req * req) * S0 * S1 := by ac_rfl
    _ ≤ (burn * xCap) * S0 * S1 := Nat.mul_le_mul_right S1 (Nat.mul_le_mul_right S0 h1)
    _ = burn * (xCap * S0) * S1 := by ac_rfl
    _ ≤ burn * (req * nav0) * S1 := Nat.mul_le_mul_right S1 (Nat.mul_le_mul_left burn h2)
    _ = burn * req * (nav0 * S1) := by ac_rfl
    _ ≤ burn * req * (cash1 * S0) := Nat.mul_le_mul_left (burn * req) hRatio
    _ = burn * cash1 * (req * S0) := by ac_rfl

/-- Unconditionally (for any `delay` and `burn ≤ pending`), `proratedClaimPayout` is a lower
    bound on `wdPayNat`, and equals `wdPayNat` whenever `delay > 0`. -/
theorem wdPayNat_prorated_bounds {s : SvmState} {ix : LeanSVM.ByteSlice} {pData rData : Ptr}
    {ins : UInt64} (hPend : 0 < (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat)
    (hBurnLe : (s.readU64 (ix.ptr + 1)).toNat ≤
      (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat) :
    let burn := (s.readU64 (ix.ptr + 1)).toNat
    let tot := (s.readU64 (pData + InsPoolOff.totalShares)).toNat
    let xCap := (s.readU64 (rData + InsRecOff.exitCapPayout)).toNat
    let pend := (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat
    proratedClaimPayout burn ins.toNat tot xCap pend ≤ wdPayNat s ix pData rData ins ∧
      (s.readU64 (pData + InsPoolOff.withdrawDelaySlots) > 0 →
        wdPayNat s ix pData rData ins = proratedClaimPayout burn ins.toNat tot xCap pend) := by
  intro burn tot xCap pend
  have hCapLeU64 : burn * xCap / pend ≤ 2 ^ 64 - 1 := by
    have hMul : burn * xCap ≤ pend * xCap := Nat.mul_le_mul_right xCap hBurnLe
    have hDiv : burn * xCap / pend ≤ xCap := by
      have h := Nat.div_le_div_right (c := pend) hMul
      rwa [Nat.mul_div_cancel_left xCap hPend] at h
    have hxLt : xCap < 2 ^ 64 := UInt64.toNat_lt _
    omega
  unfold wdPayNat capNat proratedClaimPayout claimPayout floorMulDiv
  by_cases hd : s.readU64 (pData + InsPoolOff.withdrawDelaySlots) > 0
  · simp only [hd, ↓reduceIte]
    exact ⟨Nat.le_refl _, fun _ => rfl⟩
  · simp only [hd, ↓reduceIte]
    refine ⟨?_, fun h => False.elim h⟩
    dsimp only [burn, tot, xCap, pend] at hCapLeU64 ⊢
    omega

/-- Whenever `xCap = floor(pend * nav0 / S0)` and `nav0 * S1 ≤ ins * S0`, the compiled
    payout `wdPayNat` is at least the prorated exit cap `floor(burn * xCap / pend)` (and
    equals it when `delay > 0`, and on full burn `burn = pend`, `xCap ≤ wdPayNat` and
    `wdPayNat = xCap` when `delay > 0`). -/
theorem wdPayNat_ge_cap_of_ratio {s : SvmState} {ix : LeanSVM.ByteSlice} {pData rData : Ptr}
    {ins : UInt64} {nav0 S0 : Nat}
    (hPend : 0 < (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat)
    (hBurnLe : (s.readU64 (ix.ptr + 1)).toNat ≤
      (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat)
    (hS0 : 0 < S0) (hS1 : 0 < (s.readU64 (pData + InsPoolOff.totalShares)).toNat)
    (hRatio : nav0 * (s.readU64 (pData + InsPoolOff.totalShares)).toNat ≤ ins.toNat * S0)
    (hCap : (s.readU64 (rData + InsRecOff.exitCapPayout)).toNat =
      (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat * nav0 / S0) :
    let burn := (s.readU64 (ix.ptr + 1)).toNat
    let xCap := (s.readU64 (rData + InsRecOff.exitCapPayout)).toNat
    let pend := (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat
    burn * xCap / pend ≤ wdPayNat s ix pData rData ins ∧
      (s.readU64 (pData + InsPoolOff.withdrawDelaySlots) > 0 →
        wdPayNat s ix pData rData ins = burn * xCap / pend) ∧
      (burn = pend →
        xCap ≤ wdPayNat s ix pData rData ins ∧
        (s.readU64 (pData + InsPoolOff.withdrawDelaySlots) > 0 →
          wdPayNat s ix pData rData ins = xCap)) := by
  intro burn xCap pend
  obtain ⟨hGe, hEq⟩ := wdPayNat_prorated_bounds (ins := ins) hPend hBurnLe
  have hLeLive : burn * xCap / pend ≤
      burn * ins.toNat / (s.readU64 (pData + InsPoolOff.totalShares)).toNat :=
    prorated_cap_le_live_of_ratio hPend hS0 hS1 hRatio hCap
  have hProEq : proratedClaimPayout burn ins.toNat
      (s.readU64 (pData + InsPoolOff.totalShares)).toNat xCap pend = burn * xCap / pend := by
    unfold proratedClaimPayout claimPayout
    exact Nat.min_eq_right hLeLive
  rw [hProEq] at hGe hEq
  refine ⟨hGe, hEq, fun hFull => ?_⟩
  have hCan : burn * xCap / pend = xCap := by
    rw [hFull]
    exact Nat.mul_div_cancel_left xCap hPend
  rw [hCan] at hGe hEq
  exact ⟨hGe, hEq⟩

/-! ### 2. Unmatured Summary over `#134`'s `CompiledInsBufQueueTrace` -/

private theorem step_facts_unmatured {w : TypedWorld} {t : Tracking w} {rInsKey rBufKey : Pubkey}
    {a b : Snapshot t} (step : CompiledInsBufQueueStep t rInsKey rBufKey a b) (good : a.nav.Good) :
    b.nav.Good ∧ b.chain.accts rInsKey = a.chain.accts rInsKey ∧
      b.chain.accts rBufKey = a.chain.accts rBufKey ∧ a.chain.slot ≤ b.chain.slot ∧
      InsPoolTrace t.cap a.nav.insurance b.nav.insurance ∧
      (acctMktStatus a.nav.market ≠ STATUS_RESOLVED →
        acctMktStatus b.nav.market ≠ STATUS_RESOLVED →
        (acctMktInsFronted b.nav.market).toNat ≤ (acctMktInsFronted a.nav.market).toNat →
        (acctMktInsurance a.nav.market).toNat * b.nav.insuranceShares ≤
          (acctMktInsurance b.nav.market).toNat * a.nav.insuranceShares) ∧
      (b.nav.buffer.cumCharged = a.nav.buffer.cumCharged →
        a.nav.buffer.cash * b.nav.buffer.totalShares ≤
          b.nav.buffer.cash * a.nav.buffer.totalShares) := by
  cases step with
  | coreLive commit hDisj hExt inv insUnsigned bufUnsigned ghostCounters ro =>
    rename_i op metas sg ix hCpi post bounds policy token2022 signer run scope
    obtain ⟨hShEq, hBufShEq⟩ := core_ownerRule_preserves_pool_shares hDisj hExt
    have hBufEq : b.nav.buffer = bufferLawPost a.nav.buffer (acctMktBuffer b.nav.market).toNat := by
      unfold bufferLawPost
      have hCash := b.bound.cash
      cases hb : b.nav.buffer
      cases ha : a.nav.buffer
      simp_all only
    let cs : CompiledCorePoolStep w t.key t.insPool t.bufPool t.cap a.nav b.nav :=
      .core ⟨a.chain, metas, sg, ix, hCpi, post, op, bounds, inv, policy, token2022, signer, scope,
          run, a.bound.market, commit ▸ b.bound.market, a.bound.live, b.bound.live⟩
        a.bound.insuranceAuthority t.insNonzero insUnsigned
        a.bound.bufferAuthority t.bufNonzero bufUnsigned a.bound.cap hShEq hBufEq
    obtain ⟨goodB, facts⟩ := compiledCorePoolStep_facts cs good
    refine ⟨goodB,
      commit ▸ receipt_readOnly_frame a.chain metas sg post (fun m hm hw => (ro m hm hw).1),
      commit ▸ receipt_readOnly_frame a.chain metas sg post (fun m hm hw => (ro m hm hw).2),
      commit ▸ UInt64.le_refl _, facts.1, ?_, facts.2.2.1⟩
    intro actA actB hFLe
    have insF : InsPoolTrace t.cap
        ((acctMktInsurance a.nav.market).toNat, (acctMktInsFronted a.nav.market).toNat,
          a.nav.insuranceShares, false)
        ((acctMktInsurance b.nav.market).toNat, (acctMktInsFronted b.nav.market).toNat,
          b.nav.insuranceShares, false) := by
      simpa only [PoolNavState.insurance, decide_eq_false actA, decide_eq_false actB] using facts.1
    have hComb := (insPoolTrace_nav_nondecreasing good.2.2.1 insF).2 rfl
    dsimp only at hComb
    rw [hShEq] at hComb ⊢
    exact Nat.mul_le_mul_right _ (by
      have := Nat.le_of_mul_le_mul_right hComb good.2.2.1
      omega)
  | insLiquidity bounds authentic commit execution bufRO counters ro =>
    have mktBufEq := insLiquidity_derives_mktBufEq bounds authentic commit execution
    have hBufEq := ins_commit_derives_buf_eq commit bufRO mktBufEq counters
    obtain ⟨goodB, facts⟩ := compiledCorePoolStep_facts (bufPool := t.bufPool)
      (.insuranceModule (execution.compiled good.2.2.1) hBufEq b.bound.cash) good
    exact ⟨goodB, commit ▸ receipt_readOnly_frame _ _ _ _ (fun m hm hw => (ro m hm hw).1),
      commit ▸ receipt_readOnly_frame _ _ _ _ (fun m hm hw => (ro m hm hw).2),
      commit ▸ UInt64.le_refl _, facts.1,
      fun _ _ _ => poolInsuranceStep_cash_ratio (execution.compiled good.2.2.1) good.2.2.1,
      fun _ => by rw [hBufEq]
                  exact Nat.le_refl _⟩
  | insLiquidityLinked exec counters ro =>
    obtain ⟨goodB, hBufEq, hTr, hRat⟩ := exec.insStep_and_ratio good counters
    exact ⟨goodB, exec.commit ▸ receipt_readOnly_frame _ _ _ _ (fun m hm hw => (ro m hm hw).1),
      exec.commit ▸ receipt_readOnly_frame _ _ _ _ (fun m hm hw => (ro m hm hw).2),
      exec.commit ▸ UInt64.le_refl _, hTr, fun _ _ _ => hRat, fun _ => hBufEq ▸ Nat.le_refl _⟩
  | bufLiquidity bounds authentic commit execution insRO ro =>
    have mktInsEq := bufLiquidity_derives_mktInsEq bounds authentic commit execution
    have hInsEq := buf_commit_derives_ins_eq commit insRO mktInsEq
    obtain ⟨goodB, facts⟩ := compiledCorePoolStep_facts (insPool := t.insPool) (cap := t.cap)
      (.bufferModule execution.compiled hInsEq b.bound.cash) good
    have hI : (acctMktInsurance b.nav.market).toNat = (acctMktInsurance a.nav.market).toNat :=
      congrArg Prod.fst hInsEq
    have hS : b.nav.insuranceShares = a.nav.insuranceShares :=
      congrArg (fun p : Nat × Nat × Nat × Bool => p.2.2.1) hInsEq
    exact ⟨goodB, commit ▸ receipt_readOnly_frame _ _ _ _ (fun m hm hw => (ro m hm hw).1),
      commit ▸ receipt_readOnly_frame _ _ _ _ (fun m hm hw => (ro m hm hw).2),
      commit ▸ UInt64.le_refl _, facts.1,
      fun _ _ _ => by rw [hI, hS]
                      exact Nat.le_refl _, facts.2.2.1⟩
  | bufLiquidityLinked exec ro =>
    obtain ⟨goodB, hInsEq, hBufR⟩ := exec.bufStep_and_ratio good
    have hI : (acctMktInsurance b.nav.market).toNat = (acctMktInsurance a.nav.market).toNat :=
      congrArg Prod.fst hInsEq
    have hS : b.nav.insuranceShares = a.nav.insuranceShares :=
      congrArg (fun p : Nat × Nat × Nat × Bool => p.2.2.1) hInsEq
    exact ⟨goodB, exec.commit ▸ receipt_readOnly_frame _ _ _ _ (fun m hm hw => (ro m hm hw).1),
      exec.commit ▸ receipt_readOnly_frame _ _ _ _ (fun m hm hw => (ro m hm hw).2),
      exec.commit ▸ UInt64.le_refl _, hInsEq ▸ .refl _,
      fun _ _ _ => hI ▸ hS ▸ Nat.le_refl _, fun _ => hBufR⟩
  | insQueueOp bounds opKind exec counters ro =>
    obtain ⟨hIns, hBuf, hZero⟩ := ins_queue_dispatch_preserves_nav bounds opKind exec counters
    have hI : (acctMktInsurance b.nav.market).toNat = (acctMktInsurance a.nav.market).toNat :=
      congrArg Prod.fst hIns
    have hS : b.nav.insuranceShares = a.nav.insuranceShares :=
      congrArg (fun p : Nat × Nat × Nat × Bool => p.2.2.1) hIns
    exact ⟨⟨hZero good.1, b.bound.cash, hS ▸ good.2.2.1, hBuf ▸ good.2.2.2⟩,
      exec ▸ executeChainTxnWithCpi_readOnly_eq a.chain t.moduleId InsuranceModule.dispatch
        _ _ _ _ (fun m hm hw => (ro m hm hw).1),
      exec ▸ executeChainTxnWithCpi_readOnly_eq a.chain t.moduleId InsuranceModule.dispatch
        _ _ _ _ (fun m hm hw => (ro m hm hw).2),
      exec ▸ UInt64.le_of_eq (executeChainTxnWithCpi_slot_eq ..).symm, hIns ▸ .refl _,
      fun _ _ _ => Nat.le_of_eq (by rw [hI, hS]), fun _ => Nat.le_of_eq (by rw [hBuf])⟩
  | slotTick slotLe acctsEq counters =>
    have hNav := bound_stutter (congrArg (fun f => f t.key) acctsEq)
      (congrArg (fun f => f t.insPool) acctsEq) (congrArg (fun f => f t.bufPool) acctsEq) counters
    exact ⟨hNav ▸ good, congrArg (fun f => f rInsKey) acctsEq,
      congrArg (fun f => f rBufKey) acctsEq, slotLe, hNav ▸ .refl _,
      fun _ _ _ => Nat.le_of_eq (by rw [hNav]), fun _ => Nat.le_of_eq (by rw [hNav])⟩

/-- Unmatured trace summary over `#134`'s `CompiledInsBufQueueTrace`: preserves both protected
    receipt accounts verbatim, tracks combined-NAV `InsPoolTrace`, and derives live-cash ratios
    across the entire delay window without requiring maturity at the start snapshot `a`. -/
theorem compiled_ins_buf_queue_summary {w : TypedWorld} {t : Tracking w} {rInsKey rBufKey : Pubkey}
    {a b : Snapshot t} {log : List (Snapshot t × Snapshot t)}
    (trace : CompiledInsBufQueueTrace t rInsKey rBufKey a log b) (good : a.nav.Good) :
    b.nav.Good ∧ b.chain.accts rInsKey = a.chain.accts rInsKey ∧
      b.chain.accts rBufKey = a.chain.accts rBufKey ∧ a.chain.slot ≤ b.chain.slot ∧
      InsPoolTrace t.cap a.nav.insurance b.nav.insurance ∧
      (NonIncreasingFronting log → (acctMktInsurance a.nav.market).toNat * b.nav.insuranceShares ≤
        (acctMktInsurance b.nav.market).toNat * a.nav.insuranceShares) ∧
      ((∀ e ∈ log, e.2.nav.buffer.cumCharged = e.1.nav.buffer.cumCharged) →
        a.nav.buffer.cash * b.nav.buffer.totalShares ≤
          b.nav.buffer.cash * a.nav.buffer.totalShares) := by
  induction trace with
  | refl => exact ⟨good, rfl, rfl, UInt64.le_refl _, .refl _,
      fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | @snoc mid last log tr step ih =>
    obtain ⟨goodM, rIEq, rBEq, sLe, insTr, hInsR, hBufR⟩ := ih
    obtain ⟨goodN, rIEq', rBEq', sLe', insStep, hStepIns, hStepBuf⟩ :=
      step_facts_unmatured step goodM
    refine ⟨goodN, rIEq'.trans rIEq, rBEq'.trans rBEq, UInt64.le_trans sLe sLe',
      insTr.trans insStep, ?_, ?_⟩
    · intro hNF
      have hLast := hNF (mid, last) (List.mem_append_right _ List.mem_cons_self)
      exact ratio_trans goodM.2.2.1 (hInsR fun e he => hNF e (List.mem_append_left _ he))
        (hStepIns hLast.1 hLast.2.1 hLast.2.2)
    · intro hNC
      have hLast := hNC (mid, last) (List.mem_append_right _ List.mem_cons_self)
      exact ratio_trans goodM.2.2.2 (hBufR fun e he => hNC e (List.mem_append_left _ he))
        (hStepBuf hLast)

/-- Unresolved combined-NAV ratio from `InsPoolTrace`. -/
theorem ins_unresolved_ratio {cap I0 F0 S0 I1 F1 S1 : Nat} (hS0 : 0 < S0)
    (tr : InsPoolTrace cap (I0, F0, S0, false) (I1, F1, S1, false)) :
    (I0 + F0) * S1 ≤ (I1 + F1) * S0 :=
  (insPoolTrace_nav_nondecreasing hS0 tr).2 rfl

#print axioms prorated_cap_le_live_of_ratio
#print axioms wdPayNat_prorated_bounds
#print axioms wdPayNat_ge_cap_of_ratio
#print axioms compiled_ins_buf_queue_summary
#print axioms ins_unresolved_ratio

end Percolator.Verify.TypedInsDelayedExitMath

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitMath."
