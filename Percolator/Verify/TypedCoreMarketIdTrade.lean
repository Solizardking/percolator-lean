import Percolator.Verify.TypedCoreMarketIdLiq
/-! `Market.marketId` preservation for `tradeCore` (modes 0–3) and `tradeNettedCore` (mode 4). -/
namespace Percolator.Verify.TypedCoreMarketIdTrade
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractTradeWire1 Percolator.Verify.AbstractTradeWire3
open Percolator.Verify.AbstractLiqMode1Base Percolator.Verify.TypedCoreMarketIdKernels
open Percolator.Verify.TypedCoreMarketIdLiq
private theorem hPure {α : Type} {act : SolanaM α} {f : α → SolanaM Unit} {st s' : SvmState}
    (hp : PureM act) (hr : (act >>= f) st = .ok () s') : ∃ a, f a st = .ok () s' := by
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp hr
  exact ⟨a, hp _ _ _ h1 ▸ h2⟩
private theorem hOptOracle {c : Prop} [Decidable c] {m cur : UInt64} {k : Unit → SolanaM Unit}
    {st s' : SvmState} (hr : (if c then checkOracleFresh m cur >>= k else k ()) st = .ok () s') :
    k () st = .ok () s' := by
  split at hr
  · obtain ⟨⟨⟩, hk⟩ := hPure (oracleFresh_pure _ _) hr
    exact hk
  · exact hr

/-- `tradeCore` preserves `Market.marketId` across all modes (0, 1, 2, 3). -/
theorem tradeCore_mid {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) {s s' : SvmState}
    (hSp : StackRoom s 1024) (h : tradeCore d m pL pS args s = .ok () s') :
    StackStep s s' 1024 ∧ KeepsMid m s s' := by
  have vm := qf.pfL.vm
  unfold tradeCore at h
  iterate 8 obtain ⟨_, h⟩ := hPure SvmPeel.PureOp.pureM h
  obtain ⟨curSlot, sClk, hClk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stClk, qClk⟩ := (idk_getClockSlot vm).run (fun _ => hSp.mono (by omega)) hClk
  have hSpClk := stClk.room_after (need := 983) hSp
  obtain ⟨mid, h⟩ := hPure SvmPeel.PureOp.pureM h
  split at h
  · obtain ⟨_, h⟩ := hPure SvmPeel.PureOp.pureM h
    obtain ⟨_, h⟩ := hPure (oracleFresh_pure _ _) h
    obtain ⟨slotL, s1, hA1, h⟩ := (bind_ok_iff ..).mp h
    have hL : slotL.toNat < 8 := (findOrAllocLegSlot_pres qf.pfL _ _ hA1).1
    obtain ⟨st1, q1⟩ := (idk_findOrAlloc qf.pfL mid).run (fun _ => hSpClk.mono (by omega)) hA1
    have hSp1 := st1.room_after (need := 982) hSpClk
    obtain ⟨slotS, s2, hA2, h⟩ := (bind_ok_iff ..).mp h
    have hS : slotS.toNat < 8 := (findOrAllocLegSlot_pres qf.pfS _ _ hA2).1
    obtain ⟨st2, q2⟩ := (idk_findOrAlloc qf.pfS mid).run (fun _ => hSp1.mono (by omega)) hA2
    have hR := IdK.run (Q := KeepsMid m) (k := 981) (hr := fun _ => st2.room_after (need := 981) hSp1) (hok := h) (by
      apply IdK.mono
      · ikunf
        repeat' first
          | with_reducible exact settleAndRefreshLeg_idk qf.pfL hL _ _
          | with_reducible exact settleAndRefreshLeg_idk qf.pfS hS _ _
          | with_reducible exact applyExecSpread_idk qf _ _ _
          | with_reducible exact postAdlRawAdd_idk vm _ _ _
          | with_reducible exact deriveAdl_idk vm _ _
          | with_reducible exact legCloseCap_idk vm _ _ _
          | with_reducible exact computeMarginReq_idk vm _ _ _
          | with_reducible exact creditTradeFee_idk qf _
          | with_reducible exact updatePremiumEwma_idk qf _ _ _ _
          | with_reducible exact creditLegRaw_idk qf.pfL hL _ _ _
          | with_reducible exact creditLegRaw_idk qf.pfS hS _ _ _
          | with_reducible exact idk_requirePortfolioIm vm
          | with_reducible exact idk_mkt_store64 vm (by decide)
          | with_reducible exact idk_disj_s64 vm qf.pfL.vp (spansDisjoint_symm qf.pfL.mp) (by decide)
          | with_reducible exact idk_disj_s64 vm qf.pfS.vp (spansDisjoint_symm qf.pfS.mp) (by decide)
          | ik_step (clMid vm)
      · omega)
    exact ⟨((stClk.trans st1).trans (st2.trans hR.1)).mono (by omega), (qClk.trans q1).trans (q2.trans hR.2)⟩
  · split at h
    · obtain ⟨_, h⟩ := hPure SvmPeel.PureOp.pureM h
      obtain ⟨slotL, h⟩ := hPure (findLegLoop_pureM _ _ _) h
      obtain ⟨slotS, h⟩ := hPure (findLegLoop_pureM _ _ _) h
      obtain ⟨hReq, h⟩ := SvmPeel.bind_require_ok h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq
      have hL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hReq.1
      have hS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hReq.2
      have hR := IdK.run (Q := KeepsMid m) (k := 983) (hr := fun _ => hSpClk) (hok := h) (by
        apply IdK.mono
        · ikunf
          repeat' first
            | with_reducible exact pure_idk_of vm (legRequireMarket_pure _ _ _)
            | with_reducible exact settleAndRefreshLeg_idk qf.pfL hL _ _
            | with_reducible exact settleAndRefreshLeg_idk qf.pfS hS _ _
            | with_reducible exact sideCapAndRed_idk vm _ _ _ _
            | with_reducible exact bilateralReduceCore_idk qf hL hS _ _ _ _ _
            | with_reducible exact applyExecSpread_idk qf.swap _ _ _
            | with_reducible exact idk_requirePortfolioIm vm
            | with_reducible exact idk_freeLeg qf.pfL hL
            | with_reducible exact idk_freeLeg qf.pfS hS
            | ik_step (clMid vm)
        · omega)
      exact ⟨(stClk.trans hR.1).mono (by omega), qClk.trans hR.2⟩
    · split at h
      · obtain ⟨_, h⟩ := hPure SvmPeel.PureOp.pureM h
        have hBody := hOptOracle h
        iterate 3 obtain ⟨_, hBody⟩ := hPure SvmPeel.PureOp.pureM hBody
        obtain ⟨slotSell, hBody⟩ := hPure (findLegLoop_pureM _ _ _) hBody
        obtain ⟨hReq, hBody⟩ := SvmPeel.bind_require_ok hBody
        obtain ⟨_, hBody⟩ := hPure (legRequireMarket_pure _ _ _) hBody
        iterate 2 obtain ⟨_, hBody⟩ := hPure SvmPeel.PureOp.pureM hBody
        obtain ⟨slotBuy, s1, hA, hBody⟩ := (bind_ok_iff ..).mp hBody
        have hSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hReq)
        have hBuy : slotBuy.toNat < 8 := (findOrAllocLegSlot_pres qf.pfS _ _ hA).1
        obtain ⟨st1, q1⟩ := (idk_findOrAlloc qf.pfS mid).run (fun _ => hSpClk.mono (by omega)) hA
        have hR := IdK.run (Q := KeepsMid m) (k := 982) (hr := fun _ => st1.room_after (need := 982) hSpClk)
          (hok := hBody) (by
          apply IdK.mono
          · ikunf
            repeat' first
              | with_reducible exact settleAndRefreshLeg_idk qf.pfL hSell _ _
              | with_reducible exact settleAndRefreshLeg_idk qf.pfS hBuy _ _
              | with_reducible exact sideCapAndRed_idk vm _ _ _ _
              | with_reducible exact legCloseCap_idk vm _ _ _
              | with_reducible exact debitLegRaw_idk qf.pfL hSell _ _
              | with_reducible exact applyExecSpread_idk qf _ _ _
              | with_reducible exact applyExecSpread_idk qf.swap _ _ _
              | with_reducible exact computeMarginReq_idk vm _ _ _
              | with_reducible exact creditTradeFee_idk qf _
              | with_reducible exact updatePremiumEwma_idk qf _ _ _ _
              | with_reducible exact creditLegRaw_idk qf.pfS hBuy _ _ _
              | with_reducible exact idk_requirePortfolioIm vm
              | with_reducible exact idk_freeLeg qf.pfL hSell
              | with_reducible exact idk_disj_s64 vm qf.pfS.vp (spansDisjoint_symm qf.pfS.mp) (by decide)
              | ik_step (clMid vm)
          · omega)
        exact ⟨((stClk.trans st1).trans hR.1).mono (by omega), (qClk.trans q1).trans hR.2⟩
      · cases h

/-- `tradeNettedCore` preserves `Market.marketId` across all netted sub-legs. -/
theorem tradeNettedCore_mid {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) {s s' : SvmState}
    (hSp : StackRoom s 3368) (h : tradeNettedCore d m pL pS args s = .ok () s') :
    KeepsMid m s s' := by
  have vm := qf.pfL.vm
  unfold tradeNettedCore at h
  iterate 7 obtain ⟨_, h⟩ := hPure SvmPeel.PureOp.pureM h
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨st1, q1⟩ := (legCloseCapU64_idk vm _ _).run (fun _ => hSp.mono (by omega)) h1
  have hSp1 := st1.room_after (need := 3360) hSp
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨st2, q2⟩ := (legCloseCapU64_idk vm _ _).run (fun _ => hSp1.mono (by omega)) h2
  have hSp2 := st2.room_after (need := 3352) hSp1
  obtain ⟨subArgs, s3, hAlloc, h⟩ := (bind_ok_iff ..).mp h
  unfold stackAlloc TradeArgs.size at hAlloc
  cases hAlloc
  have hLo := hSp2.1
  have hHi := hSp2.2
  have h40 : ((40 : UInt64) + 7 &&& 18446744073709551608) = 40 := by decide
  have h40n : (40 : UInt64).toNat = 40 := rfl
  let sp3 := s2.stackSp - 40
  have hSub : sp3.toNat = s2.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by omega)
  rw [h40] at h
  have hOff64 {o : UInt64} (ho : o.toNat + 8 ≤ 40) : sp3.toNat + o.toNat + 8 ≤ STACK_MEM_HI.toNat := by omega
  have hOff8 {o : UInt64} (ho : o.toNat + 1 ≤ 40) : sp3.toNat + o.toNat + 1 ≤ STACK_MEM_HI.toNat := by omega
  have hRoom3 : StackRoom { s2 with stackSp := sp3 } 3312 :=
    show 3312 ≤ sp3.toNat ∧ sp3.toNat ≤ STACK_MEM_HI.toNat from ⟨by omega, by omega⟩
  have hTC : IdK (KeepsMid m) 1024 (tradeCore d m pL pS sp3) := by
    unfold IdK
    exact fun _ _ _ hr hok => tradeCore_mid qf (hr (by decide)) hok
  have hTCs : IdK (KeepsMid m) 1024 (tradeCore d m pS pL sp3) := by
    unfold IdK
    exact fun _ _ _ hr hok => tradeCore_mid qf.swap (hr (by decide)) hok
  have hq := (IdK.run (Q := KeepsMid m) (k := 3312) (hr := fun _ => hRoom3) (hok := h) (by
    apply IdK.mono
    · unfold TradeArgs.set_mktKey TradeArgs.set_execPrice TradeArgs.set_freshCtx
        TradeArgs.set_mode TradeArgs.set_allowWideClose TradeArgs.set_qty
      repeat' first
        | with_reducible exact hTC
        | with_reducible exact hTCs
        | with_reducible exact legCloseCapU64_idk vm _ _
        | with_reducible exact idk_of_stack_write64 vm (hOff64 (by decide))
        | with_reducible exact idk_of_stack_write8 vm (hOff8 (by decide))
        | ik_step (clMid vm)
    · omega)).2
  exact (q1.trans q2).trans hq

#print axioms tradeCore_mid
#print axioms tradeNettedCore_mid
end Percolator.Verify.TypedCoreMarketIdTrade
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreMarketIdTrade."
