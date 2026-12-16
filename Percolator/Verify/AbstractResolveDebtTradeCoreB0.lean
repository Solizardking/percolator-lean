import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtTradeCoreA
/-! Split helper for `AbstractResolveDebtTradeOpen` (Issue #158). -/
namespace Percolator.Verify.AbstractResolveDebtTradeCoreB0
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs AbstractTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open AbstractPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtRawDeltaA AbstractResolveDebtRawDelta
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeRulesB
open AbstractResolveDebtTradeRulesC AbstractResolveDebtTradeRulesD
open AbstractResolveDebtTradeRulesE AbstractResolveDebtTradeRulesF
open AbstractResolveDebtTradeCoreA
theorem stackStep_le_trans {s u t : SvmState} {k1 k2 n : Nat}
    (a : StackStep s u k1) (b : StackStep u t k2) (h : k1 + k2 ≤ n) : StackStep s t n :=
  KernelSpecs.stackStep_mono (a.trans b) h

theorem tradeDebtState_swap {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {m pL pS : Ptr}
    {ext : List Leg} {u : Nat} {s : SvmState}
    (h : TradeDebtState pid c mk m pL pS ext u s) : TradeDebtState pid c mk m pS pL ext u s :=
  ⟨mktDebtOk_perm
    (List.Perm.append_right ext (List.perm_append_comm (l₁ := svmPflLegs mk s pL) (l₂ := svmPflLegs mk s pS))) h.1,
   h.2.2, h.2.1⟩

/-- Conditional `TradeDebtStep` composition helper when step 2's preconditions hold under `TradeDebtState`. -/
theorem tradeDebtStep_chain {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {m pL pS : Ptr} {s u t : SvmState}
    (a : TradeDebtStep pid c mk m pL pS s u) (hSp : t.stackSp.toNat ≤ u.stackSp.toNat)
    (b : ∀ ext u0, TradeDebtState pid c mk m pL pS ext u0 s →
      TradeDebtStep pid c mk m pL pS u t) : TradeDebtStep pid c mk m pL pS s t :=
  ⟨Nat.le_trans hSp a.spLe, fun ext u0 hSt => (a.trans (b ext u0 hSt)).step ext u0 hSt⟩

theorem mode0_fee_jp {d m pL pS : Ptr} {qty px markP oiRef fee : UInt64}
    {jp : Unit → SolanaM Unit} {s t : SvmState} (qf : QuadFrame d m pL pS)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (if fee > 0 then do
      let cL ← PortfolioHeader.get_capital pL
      let cS ← PortfolioHeader.get_capital pS
      SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
      PortfolioHeader.set_capital pL (cL - fee)
      PortfolioHeader.set_capital pS (cS - fee)
      let tot ← checkedAdd64 fee fee
      creditTradeFee d m tot
      let r ← updatePremiumEwma m qty px markP oiRef
      jp r
      else jp ()) s = .ok () t) :
    ∃ sMid, StackStep s sMid 0 ∧ MktLegsPres m pL pS s sMid ∧ jp () sMid = .ok () t := by
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · svm_symexec h 3
    obtain ⟨⟨⟩, s1, hCL, h1⟩ := (bind_ok_iff ..).mp h
    obtain ⟨⟨⟩, s2, hCS, h2⟩ := (bind_ok_iff ..).mp h1
    obtain ⟨tot, s3, hAdd, h3⟩ := (bind_ok_iff ..).mp h2
    have hEq3 : s3 = s2 := ((checkedAdd64_ok_iff ..).mp hAdd).2.2.2
    subst hEq3
    obtain ⟨⟨⟩, s4, hFee, h4⟩ := (bind_ok_iff ..).mp h3
    obtain ⟨⟨⟩, sMid, hPrem, hJp⟩ := (bind_ok_iff ..).mp h4
    obtain ⟨st1, p1⟩ := mktLegsPres_of_setCap qf hHi hCL
    obtain ⟨st2, p2⟩ := mktLegsPres_of_setCap qf.swap (Nat.le_trans st1.2 hHi) hCS
    obtain ⟨st3, p3⟩ := mktLegsPres_of_fee qf (Nat.le_trans st2.2 (Nat.le_trans st1.2 hHi)) hFee
    obtain ⟨st4, p4⟩ := mktLegsPres_of_premium qf
      (Nat.le_trans st3.2 (Nat.le_trans st2.2 (Nat.le_trans st1.2 hHi))) hPrem
    exact ⟨sMid, ((st1.trans st2).trans st3).trans st4, ((p1.trans p2.swap).trans p3).trans p4, hJp⟩
  · exact ⟨s, StackStep.refl _ _, MktLegsPres.refl _ _ _ _, h⟩

theorem mode0_tail_stack {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr}
    {slotL slotS qty px freshCtx cur : UInt64} {sSp t : SvmState}
    (qf : QuadFrame d m pL pS) (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8) (room : StackRoom sSp 800)
    (hActL : (Leg.read sSp (legPtrAt pL slotL)).active ≠ 0)
    (hActS : (Leg.read sSp (legPtrAt pS slotS)).active ≠ 0)
    (h : (do
      let oiL ← Market.get_oiLong m
      let oiS ← Market.get_oiShort m
      let rL ← Market.get_rawBasisLong m
      let rS ← Market.get_rawBasisShort m
      let maxOi ← Market.get_maxOi m
      let oiL' ← checkedAdd64 oiL qty
      let oiS' ← checkedAdd64 oiS qty
      SolanaM.require (oiL' <= maxOi && oiS' <= maxOi) PErr.oiLimitExceeded
      let markP ← Market.get_markPrice m
      let maxOi' := if oiL' > oiS' then oiL' else oiS'
      let openNot ← Math.mulDiv64Ceil maxOi' markP POS_SCALE
      SolanaM.require (openNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      let rawAddL ← postAdlRawAddU64 qty oiL rL
      let rawAddS ← postAdlRawAddU64 qty oiS rS
      let rL' ← checkedAdd64 rL rawAddL
      let rS' ← checkedAdd64 rS rawAddS
      SolanaM.require (rL' <= MAX_RAW && rS' <= MAX_RAW && oiL' <= rL' && oiS' <= rS') PErr.oiLimitExceeded
      let adlL' ← deriveAdlU64 oiL' rL'
      let adlS' ← deriveAdlU64 oiS' rS'
      let newRawL ← checkedAdd64 (← Leg.get_rawBasis (legPtrAt pL slotL)) rawAddL
      let newRawS ← checkedAdd64 (← Leg.get_rawBasis (legPtrAt pS slotS)) rawAddS
      SolanaM.require ((← legCloseCap newRawL oiL' rL') > 0 &&
                       (← legCloseCap newRawS oiS' rS') > 0) PErr.invalidParams
      let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
      if fee > 0 then
        let cL ← PortfolioHeader.get_capital pL
        let cS ← PortfolioHeader.get_capital pS
        SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
        PortfolioHeader.set_capital pL (cL - fee)
        PortfolioHeader.set_capital pS (cS - fee)
        creditTradeFee d m (← checkedAdd64 fee fee)
        updatePremiumEwma m qty px markP maxOi'
      Market.set_oiLong m oiL'
      Market.set_oiShort m oiS'
      Market.set_rawBasisLong m rL'
      Market.set_rawBasisShort m rS'
      Market.set_adlLong m adlL'
      Market.set_adlShort m adlS'
      creditLegRaw m pL slotL SIDE_LONG rawAddL cur
      creditLegRaw m pS slotS SIDE_SHORT rawAddS cur
      requirePortfolioIm pL freshCtx cur
      requirePortfolioIm pS freshCtx cur) sSp = .ok () t) :
    StackStep sSp t 800 := by
  have hHi := room.2
  have hLo := room.1
  svm_symexec h 27 using [postAdl_rule, deriveAdl_frame, AbstractKernelInvPfl.closeCap_frame, marginReq_rule]
  have memPre := hframe.to_memStackOr hHi
  have hPresPre : MktLegsPres m pL pS sSp sSp₈ :=
    ⟨mkt_eq_of_memStackOr_avoid qf.pfL memPre (fun _ hf => hf.elim) ▸ mktDebtFieldsEq_refl _,
     legs_eq_of_memStackOr_avoid qf.pfL memPre fun _ hf => hf.elim,
     legs_eq_of_memStackOr_avoid qf.pfS memPre fun _ hf => hf.elim⟩
  obtain ⟨sMid, stFee, hPresFee, h⟩ := mode0_fee_jp qf (Nat.le_trans hframe.spLe hHi) h
  have hPresMid := hPresPre.trans hPresFee
  have hHiMid : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stFee.2 (Nat.le_trans hframe.spLe hHi)
  obtain ⟨sW, h, hSpW, _, hLW, hSW⟩ := mktWrite6_debt qf hHiMid h
  obtain ⟨⟨⟩, sCr1, hCrL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, sCr2, hCrS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, sIm1, hImL, hImS⟩ := (bind_ok_iff ..).mp h
  have hRoomW : StackRoom sW 40 := ⟨by
      have := hstack.1
      have := stFee.1
      rw [hSpW]
      omega,
    by
      rw [hSpW]
      exact hHiMid⟩
  have hPresCrL := creditLegRaw_pres qf.pfL hiL SIDE_LONG rawAddL cur
    (hLW slotL hiL ▸ hPresMid.2.1 slotL hiL ▸ hActL) hRoomW hCrL
  have hStCr1 := hPresCrL.2.2.2.2.2.2.1
  have hRoomCr1 : StackRoom sCr1 40 := ⟨by
      have h1 := hstack.1
      have h2 := stFee.1
      have h3 := hStCr1.1
      rw [hSpW] at h3
      omega,
    Nat.le_trans hStCr1.2 hRoomW.2⟩
  have hActCrS : (Leg.read sCr1 (legPtrAt pS slotS)).active ≠ 0 := by
    have hS1 := legs_eq_of_memStackOr_avoid qf.pfS (hPresCrL.2.2.2.2.2.1.to_memStackOr hRoomW.2)
      (fun x hx hp => hx.elim (fun hm => not_inSpan_of_spansDisjoint qf.pfS.mp hp hm)
        (fun hl => not_inSpan_of_spansDisjoint qf.disjLS hp hl)) slotS hiS
    rw [hS1, hSW slotS hiS, hPresMid.2.2 slotS hiS]
    exact hActS
  have hStCr2 := (creditLegRaw_pres qf.pfS hiS SIDE_SHORT rawAddS cur hActCrS hRoomCr1 hCrS).2.2.2.2.2.2.1
  have hHiCr2 : sCr2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hStCr2.2 hRoomCr1.2
  have hLoCr2 : 640 ≤ sCr2.stackSp.toNat := by
    have h1 := hstack.1
    have h2 := stFee.1
    have h3 := hStCr1.1
    have h4 := hStCr2.1
    rw [hSpW] at h3
    omega
  obtain ⟨stIm1, _⟩ := requireIm_debt_step (pid := pid) (c := c) (mk := mk) qf ⟨by omega, hHiCr2⟩ hImL
  obtain ⟨stIm2, _⟩ := requireIm_debt_step (pid := pid) (c := c) (mk := mk) qf.swap
    ⟨by
      have := stIm1.1
      omega, Nat.le_trans stIm1.2 hHiCr2⟩ hImS
  have stW : StackStep sMid sW 0 := ⟨by
      rw [hSpW]
      exact Nat.sub_le _ _,
    by
      rw [hSpW]
      exact Nat.le_refl _⟩
  exact KernelSpecs.stackStep_mono
    ((((((hstack.trans stFee).trans stW).trans hStCr1).trans hStCr2).trans stIm1).trans stIm2) (by decide)

#print axioms mode0_tail_stack
end Percolator.Verify.AbstractResolveDebtTradeCoreB0
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtTradeCoreB0."
