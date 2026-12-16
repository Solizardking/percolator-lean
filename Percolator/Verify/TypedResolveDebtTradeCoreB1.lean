import Percolator.Verify.TypedResolveDebtTradeCoreB0
import Percolator.Verify.TypedResolveDebtTradeCoreA
/-! Split helper for `TypedResolveDebtTradeCoreB` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtTradeCoreB1
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs TypedTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open TypedPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open TypedResolveFrontedDebt TypedPnlSolvent
open TypedResolveDebtBase TypedResolveDebtKernelsA TypedResolveDebtKernels
open TypedResolveDebtLegOps TypedResolveDebtLegKernels TypedResolveDebtDmp
open TypedResolveDebtRawDeltaA TypedResolveDebtRawDelta
open TypedResolveDebtTradeRules TypedResolveDebtTradeRulesB
open TypedResolveDebtTradeRulesC TypedResolveDebtTradeRulesD
open TypedResolveDebtTradeRulesE TypedResolveDebtTradeRulesF
open TypedResolveDebtTradeCoreA
open Percolator.Verify.TypedResolveDebtTradeCoreB0
export Percolator.Verify.TypedResolveDebtTradeCoreB0 (stackStep_le_trans tradeDebtState_swap tradeDebtStep_chain
  mode0_fee_jp mode0_tail_stack)
theorem mode0_tail_step {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr}
    {slotL slotS qty px freshCtx cur : UInt64} {sSp t : SvmState}
    (qf : QuadFrame d m pL pS) (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (room : StackRoom sSp 800) (hq : 0 < qty.toNat)
    (hActM : (Market.read sSp m).status = STATUS_ACTIVE)
    (hActL : (Leg.read sSp (legPtrAt pL slotL)).active ≠ 0)
    (hMkL : (Leg.read sSp (legPtrAt pL slotL)).market = mk)
    (hSideL : (Leg.read sSp (legPtrAt pL slotL)).side = SIDE_FLAT ∨
      (Leg.read sSp (legPtrAt pL slotL)).side = SIDE_LONG)
    (hActS : (Leg.read sSp (legPtrAt pS slotS)).active ≠ 0)
    (hMkS : (Leg.read sSp (legPtrAt pS slotS)).market = mk)
    (hSideS : (Leg.read sSp (legPtrAt pS slotS)).side = SIDE_FLAT ∨
      (Leg.read sSp (legPtrAt pS slotS)).side = SIDE_SHORT)
    (hSet : ∀ ext u, TradeDebtState pid c mk m pL pS ext u sSp →
      ((Leg.read sSp (legPtrAt pL slotL)).side = SIDE_LONG →
        (Leg.read sSp (legPtrAt pL slotL)).entryK =
          Percolator.Core.Kernels.Specs.kSideOf (Market.read sSp m) SIDE_LONG) ∧
      ((Leg.read sSp (legPtrAt pS slotS)).side = SIDE_SHORT →
        (Leg.read sSp (legPtrAt pS slotS)).entryK =
          Percolator.Core.Kernels.Specs.kSideOf (Market.read sSp m) SIDE_SHORT))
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
    StackStep sSp t 800 ∧ TradeDebtStep pid c mk m pL pS sSp t := by
  have hHi := room.2
  have hLo := room.1
  svm_symexec h 27 using [postAdl_rule, deriveAdl_frame, TypedKernelInvPfl.closeCap_frame, marginReq_rule]
  have hPosL := (postAdlRawAddU64_pos ⟨by
      have := hF₂.spLe
      have := hF₃.spLe
      have := hF₄.spLe
      have := hF₅.spLe
      have := hF₆.spLe
      have := hF₇.spLe
      have := hF₈.spLe
      have := hstack.1
      omega,
    Nat.le_trans hF₁.spLe hHi⟩ hq hpostAdlRawAddU64).1
  have hPosS := (postAdlRawAddU64_pos ⟨by
      have := hF₃.spLe
      have := hF₄.spLe
      have := hF₅.spLe
      have := hF₆.spLe
      have := hF₇.spLe
      have := hF₈.spLe
      have := hstack.1
      omega,
    Nat.le_trans hF₂.spLe (Nat.le_trans hF₁.spLe hHi)⟩ hq hpostAdlRawAddU64_1).1
  have memPre := hframe.to_memStackOr hHi
  have hPresPre : MktLegsPres m pL pS sSp sSp₈ :=
    ⟨mkt_eq_of_memStackOr_avoid qf.pfL memPre (fun _ hf => hf.elim) ▸ mktDebtFieldsEq_refl _,
     legs_eq_of_memStackOr_avoid qf.pfL memPre fun _ hf => hf.elim,
     legs_eq_of_memStackOr_avoid qf.pfS memPre fun _ hf => hf.elim⟩
  obtain ⟨sMid, stFee, hPresFee, h⟩ := mode0_fee_jp qf (Nat.le_trans hframe.spLe hHi) h
  have hPresMid : MktLegsPres m pL pS sSp sMid := hPresPre.trans hPresFee
  have hHiMid : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stFee.2 (Nat.le_trans hframe.spLe hHi)
  obtain ⟨sW, h, hSpW, hMW, hLW, hSW⟩ := mktWrite6_debt qf hHiMid h
  obtain ⟨⟨⟩, sCr1, hCrL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, sCr2, hCrS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, sIm1, hImL, hImS⟩ := (bind_ok_iff ..).mp h
  have hRoomMid : StackRoom sMid 80 := ⟨by
      have := hstack.1
      have := stFee.1
      omega,
    hHiMid⟩
  have hRoomW : StackRoom sW 40 := ⟨by
      have := hRoomMid.1
      rw [hSpW]
      omega,
    by
      rw [hSpW]
      exact hHiMid⟩
  have hPresCrL := creditLegRaw_pres qf.pfL hiL SIDE_LONG rawAddL cur
    (hLW slotL hiL ▸ hPresMid.2.1 slotL hiL ▸ hActL) hRoomW hCrL
  have hStCr1 : StackStep sW sCr1 40 := hPresCrL.2.2.2.2.2.2.1
  have hRoomCr1 : StackRoom sCr1 40 := ⟨by
      have := hRoomMid.1
      have := hStCr1.1
      rw [hSpW] at this
      omega,
    Nat.le_trans hStCr1.2 hRoomW.2⟩
  have hActCrS : (Leg.read sCr1 (legPtrAt pS slotS)).active ≠ 0 := by
    have hS1 := legs_eq_of_memStackOr_avoid qf.pfS (hPresCrL.2.2.2.2.2.1.to_memStackOr hRoomW.2)
      (fun x hx hp => hx.elim (fun hm => not_inSpan_of_spansDisjoint qf.pfS.mp hp hm)
        (fun hl => not_inSpan_of_spansDisjoint qf.disjLS hp hl)) slotS hiS
    rw [hS1, hSW slotS hiS, hPresMid.2.2 slotS hiS]
    exact hActS
  have hStCr2 : StackStep sCr1 sCr2 40 :=
    (creditLegRaw_pres qf.pfS hiS SIDE_SHORT rawAddS cur hActCrS hRoomCr1 hCrS).2.2.2.2.2.2.1
  have hHiCr2 : sCr2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hStCr2.2 hRoomCr1.2
  have hLoCr2 : 640 ≤ sCr2.stackSp.toNat := by
    have h1 := hstack.1
    have h2 := stFee.1
    have h3 := hStCr1.1
    have h4 := hStCr2.1
    rw [hSpW] at h3
    omega
  obtain ⟨stIm1, dIm1⟩ := requireIm_debt_step (pid := pid) (c := c) (mk := mk) qf ⟨by omega, hHiCr2⟩ hImL
  obtain ⟨stIm2, dIm2'⟩ := requireIm_debt_step (pid := pid) (c := c) (mk := mk) qf.swap
    ⟨by
      have := stIm1.1
      omega, Nat.le_trans stIm1.2 hHiCr2⟩ hImS
  have stW : StackStep sMid sW 0 := ⟨by
      rw [hSpW]
      exact Nat.sub_le _ _,
    by
      rw [hSpW]
      exact Nat.le_refl _⟩
  have hStAll : StackStep sSp t 800 :=
    KernelSpecs.stackStep_mono
      ((((((hstack.trans stFee).trans stW).trans hStCr1).trans hStCr2).trans stIm1).trans stIm2) (by decide)
  have dMid := TradeDebtStep.of_pres (pid := pid) (c := c) (mk := mk) hPresMid.1 hPresMid.2.1 hPresMid.2.2
    (Nat.le_trans stFee.2 hstack.2)
  refine ⟨hStAll, tradeDebtStep_chain dMid ((((stW.trans hStCr1).trans hStCr2).trans stIm1).trans stIm2).2
    fun ext u0 hSt0 => ?_⟩
  have hSet0 := hSet ext u0 hSt0
  have hCommit := mode0_commit_debt (pid := pid) (c := c) (mk := mk) qf hiL hiS hRoomMid
    (hPresMid.1.2.2.2.2.1.trans hActM)
    (by
      rw [hPresMid.1.1.2.2.2.2.2.1]
      rfl)
    (by
      rw [hPresMid.1.1.2.2.2.2.2.2.1]
      rfl)
    (by
      rw [hPresMid.1.1.2.2.2.2.2.2.2.1]
      exact u64_add_toNat_noWrap hadd_2)
    (by
      rw [hPresMid.1.1.2.2.2.2.2.2.2.2]
      exact u64_add_toNat_noWrap hadd_3)
    (UInt64.le_iff_toNat_le.mp hreq_2.1.2) (UInt64.le_iff_toNat_le.mp hreq_2.2) hPosL hPosS
    (hPresMid.2.1 slotL hiL ▸ hActL) (hPresMid.2.1 slotL hiL ▸ hMkL) (hPresMid.2.1 slotL hiL ▸ hSideL)
    (fun hSL => by
      rw [hPresMid.2.1 slotL hiL] at hSL ⊢
      have hK := hSet0.1 hSL
      simpa only [Percolator.Core.Kernels.Specs.kSideOf, beq_self_eq_true, ↓reduceIte,
        hPresMid.1.1.2.2.2.1] using hK)
    (hPresMid.2.2 slotS hiS ▸ hActS) (hPresMid.2.2 slotS hiS ▸ hMkS) (hPresMid.2.2 slotS hiS ▸ hSideS)
    (fun hSS => by
      rw [hPresMid.2.2 slotS hiS] at hSS ⊢
      have hK := hSet0.2 hSS
      simpa only [Percolator.Core.Kernels.Specs.kSideOf, show (SIDE_SHORT == SIDE_LONG) = false by decide,
        Bool.false_eq_true, ↓reduceIte, hPresMid.1.1.2.2.2.2.1] using hK)
    hMW hSpW hLW hSW hCrL hCrS
  exact hCommit.2.trans (dIm1.trans dIm2'.swap)
#print axioms mode0_tail_step
end Percolator.Verify.TypedResolveDebtTradeCoreB1
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtTradeCoreB1."
