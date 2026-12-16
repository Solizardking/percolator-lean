import Percolator.Verify.TypedResolveDebtTradeCoreC
/-! Split helper for `TypedResolveDebtTradeCoreD` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtTradeCoreD0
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
open TypedResolveDebtTradeCoreA TypedResolveDebtTradeCoreB TypedResolveDebtTradeCoreC
theorem mode23_oracle_jp {m : Ptr} {st : UInt8} {cur : UInt64} {jp : Unit → SolanaM Unit}
    {s t : SvmState} (_room : StackRoom s 8)
    (h : (if (st == STATUS_ACTIVE) = true then checkOracleFresh m cur >>= jp else jp ()) s = .ok () t) :
    ∃ sOr, SymExec.SymFrame (fun _ => False) s sOr ∧ StackStep s sOr 8 ∧ jp () sOr = .ok () t := by
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨s, SymExec.SymFrame.refl _ _, KernelSpecs.stackStep_mono (StackStep.refl s 0) (by decide), oracle_rule h⟩
  · exact ⟨s, SymExec.SymFrame.refl _ _, KernelSpecs.stackStep_mono (StackStep.refl s 0) (by decide), h⟩

theorem mode23_dust_jp {rSell' oiSide rMktSide : UInt64} {jp : Unit → SolanaM Unit}
    {s t : SvmState} (room : StackRoom s 16)
    (h : (if rSell' > 0 then do
      let __do_lift ← legCloseCap rSell' oiSide rMktSide
      let __r ← SolanaM.require (decide (__do_lift > 0)) PErr.invalidParams
      jp __r
      else jp ()) s = .ok () t) :
    ∃ sD, SymExec.SymFrame (fun _ => False) s sD ∧ StackStep s sD 16 ∧ jp () sD = .ok () t := by
  have hHi := room.2
  have hLo := room.1
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · svm_symexec h 2 using [TypedKernelInvPfl.closeCap_frame]
    exact ⟨s₁, hframe, KernelSpecs.stackStep_mono hstack (by omega), h⟩
  · exact ⟨s, SymExec.SymFrame.refl _ _, KernelSpecs.stackStep_mono (StackStep.refl s 0) (by decide), h⟩

theorem mode23_fee_jp {d m pL pS : Ptr} {qty px markP oiSide fee : UInt64}
    {jp : Unit → SolanaM Unit} {s t : SvmState} (qf : QuadFrame d m pL pS)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (if fee > 0 then do
      let cBuy ← PortfolioHeader.get_capital pS
      SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
      PortfolioHeader.set_capital pS (cBuy - fee)
      creditTradeFee d m fee
      let __r ← updatePremiumEwma m qty px markP oiSide
      jp __r
      else jp ()) s = .ok () t) :
    ∃ s2, StackStep s s2 0 ∧ MktLegsPres m pL pS s s2 ∧ jp () s2 = .ok () t := by
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · svm_symexec h 2
    obtain ⟨⟨⟩, s1, hCS, h1⟩ := (bind_ok_iff ..).mp h
    obtain ⟨⟨⟩, s2, hFee, h2⟩ := (bind_ok_iff ..).mp h1
    obtain ⟨⟨⟩, s3, hPrem, hJp⟩ := (bind_ok_iff ..).mp h2
    obtain ⟨st1, p1⟩ := mktLegsPres_of_setCap qf.swap hHi hCS
    obtain ⟨st2, p2⟩ := mktLegsPres_of_fee qf (Nat.le_trans st1.2 hHi) hFee
    obtain ⟨st3, p3⟩ := mktLegsPres_of_premium qf (Nat.le_trans st2.2 (Nat.le_trans st1.2 hHi)) hPrem
    exact ⟨s3, (st1.trans st2).trans st3, (p1.swap.trans p2).trans p3, hJp⟩
  · exact ⟨s, StackStep.refl s 0, MktLegsPres.refl _ _ _ _, h⟩

theorem mode23_spread_jp {d m pL pS : Ptr} {mode : UInt8} {qty px : UInt64}
    {jp : Unit → SolanaM Unit} {s t : SvmState} (qf : QuadFrame d m pL pS) (room : StackRoom s 16)
    (h : (if (mode == 2) = true then applyExecSpread m pS pL qty px >>= jp
      else applyExecSpread m pL pS qty px >>= jp) s = .ok () t) :
    ∃ sSp, StackStep s sSp 16 ∧ MktLegsPres m pL pS s sSp ∧ jp () sSp = .ok () t := by
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨⟨⟩, sSp, hSpr, hJp⟩ := (bind_ok_iff ..).mp h
    obtain ⟨st, pr⟩ := mktLegsPres_of_spread qf.swap room hSpr
    exact ⟨sSp, st, pr.swap, hJp⟩
  · obtain ⟨⟨⟩, sSp, hSpr, hJp⟩ := (bind_ok_iff ..).mp h
    obtain ⟨st, pr⟩ := mktLegsPres_of_spread qf room hSpr
    exact ⟨sSp, st, pr, hJp⟩

theorem mode23_seller_im_jp {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr}
    {mode : UInt8} {px markP freshCtx cur : UInt64} {jp : Unit → SolanaM Unit} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 320)
    (h : (if (px != 0 && px != markP) = true then
      have sellerPaid := (mode == 2 && decide (px < markP)) || (mode == 3 && decide (px > markP))
      if sellerPaid = true then requirePortfolioIm pL freshCtx cur >>= jp else jp ()
      else jp ()) s = .ok () t) :
    ∃ sMid, StackStep s sMid 320 ∧ MktLegsPres m pL pS s sMid ∧
      TradeDebtStep pid c mk m pL pS s sMid ∧ jp () sMid = .ok () t := by
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨⟨⟩, sMid, hIm, hJp⟩ := (bind_ok_iff ..).mp h
      obtain ⟨st, dIm⟩ := requireIm_debt_step (pid := pid) (c := c) (mk := mk) qf room hIm
      obtain ⟨mem, _⟩ := AbstractLiqMode1Base.requirePortfolioIm_stack pL freshCtx cur room hIm
      exact ⟨sMid, st,
        ⟨mkt_eq_of_memStackOr_avoid qf.pfL mem (fun _ hf => hf.elim) ▸ mktDebtFieldsEq_refl _,
         legs_eq_of_memStackOr_avoid qf.pfL mem fun _ hf => hf.elim,
         legs_eq_of_memStackOr_avoid qf.pfS mem fun _ hf => hf.elim⟩,
        dIm, hJp⟩
    · exact ⟨s, KernelSpecs.stackStep_mono (StackStep.refl s 0) (by decide),
        MktLegsPres.refl _ _ _ _, TradeDebtStep.refl _ _ _ _ _ _ _, h⟩
  · exact ⟨s, KernelSpecs.stackStep_mono (StackStep.refl s 0) (by decide),
      MktLegsPres.refl _ _ _ _, TradeDebtStep.refl _ _ _ _ _ _ _, h⟩

theorem mode23_tail_stack {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr}
    {mode : UInt8} {slotSell slotBuy qty px oiSide rawXfer freshCtx cur : UInt64} {sD t : SvmState}
    (qf : QuadFrame d m pL pS) (hiSell : slotSell.toNat < 8) (hiBuy : slotBuy.toNat < 8)
    (room : StackRoom sD 752)
    (hActSell : (Leg.read sD (legPtrAt pL slotSell)).active ≠ 0)
    (hActBuy : (Leg.read sD (legPtrAt pS slotBuy)).active ≠ 0)
    (h : (do
      debitLegRaw m pL slotSell rawXfer cur
      if mode == 2 then applyExecSpread m pS pL qty px else applyExecSpread m pL pS qty px
      let markP ← Market.get_markPrice m
      let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
      if fee > 0 then
        let cBuy ← PortfolioHeader.get_capital pS
        SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        PortfolioHeader.set_capital pS (cBuy - fee)
        creditTradeFee d m fee
        updatePremiumEwma m qty px markP oiSide
      creditLegRaw m pS slotBuy (if mode == 2 then SIDE_LONG else SIDE_SHORT) rawXfer cur
      requirePortfolioIm pS freshCtx cur
      if px != 0 && px != markP then
        let sellerPaid := (mode == 2 && px < markP) || (mode == 3 && px > markP)
        if sellerPaid then requirePortfolioIm pL freshCtx cur
      freeLegIfEmpty pL slotSell) sD = .ok () t) :
    StackStep sD t 752 := by
  have hHi := room.2
  have hLo := room.1
  obtain ⟨⟨⟩, s1, hDb, h⟩ := (bind_ok_iff ..).mp h
  have hPresDb := debitLegRaw_pres qf.pfL hiSell rawXfer cur hActSell ⟨by omega, hHi⟩ hDb
  have stDb := hPresDb.2.2.2.2.2.2.1
  have hHi1 : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stDb.2 hHi
  obtain ⟨sSp, stSp, hPresSp, h⟩ := mode23_spread_jp qf ⟨by
      have := stDb.1
      omega, hHi1⟩ h
  have hHiSp : sSp.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stSp.2 hHi1
  have hLoSp : 16 ≤ sSp.stackSp.toNat := by
    have := stDb.1
    have := stSp.1
    omega
  svm_symexec h 3 using [marginReq_rule]
  have hHiM : sSp₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hstack.2 hHiSp
  obtain ⟨s2, stFee, hPresFee, h⟩ := mode23_fee_jp qf hHiM h
  obtain ⟨⟨⟩, s3, hCr, h⟩ := (bind_ok_iff ..).mp h
  have hS1 : Leg.read s1 (legPtrAt pS slotBuy) = Leg.read sD (legPtrAt pS slotBuy) :=
    legs_eq_of_memStackOr_avoid qf.pfS (hPresDb.2.2.2.2.2.1.to_memStackOr hHi)
      (fun x hx hp => hx.elim (fun hm => not_inSpan_of_spansDisjoint qf.pfS.mp hp hm)
        (fun hl => not_inSpan_of_spansDisjoint qf.disjLS hp hl)) slotBuy hiBuy
  have hS2 : Leg.read s2 (legPtrAt pS slotBuy) = Leg.read sD (legPtrAt pS slotBuy) := by
    rw [hPresFee.2.2 slotBuy hiBuy,
      legs_eq_of_memStackOr_avoid qf.pfS (hframe.to_memStackOr hHiSp) (fun _ hf => hf.elim) slotBuy hiBuy,
      hPresSp.2.2 slotBuy hiBuy, hS1]
  have hRoom2 : StackRoom s2 40 := ⟨by
      have := stDb.1
      have := stSp.1
      have := hstack.1
      have := stFee.1
      omega,
    Nat.le_trans stFee.2 hHiM⟩
  have hPresCr := creditLegRaw_pres qf.pfS hiBuy (if mode == 2 then SIDE_LONG else SIDE_SHORT) rawXfer cur
    (hS2 ▸ hActBuy) hRoom2 hCr
  have stCr := hPresCr.2.2.2.2.2.2.1
  obtain ⟨⟨⟩, sIm1, hImBuy, h⟩ := (bind_ok_iff ..).mp h
  have hHi3 : s3.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stCr.2 hRoom2.2
  obtain ⟨stIm1, _⟩ := requireIm_debt_step (pid := pid) (c := c) (mk := mk) qf.swap
    ⟨by
      have := stDb.1
      have := stSp.1
      have := hstack.1
      have := stFee.1
      have := stCr.1
      omega, hHi3⟩ hImBuy
  obtain ⟨sIm2, stIm2, _, _, hFr⟩ := mode23_seller_im_jp (pid := pid) (c := c) (mk := mk) qf
    ⟨by
      have := stDb.1
      have := stSp.1
      have := hstack.1
      have := stFee.1
      have := stCr.1
      have := stIm1.1
      omega, Nat.le_trans stIm1.2 hHi3⟩ h
  have stFr := (TypedPoolBucketTradeRules.free_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true)
    qf hiSell hFr).1
  exact KernelSpecs.stackStep_mono
    (((((((stDb.trans stSp).trans hstack).trans stFee).trans stCr).trans stIm1).trans stIm2).trans stFr)
    (by decide)

theorem mode23_tail_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr}
    {mode : UInt8} {slotSell slotBuy qty px oiSide rawXfer freshCtx cur : UInt64} {sD t : SvmState}
    (qf : QuadFrame d m pL pS) (hiSell : slotSell.toNat < 8) (hiBuy : slotBuy.toNat < 8)
    (room : StackRoom sD 752)
    (hPos : 0 < rawXfer.toNat) (hLeSell : rawXfer.toNat ≤ (Leg.read sD (legPtrAt pL slotSell)).rawBasis.toNat)
    (hActSell : (Leg.read sD (legPtrAt pL slotSell)).active ≠ 0)
    (hMkSell : (Leg.read sD (legPtrAt pL slotSell)).market = mk)
    (hSideSell : (Leg.read sD (legPtrAt pL slotSell)).side = if mode == 2 then SIDE_LONG else SIDE_SHORT)
    (hSetSell : (Leg.read sD (legPtrAt pL slotSell)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read sD m) (if mode == 2 then SIDE_LONG else SIDE_SHORT))
    (hActBuy : (Leg.read sD (legPtrAt pS slotBuy)).active ≠ 0)
    (hMkBuy : (Leg.read sD (legPtrAt pS slotBuy)).market = mk)
    (hSideBuy : (Leg.read sD (legPtrAt pS slotBuy)).side = SIDE_FLAT ∨
      (Leg.read sD (legPtrAt pS slotBuy)).side = if mode == 2 then SIDE_LONG else SIDE_SHORT)
    (hSetBuy : (Leg.read sD (legPtrAt pS slotBuy)).side = (if mode == 2 then SIDE_LONG else SIDE_SHORT) →
      (Leg.read sD (legPtrAt pS slotBuy)).entryK =
        Percolator.Core.Kernels.Specs.kSideOf (Market.read sD m) (if mode == 2 then SIDE_LONG else SIDE_SHORT))
    (h : (do
      debitLegRaw m pL slotSell rawXfer cur
      if mode == 2 then applyExecSpread m pS pL qty px else applyExecSpread m pL pS qty px
      let markP ← Market.get_markPrice m
      let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
      if fee > 0 then
        let cBuy ← PortfolioHeader.get_capital pS
        SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        PortfolioHeader.set_capital pS (cBuy - fee)
        creditTradeFee d m fee
        updatePremiumEwma m qty px markP oiSide
      creditLegRaw m pS slotBuy (if mode == 2 then SIDE_LONG else SIDE_SHORT) rawXfer cur
      requirePortfolioIm pS freshCtx cur
      if px != 0 && px != markP then
        let sellerPaid := (mode == 2 && px < markP) || (mode == 3 && px > markP)
        if sellerPaid then requirePortfolioIm pL freshCtx cur
      freeLegIfEmpty pL slotSell) sD = .ok () t) :
    TradeDebtStep pid c mk m pL pS sD t := by
  have hHi := room.2
  have hLo := room.1
  obtain ⟨⟨⟩, s1, hDb, h⟩ := (bind_ok_iff ..).mp h
  have hPresDb := debitLegRaw_pres qf.pfL hiSell rawXfer cur hActSell ⟨by omega, hHi⟩ hDb
  have hDbDebt := debitLegRaw_debt qf.pfL hiSell rawXfer cur ⟨by omega, hHi⟩ hLeSell hDb
  have stDb := hPresDb.2.2.2.2.2.2.1
  have hHi1 : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stDb.2 hHi
  obtain ⟨sSp, stSp, hPresSp, h⟩ := mode23_spread_jp qf ⟨by
      have := stDb.1
      omega, hHi1⟩ h
  have hHiSp : sSp.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stSp.2 hHi1
  have hLoSp : 16 ≤ sSp.stackSp.toNat := by
    have := stDb.1
    have := stSp.1
    omega
  svm_symexec h 3 using [marginReq_rule]
  have memMr := hframe.to_memStackOr hHiSp
  have hPresMr : MktLegsPres m pL pS sSp sSp₁ :=
    ⟨mkt_eq_of_memStackOr_avoid qf.pfL memMr (fun _ hf => hf.elim) ▸ mktDebtFieldsEq_refl _,
     legs_eq_of_memStackOr_avoid qf.pfL memMr fun _ hf => hf.elim,
     legs_eq_of_memStackOr_avoid qf.pfS memMr fun _ hf => hf.elim⟩
  have hHiM : sSp₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hstack.2 hHiSp
  obtain ⟨s2, stFee, hPresFee, h⟩ := mode23_fee_jp qf hHiM h
  obtain ⟨⟨⟩, s3, hCr, h⟩ := (bind_ok_iff ..).mp h
  have hMidSt : StackStep s1 s2 32 := KernelSpecs.stackStep_mono ((stSp.trans hstack).trans stFee) (by decide)
  have hMidPres : MktLegsPres m pL pS s1 s2 := (hPresSp.trans hPresMr).trans hPresFee
  have hTS : (if mode == 2 then SIDE_LONG else SIDE_SHORT) = SIDE_LONG ∨
      (if mode == 2 then SIDE_LONG else SIDE_SHORT) = SIDE_SHORT := by
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨stH, dH⟩ := handoff_commit_debt (pid := pid) (c := c) (mk := mk) qf hiSell hiBuy
    ⟨by omega, hHi⟩ hTS hPos hLeSell hActSell hMkSell hSideSell hSetSell
    hActBuy hMkBuy hSideBuy hSetBuy hDb hMidSt hMidPres hCr
  have hS1 : Leg.read s1 (legPtrAt pS slotBuy) = Leg.read sD (legPtrAt pS slotBuy) :=
    legs_eq_of_memStackOr_avoid qf.pfS (hPresDb.2.2.2.2.2.1.to_memStackOr hHi)
      (fun x hx hp => hx.elim (fun hm => not_inSpan_of_spansDisjoint qf.pfS.mp hp hm)
        (fun hl => not_inSpan_of_spansDisjoint qf.disjLS hp hl)) slotBuy hiBuy
  have hRoom2 : StackRoom s2 40 := ⟨by
      have := stDb.1
      have := hMidSt.1
      omega,
    Nat.le_trans hMidSt.2 hHi1⟩
  have hPresCr := creditLegRaw_pres qf.pfS hiBuy (if mode == 2 then SIDE_LONG else SIDE_SHORT) rawXfer cur
    (hMidPres.2.2 slotBuy hiBuy ▸ hS1 ▸ hActBuy) hRoom2 hCr
  have hMkSell_3 : (Leg.read s3 (legPtrAt pL slotSell)).market = mk := by
    have hL23 := legs_eq_of_memStackOr_avoid qf.pfL (hPresCr.2.2.2.2.2.1.to_memStackOr hRoom2.2)
      (fun x hx hp => hx.elim (fun hm => not_inSpan_of_spansDisjoint qf.pfL.mp hp hm)
        (fun hs => not_inSpan_of_spansDisjoint qf.disjLS hs hp)) slotSell hiSell
    rw [hL23, hMidPres.2.1 slotSell hiSell, hDbDebt.2.2.1]
    exact hMkSell
  obtain ⟨⟨⟩, sIm1, hImBuy, h⟩ := (bind_ok_iff ..).mp h
  have hHi3 : s3.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stH.2 hHi
  have hRoom3 : StackRoom s3 320 := ⟨by
      have := stH.1
      omega, hHi3⟩
  obtain ⟨stIm1, dIm1'⟩ := requireIm_debt_step (pid := pid) (c := c) (mk := mk) qf.swap hRoom3 hImBuy
  obtain ⟨memIm1, _⟩ := AbstractLiqMode1Base.requirePortfolioIm_stack pS freshCtx cur hRoom3 hImBuy
  obtain ⟨sIm2, stIm2, hPresIm2, dIm2, hFr⟩ := mode23_seller_im_jp (pid := pid) (c := c) (mk := mk) qf
    ⟨by
      have := stH.1
      have := stIm1.1
      omega, Nat.le_trans stIm1.2 hHi3⟩ h
  have hMkSell_Im2 : (Leg.read sIm2 (legPtrAt pL slotSell)).market = mk := by
    rw [hPresIm2.2.1 slotSell hiSell,
      legs_eq_of_memStackOr_avoid qf.pfL memIm1 (fun _ hf => hf.elim) slotSell hiSell]
    exact hMkSell_3
  obtain ⟨_, dFr⟩ := free_debt_step (pid := pid) (c := c) (mk := mk) qf hiSell (Or.inr hMkSell_Im2) hFr
  exact ((dH.trans dIm1'.swap).trans dIm2).trans dFr

#print axioms mode23_tail_debt
end Percolator.Verify.TypedResolveDebtTradeCoreD0
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtTradeCoreD0."
