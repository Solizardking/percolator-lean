import Percolator.Verify.TypedOp23LpGrowStep

/-!
Fee + `creditTradeFee` + `updatePremiumEwma` step helper for `tradeCore` hand-off modes (`2/3`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowFee

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlTradeStep
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownLosingLeg
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractLiqMode1ExistsA (foreign_leg hdr_pfl)
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledStep
open Percolator.Verify.TypedOp23LpGrowModel Percolator.Verify.TypedOp23LpGrowPrims
open Percolator.Verify.TypedOp23LpGrowHyps Percolator.Verify.TypedOp23LpGrowInv
open Percolator.Verify.TypedOp23LpGrowStep

private theorem writeU64_below {base off v : UInt64} {sz : UInt64} {s : SvmState} {W : Ptr → Prop}
    (hV : SpanValid base sz) (hOff : off.toNat + 8 ≤ sz.toNat)
    (hSub : ∀ x, inSpan base sz x → W x) :
    Below s (s.writeU64 (base + off) v) W := by
  refine ⟨fun x hx => ?_, Nat.le_refl _⟩
  have hv := hV.2
  have hno : base.toNat + off.toNat < 2 ^ 64 := by omega
  have ha := u64_add_toNat_noWrap hno
  have hOut : x.toNat < (base + off).toNat ∨ (base + off).toNat + 8 ≤ x.toNat :=
    Classical.byContradiction fun hIn => hx (Or.inr (hSub x ⟨by omega, by omega⟩))
  exact LeanSVM.CPI.mem_writeU64_outside_nat s (base + off) x v (by omega) hOut

private theorem creditTradeFee_below {d m pSell pBuy : Ptr} (qf : QuadFrame d m pSell pBuy)
    {fee : UInt64} {s t : SvmState} (h : creditTradeFee d m fee s = .ok () t) :
    Below s t (QuadWall d m pSell pBuy) := by
  unfold creditTradeFee at h
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, h3, h4⟩ := (bind_ok_iff ..).mp h
  cases h4
  have e1 := ((subU64At_ok_iff ..).mp h1).2.2.2
  have e2 := ((addU64AtErr_ok_iff ..).mp h2).2.2.2
  have e3 := ((addU64AtErr_ok_iff ..).mp h3).2.2.2
  have b1 : Below s s1 (QuadWall d m pSell pBuy) :=
    e1 ▸ writeU64_below qf.pfL.vd (by decide) (fun _ hx => Or.inl hx)
  have b2 : Below s1 s2 (QuadWall d m pSell pBuy) :=
    e2 ▸ writeU64_below qf.pfL.vm (by decide) (fun _ hx => Or.inr (Or.inl hx))
  have b3 : Below s2 t (QuadWall d m pSell pBuy) :=
    e3 ▸ writeU64_below qf.pfL.vd (by decide) (fun _ hx => Or.inl hx)
  exact (b1.trans b2).trans b3

private theorem updatePremiumEwma_below {d m pSell pBuy : Ptr} (qf : QuadFrame d m pSell pBuy)
    {qty px markP oiRef : UInt64} {s t : SvmState}
    (h : updatePremiumEwma m qty px markP oiRef s = .ok () t) :
    Below s t (QuadWall d m pSell pBuy) := by
  unfold updatePremiumEwma at h
  by_cases h1 : (px == 0 || markP == 0 || oiRef == 0) = true
  · simp only [h1, ↓reduceIte] at h
    cases h
    exact ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨cfg, s1, hCfg, hNext⟩ := (bind_ok_iff ..).mp h
    have hs1 : s1 = s := ((loadU64_ok_iff ..).mp hCfg).2
    subst hs1
    by_cases h2 : (cfg == 0) = true
    · rw [ite_eq_left h2] at hNext
      cases hNext
      exact ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩
    · rw [ite_eq_right h2] at hNext
      obtain ⟨_, _, hA, hNext⟩ := (bind_ok_iff ..).mp hNext
      cases hA
      obtain ⟨_, _, hB, hSet⟩ := (bind_ok_iff ..).mp hNext
      cases hB
      have eSet : t = s1.writeU64 (m + Market.premiumEwmaOff) _ := (storeU64_ok_iff ..).mp hSet
      exact eSet ▸ writeU64_below qf.pfL.vm (by decide) (fun _ hx => Or.inr (Or.inl hx))

theorem fee_step_exists {kind : LpStartKind} {reqMode : UInt8} {d m pSell pBuy args : Ptr}
    (qf : QuadFrame d m pSell pBuy) {s s5a : SvmState}
    (H : LpGrowMode23Hyps kind reqMode d m pSell pBuy args s)
    (c5aS : Ctx s5a s5a d m pSell (legPtrAt pSell H.slotSell)
      (lpSettleD kind (settleFullD H.D H.M H.HSell H.LSell) (settleFullM H.M H.HSell H.LSell)
        H.HBuy (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey)))
      (hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) reqMode H.qty)
      (hoPostHdrSell kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) reqMode H.qty
        H.execPrice s.slot)
      (reducedLegAdl (settleFullH H.M H.HSell H.LSell) (settleFullL H.M H.HSell H.LSell s.slot)
        (hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) reqMode H.qty)
        (hoRawXfer H.M H.LSell reqMode H.qty) s.slot))
    (c5aB : Ctx s5a s5a d m pBuy (legPtrAt pBuy H.slotBuy)
      (lpSettleD kind (settleFullD H.D H.M H.HSell H.LSell) (settleFullM H.M H.HSell H.LSell)
        H.HBuy (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey)))
      (hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) reqMode H.qty)
      (hoSpreadBuyH (lpSettleH kind (settleFullM H.M H.HSell H.LSell) H.HBuy
        (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey)))
        reqMode H.qty H.execPrice H.M.markPrice)
      (lpSettleL kind (settleFullM H.M H.HSell H.LSell) H.HBuy
        (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey)) s.slot)) :
    let mk := readPubkey s H.mktKey
    let fee := hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps
    ∃ s5b, (if fee > 0 then do
        let cBuy ← PortfolioHeader.get_capital pBuy
        SolanaM.require (cBuy ≥ fee) PErr.insufficientFunds
        PortfolioHeader.set_capital pBuy (cBuy - fee)
        creditTradeFee d m fee
        updatePremiumEwma m H.qty H.execPrice H.M.markPrice (hoOiSide H.M reqMode)
      else pure ()) s5a = .ok () s5b ∧
      s5b.stackSp = s5a.stackSp ∧
      MemStackOr s5a s5b (QuadWall d m pSell pBuy) ∧
      Below s5a s5b (QuadWall d m pSell pBuy) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read s5b (legPtrAt pSell j) = Leg.read s5a (legPtrAt pSell j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotBuy →
        Leg.read s5b (legPtrAt pBuy j) = Leg.read s5a (legPtrAt pBuy j)) ∧
      Ctx s5b s5b d m pSell (legPtrAt pSell H.slotSell)
        (hoPostDex kind H.D H.M H.HSell H.HBuy H.LSell H.LBuy mk H.qty)
        (hoPostMktPreCred kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty H.execPrice)
        (hoPostHdrSell kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty H.execPrice s.slot)
        (reducedLegAdl (settleFullH H.M H.HSell H.LSell) (settleFullL H.M H.HSell H.LSell s.slot)
          (hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty)
          (hoRawXfer H.M H.LSell reqMode H.qty) s.slot) ∧
      Ctx s5b s5b d m pBuy (legPtrAt pBuy H.slotBuy)
        (hoPostDex kind H.D H.M H.HSell H.HBuy H.LSell H.LBuy mk H.qty)
        (hoPostMktPreCred kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty H.execPrice)
        (hoPostHdrBuyPreCred kind H.M H.HSell H.HBuy H.LSell H.LBuy mk reqMode H.qty H.execPrice)
        (lpSettleL kind (settleFullM H.M H.HSell H.LSell) H.HBuy
          (lpAfterAlloc kind H.LBuy H.M.marketId mk) s.slot) := by
  dsimp only
  have fB := qf.pfS.leg H.hiBuy
  by_cases hF : hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps > 0
  · obtain ⟨hCapB, hCapD, hRewM, hRewD⟩ := H.feeOk hF
    obtain ⟨s1, hSetC, sp1, c1, b1⟩ : ∃ s1, PortfolioHeader.set_capital pBuy
        ((hoSpreadBuyH (lpSettleH kind (settleFullM H.M H.HSell H.LSell) H.HBuy
          (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey)))
          reqMode H.qty H.execPrice H.M.markPrice).capital -
            hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps) s5a = .ok () s1 ∧
        s1.stackSp = s5a.stackSp ∧
        Ctx s5a s1 d m pBuy (legPtrAt pBuy H.slotBuy) _ _ _ _ ∧
        Below s5a s1 (QuadWall d m pSell pBuy) := by
      obtain ⟨rd, w⟩ := PortfolioHeader.read_after_set_capital pBuy _ s5a _ fB.vp rfl
      exact ⟨_, rfl, rfl, c5aB.wH fB (by decide) (by decide) (c5aB.rh ▸ rd) w,
        writeU64_below fB.vp (by decide) (fun _ hx => Or.inr (Or.inr (Or.inr (hdr_pfl hx))))⟩
    obtain ⟨s2, hCr, sp2, c2⟩ :=
      creditTradeFee_exists fB c1 (hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps) hCapD hRewM hRewD
    obtain ⟨s5b, hEw, sp3, c3⟩ :=
      updatePremiumEwma_exists fB c2 H.qty H.execPrice H.M.markPrice (hoOiSide H.M reqMode)
    have hSp : s5b.stackSp = s5a.stackSp := sp3.trans (sp2.trans sp1)
    have hWop := op17_wall_of_ctx fB c3
    have hW := MemStackOr.weaken (fun _ => op17_to_quadS qf H.hiBuy) hWop
    have hB := (b1.trans (creditTradeFee_below qf hCr)).trans (updatePremiumEwma_below qf hEw)
    have c3S := quad_transport_other_pfl qf.swap H.hiSell H.hiBuy c3 c5aS
    have hRun : (if hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps > 0 then do
        let cBuy ← PortfolioHeader.get_capital pBuy
        SolanaM.require (cBuy ≥ hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps) PErr.insufficientFunds
        PortfolioHeader.set_capital pBuy (cBuy - hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps)
        creditTradeFee d m (hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps)
        updatePremiumEwma m H.qty H.execPrice H.M.markPrice (hoOiSide H.M reqMode)
      else pure ()) s5a = .ok () s5b := by
      simp only [hF, ↓reduceIte]
      exact bind_step (fieldRun PortfolioHeader.capital c5aB.rh)
        (bind_step (guard (decide_eq_true (UInt64.le_iff_toNat_le.mpr hCapB)))
          (bind_step hSetC (bind_step hCr hEw)))
    have hDx : hoPostDex kind H.D H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) H.qty =
        { lpSettleD kind (settleFullD H.D H.M H.HSell H.LSell) (settleFullM H.M H.HSell H.LSell)
            H.HBuy (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey)) with
          totalCapital := (lpSettleD kind (settleFullD H.D H.M H.HSell H.LSell)
            (settleFullM H.M H.HSell H.LSell) H.HBuy
            (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey))).totalCapital -
              hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps,
          totalRewards := (lpSettleD kind (settleFullD H.D H.M H.HSell H.LSell)
            (settleFullM H.M H.HSell H.LSell) H.HBuy
            (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey))).totalRewards +
              hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps } := by
      unfold hoPostDex hoFeeDex
      simp only [hF, ↓reduceIte]
    have hMk : hoPostMktPreCred kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey)
        reqMode H.qty H.execPrice =
        hoUpdateEwmaM { hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy
          (readPubkey s H.mktKey) reqMode H.qty with
          rewardAccrued := (hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy
            (readPubkey s H.mktKey) reqMode H.qty).rewardAccrued +
              hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps }
          H.qty H.execPrice H.M.markPrice (hoOiSide H.M reqMode) := by
      unfold hoPostMktPreCred hoFeeMkt
      simp only [hF, ↓reduceIte]
    have hHb : hoPostHdrBuyPreCred kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey)
        reqMode H.qty H.execPrice =
        { hoSpreadBuyH (lpSettleH kind (settleFullM H.M H.HSell H.LSell) H.HBuy
            (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey)))
            reqMode H.qty H.execPrice H.M.markPrice with
          capital := (hoSpreadBuyH (lpSettleH kind (settleFullM H.M H.HSell H.LSell) H.HBuy
            (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey)))
            reqMode H.qty H.execPrice H.M.markPrice).capital -
              hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps } := by
      unfold hoPostHdrBuyPreCred hoFeeBuyH
      simp only [hF, ↓reduceIte]
    refine ⟨s5b, hRun, hSp, hW, hB,
      fun j hj => foreign_leg qf.swap H.hiBuy hj hWop,
      fun j hj hne => Ctx.other_leg qf.pfS H.hiBuy hj hne.symm c3,
      ⟨hDx ▸ c3S.rd, hMk ▸ c3S.rm, c3S.rh, c3S.rl, MemStackOr.refl _ _⟩,
      ⟨hDx ▸ c3.rd, hMk ▸ c3.rm, hHb ▸ c3.rh, c3.rl, MemStackOr.refl _ _⟩⟩
  · have hDx : hoPostDex kind H.D H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) H.qty =
        lpSettleD kind (settleFullD H.D H.M H.HSell H.LSell) (settleFullM H.M H.HSell H.LSell)
          H.HBuy (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey)) := by
      unfold hoPostDex hoFeeDex
      simp only [hF, ↓reduceIte]
    have hMk : hoPostMktPreCred kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey)
        reqMode H.qty H.execPrice =
        hoPostMktMid kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey) reqMode H.qty := by
      unfold hoPostMktPreCred hoFeeMkt
      simp only [hF, ↓reduceIte]
    have hHb : hoPostHdrBuyPreCred kind H.M H.HSell H.HBuy H.LSell H.LBuy (readPubkey s H.mktKey)
        reqMode H.qty H.execPrice =
        hoSpreadBuyH (lpSettleH kind (settleFullM H.M H.HSell H.LSell) H.HBuy
          (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey)))
          reqMode H.qty H.execPrice H.M.markPrice := by
      unfold hoPostHdrBuyPreCred hoFeeBuyH
      simp only [hF, ↓reduceIte]
    have hSkip : (if hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps > 0 then do
        let cBuy ← PortfolioHeader.get_capital pBuy
        SolanaM.require (cBuy ≥ hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps) PErr.insufficientFunds
        PortfolioHeader.set_capital pBuy (cBuy - hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps)
        creditTradeFee d m (hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps)
        updatePremiumEwma m H.qty H.execPrice H.M.markPrice (hoOiSide H.M reqMode)
      else pure ()) s5a = .ok () s5a := by
      simp only [hF, ↓reduceIte]
      rfl
    refine ⟨s5a, hSkip, rfl, MemStackOr.refl _ _, ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩,
      fun _ _ => rfl, fun _ _ _ => rfl,
      ⟨hDx ▸ c5aS.rd, hMk ▸ c5aS.rm, c5aS.rh, c5aS.rl, MemStackOr.refl _ _⟩,
      ⟨hDx ▸ c5aB.rd, hMk ▸ c5aB.rm, hHb ▸ c5aB.rh, c5aB.rl, MemStackOr.refl _ _⟩⟩

end Percolator.Verify.TypedOp23LpGrowFee

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowFee."
