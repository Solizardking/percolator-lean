import Percolator.Verify.AbstractOp23LpGrowStep

/-!
Fee + `creditTradeFee` + `updatePremiumEwma` step helper for `tradeCore` hand-off modes (`2/3`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23LpGrowFee

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerAuto Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.AbstractReduceOnlyCoreHelpers
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlTradeStep
open Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractLiqMode1ExistsA (foreign_leg hdr_pfl)
open Percolator.Verify.AbstractTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.AbstractOp23LpGrowModel
open Percolator.Verify.AbstractOp23LpGrowPrims Percolator.Verify.AbstractOp23LpGrowHyps

private theorem creditTradeFee_below {d m pSell pBuy : Ptr} (qf : QuadFrame d m pSell pBuy)
    {fee : UInt64} {s t : SvmState} (h : creditTradeFee d m fee s = .ok () t) :
    Below s t (QuadWall d m pSell pBuy) := by
  obtain ⟨vd, vm, -⟩ := qf.pfL
  unfold creditTradeFee at h
  svm_symexec h 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have sf : AccountFrameAuto.StepFrame (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) 0 s t := by
    svm_step_compose
  exact Below.weaken (fun _ hx => hx.elim Or.inl (Or.inr ∘ Or.inl)) ⟨sf.toSymFrame.mem, sf.toSymFrame.spLe⟩

private theorem updatePremiumEwma_below {d m pSell pBuy : Ptr} (qf : QuadFrame d m pSell pBuy)
    {qty px markP oiRef : UInt64} {s t : SvmState}
    (h : updatePremiumEwma m qty px markP oiRef s = .ok () t) :
    Below s t (QuadWall d m pSell pBuy) := by
  have vm := qf.pfL.vm
  unfold updatePremiumEwma at h
  svm_symexec +split h
  all_goals first
    | (subst hpost
       exact ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩)
    | (have sf : AccountFrameAuto.StepFrame (inSpan m Market.size) 0 s t := by svm_step_compose
       exact Below.weaken (fun _ hx => Or.inr (Or.inl hx)) ⟨sf.toSymFrame.mem, sf.toSymFrame.spLe⟩)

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
  unfold hoPostDex hoFeeDex hoPostMktPreCred hoFeeMkt hoPostHdrBuyPreCred hoFeeBuyH
  by_cases hF : hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps > 0
  · obtain ⟨hCapB, hCapD, hRewM, hRewD⟩ := H.feeOk hF
    obtain ⟨rd, w⟩ := PortfolioHeader.read_after_set_capital pBuy ((hoSpreadBuyH (lpSettleH kind
      (settleFullM H.M H.HSell H.LSell) H.HBuy (lpAfterAlloc kind H.LBuy H.M.marketId (readPubkey s H.mktKey)))
      reqMode H.qty H.execPrice H.M.markPrice).capital - hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps)
      s5a _ fB.vp rfl
    have c1 := c5aB.wH fB (by decide) (by decide) (c5aB.rh ▸ rd) w
    obtain ⟨s2, hCr, sp2, c2⟩ :=
      creditTradeFee_exists fB c1 (hoFeeVal H.qty H.M.markPrice H.M.tradeFeeBps) hCapD hRewM hRewD
    obtain ⟨s5b, hEw, sp3, c3⟩ :=
      updatePremiumEwma_exists fB c2 H.qty H.execPrice H.M.markPrice (hoOiSide H.M reqMode)
    have hWop := op17_wall_of_ctx fB c3
    have c3S := quad_transport_other_pfl qf.swap H.hiSell H.hiBuy c3 c5aS
    simp only [hF, ↓reduceIte]
    exact ⟨s5b, bind_step (fieldRun PortfolioHeader.capital c5aB.rh)
        (bind_step (guard (decide_eq_true (UInt64.le_iff_toNat_le.mpr hCapB)))
          (bind_step rfl (bind_step hCr hEw))),
      sp3.trans sp2, MemStackOr.weaken (fun _ => op17_to_quadS qf H.hiBuy) hWop,
      ((Below.weaken (fun _ hx => hx.elim (fun h => Or.inr (Or.inr (Or.inr (hdr_pfl h)))) False.elim)
        ⟨((AccountFrameAuto.StepFrame.of_storeU64 rfl).to_region fB.vp (by decide)).toSymFrame.mem,
          Nat.le_refl _⟩).trans (creditTradeFee_below qf hCr)).trans (updatePremiumEwma_below qf hEw),
      fun j hj => foreign_leg qf.swap H.hiBuy hj hWop,
      fun j hj hne => Ctx.other_leg qf.pfS H.hiBuy hj hne.symm c3,
      ⟨c3S.rd, c3S.rm, c3S.rh, c3S.rl, MemStackOr.refl _ _⟩,
      ⟨c3.rd, c3.rm, c3.rh, c3.rl, MemStackOr.refl _ _⟩⟩
  · simp only [hF, ↓reduceIte]
    exact ⟨s5a, rfl, rfl, MemStackOr.refl _ _, ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩,
      fun _ _ => rfl, fun _ _ _ => rfl,
      ⟨c5aS.rd, c5aS.rm, c5aS.rh, c5aS.rl, MemStackOr.refl _ _⟩,
      ⟨c5aB.rd, c5aB.rm, c5aB.rh, c5aB.rl, MemStackOr.refl _ _⟩⟩

end Percolator.Verify.AbstractOp23LpGrowFee

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23LpGrowFee."
