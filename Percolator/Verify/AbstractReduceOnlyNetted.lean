import Percolator.Verify.AbstractReduceOnlyNettedPrims

/-! Compiled `tradeNettedCore` reducing forward existence over the mode-1 core. -/

namespace Percolator.Verify.AbstractReduceOnlyNetted

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.DoStep LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractCompanionSuite Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractReduceOnlyQuoteSteps Percolator.Verify.AbstractReduceOnlyGuard
open Percolator.Verify.AbstractReduceOnlyEwma Percolator.Verify.AbstractReduceOnlyWriteback
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.AbstractLiqForwardHelpers hiding settledLeg
open Percolator.Verify.AbstractLiqMode1HelpersA Percolator.Verify.AbstractLiqMode1StackFrame
open Percolator.Verify.AbstractLiqMode1ExistsA (foreign_leg hdr_pfl)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.TypedMultiMarketOutageExit
open Percolator.Verify.AbstractReduceOnlyBilatPrims AbstractReduceOnlyBilat AbstractReduceOnlyPayingIm
open Percolator.Verify.AbstractReduceOnlyTradeBase AbstractReduceOnlyTradeGates AbstractReduceOnlyMultiFresh
open Percolator.Verify.AbstractReduceOnlyOffMark AbstractReduceOnlyNettedPrims

theorem tradeNettedCore_reducing_of_mode1 {needRoom : Nat} (hNeed : 40 ≤ needRoom)
    {d m pBuyer pSeller args : Ptr} (qf : QuadFrame d m pSeller pBuyer) {s : SvmState}
    {D : Dex} {M : Market} {HL HS : PortfolioHeader} {LL LS : Leg}
    {slotL slotS mktKey qty execPrice freshCtx : UInt64} {allowWide : UInt8}
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (room : MathSpecs.StackRoom s needRoom) (align : s.stackSp.toNat % 8 = 0)
    (argsRead : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey ∧
      s.readU8 (args + TradeArgs.allowWideCloseOff) = allowWide ∧
      s.readU64 (args + TradeArgs.qtyOff) = qty ∧
      s.readU64 (args + TradeArgs.execPriceOff) = execPrice ∧
      s.readU64 (args + TradeArgs.freshCtxOff) = freshCtx)
    (cL : Ctx s s d m pSeller (legPtrAt pSeller slotL) D M HL LL)
    (cS : Ctx s s d m pBuyer (legPtrAt pBuyer slotS) D M HS LS)
    (findL : findLegLoop pSeller M.marketId 0 s = .ok slotL s)
    (findS : findLegLoop pBuyer M.marketId 0 s = .ok slotS s)
    (mktKeyValid : SpanValid mktKey 32)
    (sideL : LL.side = SIDE_LONG) (sideS : LS.side = SIDE_SHORT)
    (noAdlL : M.oiLong = M.rawBasisLong) (noAdlS : M.oiShort = M.rawBasisShort)
    (qtyPos : 0 < qty.toNat) (leL : qty ≤ LL.rawBasis) (leS : qty ≤ LS.rawBasis)
    (mktL : LL.rawBasis ≤ M.oiLong) (mktS : LS.rawBasis ≤ M.oiShort)
    (hCore : ∀ (subArgs : Ptr) (s7 : SvmState),
      MathSpecs.StackRoom s7 (needRoom - 40) → s7.stackSp.toNat % 8 = 0 →
      s7.slot = s.slot → s7.stackSp.toNat ≤ s.stackSp.toNat →
      MemStackOr s s7 (fun _ => False) →
      HandlerAuto.MemBelowSpOr s s7 (QuadWall d m pSeller pBuyer) →
      s7.readU8 (subArgs + TradeArgs.modeOff) = 1 →
      (s7.readU64 (subArgs + TradeArgs.mktKeyOff) = mktKey ∧
        s7.readU8 (subArgs + TradeArgs.allowWideCloseOff) = allowWide ∧
        s7.readU64 (subArgs + TradeArgs.qtyOff) = qty ∧
        s7.readU64 (subArgs + TradeArgs.execPriceOff) = execPrice ∧
        s7.readU64 (subArgs + TradeArgs.freshCtxOff) = freshCtx) →
      Ctx s7 s7 d m pSeller (legPtrAt pSeller slotL) D M HL LL →
      Ctx s7 s7 d m pBuyer (legPtrAt pBuyer slotS) D M HS LS →
      findLegLoop pSeller M.marketId 0 s7 = .ok slotL s7 →
      findLegLoop pBuyer M.marketId 0 s7 = .ok slotS s7 →
      readPubkey s7 mktKey = readPubkey s mktKey →
      ∃ sPost, tradeCore d m pSeller pBuyer subArgs s7 = .ok () sPost ∧
        MemStackOr s7 sPost (QuadWall d m pSeller pBuyer) ∧
        Market.read sPost m = reducedMkt M LL LS qty ∧
        (qty = LL.rawBasis → Leg.read sPost (legPtrAt pSeller slotL) = zeroLeg) ∧
        (qty < LL.rawBasis → (Leg.read sPost (legPtrAt pSeller slotL)).rawBasis = LL.rawBasis - qty) ∧
        (qty = LS.rawBasis → Leg.read sPost (legPtrAt pBuyer slotS) = zeroLeg) ∧
        (qty < LS.rawBasis → (Leg.read sPost (legPtrAt pBuyer slotS)).rawBasis = LS.rawBasis - qty)) :
    ∃ sPost, tradeNettedCore d m pBuyer pSeller args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pSeller pBuyer) ∧
      Market.read sPost m = reducedMkt M LL LS qty ∧
      (qty = LL.rawBasis → Leg.read sPost (legPtrAt pSeller slotL) = zeroLeg) ∧
      (qty < LL.rawBasis → (Leg.read sPost (legPtrAt pSeller slotL)).rawBasis = LL.rawBasis - qty) ∧
      (qty = LS.rawBasis → Leg.read sPost (legPtrAt pBuyer slotS) = zeroLeg) ∧
      (qty < LS.rawBasis → (Leg.read sPost (legPtrAt pBuyer slotS)).rawBasis = LS.rawBasis - qty) := by
  have fL := qf.pfL.leg hiL
  have fS := qf.pfS.leg hiS
  obtain ⟨hMk, hAw, hQy, hPx, hFc⟩ := argsRead
  have hQpos : decide (qty > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr qtyPos)
  have hCapB : legCloseCapU64 m pBuyer M.marketId SIDE_SHORT s = .ok LS.rawBasis s :=
    legCloseCapU64_noAdl_ok hiS cS SIDE_SHORT (Or.inr rfl) findS sideS
      (Nat.lt_of_lt_of_le qtyPos (UInt64.le_iff_toNat_le.mp leS))
      (by simpa [show ¬ SIDE_SHORT = SIDE_LONG by decide] using noAdlS)
      (by simpa [show ¬ SIDE_SHORT = SIDE_LONG by decide] using mktS)
  have hCapS : legCloseCapU64 m pSeller M.marketId SIDE_LONG s = .ok LL.rawBasis s :=
    legCloseCapU64_noAdl_ok hiL cL SIDE_LONG (Or.inl rfl) findL sideL
      (Nat.lt_of_lt_of_le qtyPos (UInt64.le_iff_toNat_le.mp leL))
      (by simpa using noAdlL) (by simpa using mktL)
  have hMin : qty ≤ (if LS.rawBasis < LL.rawBasis then LS.rawBasis else LL.rawBasis) := by
    by_cases h : LS.rawBasis < LL.rawBasis
    · simpa [h] using leS
    · simpa [h] using leL
  have hCBoth : (if qty < (if LS.rawBasis < LL.rawBasis then LS.rawBasis else LL.rawBasis)
      then qty else (if LS.rawBasis < LL.rawBasis then LS.rawBasis else LL.rawBasis)) = qty := by
    by_cases h : qty < (if LS.rawBasis < LL.rawBasis then LS.rawBasis else LL.rawBasis)
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact UInt64.le_antisymm (UInt64.not_lt.mp h) hMin
  have h40_al : ((TradeArgs.size + 7) &&& 0xFFFFFFFFFFFFFFF8 : UInt64) = 40 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have hAllocExec := fwd_stackAlloc TradeArgs.size s (by
    rw [h40_al, h40n]
    exact room.mono (by omega))
  rw [h40_al] at hAllocExec
  let subArgs := s.stackSp - 40
  let s1 := { s with stackSp := subArgs }
  have hSpNat : subArgs.toNat = s.stackSp.toNat - 40 := by
    rw [← h40n]
    exact MathAuto.toNat_sub_eq (by
      rw [h40n]
      have := room.1
      omega)
  have hRoom1 := room.1
  have hRoom2 := room.2
  have hHiBound : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨s2, s3, s4, s5, s6, s7, hStep1, hStep2, hStep3, hStep4, hStep5, hStep6,
      hMem17, hBel17, hSp7, hSlot7, hRdMk, hRdMd, hRdAw, hRdQy, hRdPx, hRdFc⟩ :=
    write_subArgs_ok s1 subArgs mktKey qty execPrice freshCtx allowWide s.stackSp.toNat
      (by omega) (by omega) (by omega)
  have hMem01 : MemStackOr s s1 (fun _ => False) := fun _ _ => rfl
  have hMem07 : MemStackOr s s7 (fun _ => False) := hMem01.trans_same hMem17
  have hBel01 : HandlerAuto.MemBelowBoundOr s.stackSp.toNat s s1 (fun _ => False) := fun _ _ => rfl
  have hMemB07 : HandlerAuto.MemBelowSpOr s s7 (QuadWall d m pSeller pBuyer) :=
    (HandlerAuto.MemBelowBoundOr.weaken (fun _ h => h.elim) hBel01).trans_same
      (hBel17.weaken (fun _ h => h.elim))
  have cL7_0 := cL.stackOnly fL hMem07
  have cS7_0 := cS.stackOnly fS hMem07
  have hMk7 : readPubkey s7 mktKey = readPubkey s mktKey := by
    have eq := hMem07.readPubkey_outside mktKeyValid (off := 0) (by decide) fun _ _ h => h
    rwa [u64_add_0] at eq
  obtain ⟨sPost, hCoreRun, hWallPost, hPostM, hPostL0, hPostL1, hPostS0, hPostS1⟩ :=
    hCore subArgs s7 ⟨by
        rw [hSp7]
        change needRoom - 40 ≤ subArgs.toNat
        omega,
      by
        rw [hSp7]
        change subArgs.toNat ≤ STACK_MEM_HI.toNat
        omega⟩
      (by
        rw [hSp7]
        change subArgs.toNat % 8 = 0
        omega)
      hSlot7 (by
        rw [hSp7]
        change subArgs.toNat ≤ s.stackSp.toNat
        omega)
      hMem07 hMemB07 hRdMd ⟨hRdMk, hRdAw, hRdQy, hRdPx, hRdFc⟩
      ⟨cL7_0.rd, cL7_0.rm, cL7_0.rh, cL7_0.rl, MemStackOr.refl _ _⟩
      ⟨cS7_0.rd, cS7_0.rm, cS7_0.rh, cS7_0.rl, MemStackOr.refl _ _⟩
      (findLegLoop_stackOnly qf.pfL M.marketId 0 hMem07 findL)
      (findLegLoop_stackOnly qf.pfS M.marketId 0 hMem07 findS) hMk7
  have hGt0 : qty > 0 := UInt64.lt_iff_toNat_lt.mpr qtyPos
  have hRemZero : ¬ (qty - qty > 0) := by
    rw [UInt64.sub_self]
    decide
  have hRunNetted : tradeNettedCore d m pBuyer pSeller args s = .ok () sPost := by
    unfold tradeNettedCore
    refine bind_step (show TradeArgs.get_mktKey args s = .ok mktKey s from by
      simpa [TradeArgs.get_mktKey, loadU64, rawLoadU64, TradeArgs.mktKeyOff, u64_add_0] using hMk)
      (bind_step (show TradeArgs.get_allowWideClose args s = .ok allowWide s from by
        simpa [TradeArgs.get_allowWideClose, loadU8, rawLoadU8] using hAw)
      (bind_step (show TradeArgs.get_qty args s = .ok qty s from by
        simpa [TradeArgs.get_qty, loadU64, rawLoadU64] using hQy)
      (bind_step (show TradeArgs.get_execPrice args s = .ok execPrice s from by
        simpa [TradeArgs.get_execPrice, loadU64, rawLoadU64] using hPx)
      (bind_step (show TradeArgs.get_freshCtx args s = .ok freshCtx s from by
        simpa [TradeArgs.get_freshCtx, loadU64, rawLoadU64] using hFc)
      (bind_step (guard hQpos) (bind_step (fieldRun Market.marketId cL.rm)
      (bind_step hCapB (bind_step hCapS ?_))))))))
    rw [hCBoth]
    refine bind_step hAllocExec.run (bind_step hStep1 (bind_step hStep2 (bind_step hStep3 ?_)))
    simp only [hGt0, ↓reduceIte]
    refine bind_step hStep4 (bind_step hStep5 (bind_step hStep6 (bind_step hCoreRun ?_)))
    simp only [hRemZero, ↓reduceIte]
    rfl
  exact ⟨sPost, hRunNetted, (MemStackOr.weaken (fun _ h => h.elim) hMem07).trans_same hWallPost,
    hPostM, hPostL0, hPostL1, hPostS0, hPostS1⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyNetted."

end Percolator.Verify.AbstractReduceOnlyNetted
