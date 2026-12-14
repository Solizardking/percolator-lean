import Percolator.Verify.TypedOp23LpGrowWitnessCSteps

/-!
**Issue #157 Concrete Kernel-Verified Witness C (Case C — Atomic Single-Tx LP Flip Short → Long,
Taker Closes Long, `Core.dispatch` / `Core.entrypoint` Op 23 `mode = 4`)**:
Instantiates `dispatch_op23_lpFlip_closeLong_mode4_exists` on `gStateCaseC`:
post-ADL (`oiLong = oiShort = 800_000 < 1_000_000`, `adl = 800_000 < ADL_ONE`), multi-leg taker
(sibling leg at slot 1 on Market 2 preserved untouched), unsettled winning PnL (`kLong > entryK`,
`posPnl = 500`), off-mark `execPrice = 999_000`, `fillQty = 400_000 > lpCloseCap = 200_000`.
LP flips atomically in ONE transaction from Short (`rawBasis = 250_000`) to Long (`rawBasis = 250_000`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessC

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.TypedTradeWire3 (QuadWall)
open Percolator.Verify.TypedOp23LpGrowModel Percolator.Verify.TypedOp23LpGrowMatcher
open Percolator.Verify.TypedOp23LpGrowFlipHyps Percolator.Verify.TypedOp23LpGrowFlipDispatch
open Percolator.Verify.TypedOp23LpGrowWitnessFixture
open Percolator.Verify.TypedOp23LpGrowWitnessCommon
open Percolator.Verify.TypedOp23LpGrowWitnessStep
open Percolator.Verify.TypedOp23LpGrowWitnessCSteps

private theorem gC_prefix :
    gPrefixProp gStateCaseC gCOffer 999000 400000 gCM0 gCHT gCHL gCLT gCLL := by
  unfold gPrefixProp gPrefixPropAux
  decide +kernel

private theorem gMkt1Key_not_qw :
    ∀ x, inSpan gMkt1KeyV 32 x → ¬ QuadWall gDDataV gMkt1DataV gTakerDataV gLpDataV x := by
  intro x hx hqw
  have hlo := hx.1
  have hhi := hx.2
  rcases hqw with h | h | h | h
  · have := h.1
    have := h.2
    have h1 : gDDataV.toNat + Dex.size.toNat ≤ gMkt1KeyV.toNat := by decide
    omega
  · have := h.1
    have := h.2
    have h2 : gMkt1KeyV.toNat + (32 : UInt64).toNat ≤ gMkt1DataV.toNat := by decide
    omega
  · have := h.1
    have := h.2
    have h3 : gTakerDataV.toNat + PflOff.size.toNat ≤ gMkt1KeyV.toNat := by decide
    omega
  · have := h.1
    have := h.2
    have h4 : gLpDataV.toNat + PflOff.size.toNat ≤ gMkt1KeyV.toNat := by decide
    omega

private theorem gC_run_flip {f : MatcherFront} {sM sC : SvmState}
    (hFd : f.dData = gDDataV) (hFt : f.takerData = gTakerDataV) (hFl : f.lpData = gLpDataV)
    (front : matcherFront ACC_MEM_LO gStateCaseC = .ok f sM)
    (cpi : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hdr : validateMatcherHeader f.mcData f.reqSeq sC = .ok () sC)
    (tail : LpGrowTailReady 1760 f sC 999000 400000)
    (hOff : tail.offer = gCOffer) (hCoreEq : tail.sCore = gStateCoreOf gStateCaseC gCOffer 999000 400000)
    (hLeg : validateMatcherLeg (tail.offer.mcData + 16 + 0 * 16) tail.offer.maxQty
      tail.offer.limitPrice (if offerTakerBuys tail.offer.mode tail.offer.takerIsLong then 1 else 0)
      tail.sLoop = .ok (999000, 400000) tail.sLoop)
    (H : LpFlipCloseLongHyps gDDataV gMkt1DataV gTakerDataV gLpDataV gArgsBufV
      (gStateCoreOf gStateCaseC gCOffer 999000 400000))
    {n : UInt64} {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly ACC_MEM_LO gStateCaseC = .ok (n, acc, ix, pid) gStateCaseC)
    (len : 1 ≤ ix.len.toNat) (opcode : gStateCaseC.readU8 ix.ptr = 23) :
    ∃ sMid sPost,
      handleTradeWithMatcher ACC_MEM_LO gStateCaseC = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO gStateCaseC = .ok () sPost ∧
      Core.entrypoint ACC_MEM_LO gStateCaseC = (0, sPost) ∧
      LpFlipTradeOutcome 2 gDDataV gMkt1DataV gTakerDataV gLpDataV
        (readPubkey (gStateCoreOf gStateCaseC gCOffer 999000 400000) H.mktKey)
        (sideCapVal H.M.oiShort H.M.rawBasisShort H.LLp.rawBasis)
        (H.qty - sideCapVal H.M.oiShort H.M.rawBasisShort H.LLp.rawBasis) H.execPrice
        (gStateCoreOf gStateCaseC gCOffer 999000 400000).slot
        H.D H.M H.HTaker H.HLp H.LTaker H.LLp H.slotTaker H.slotLp H.slotLp2 sMid sPost ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotTaker →
        Leg.read sPost (legPtrAt gTakerDataV j) =
          Leg.read (gStateCoreOf gStateCaseC gCOffer 999000 400000) (legPtrAt gTakerDataV j)) := by
  cases f
  dsimp only at hFd hFt hFl
  subst hFd
  subst hFt
  subst hFl
  cases tail
  dsimp only at hOff hCoreEq
  subst hOff
  subst hCoreEq
  obtain ⟨sMid, sPost, hHnd, hDisp, hEnt, hOut, hTk, _⟩ :=
    dispatch_op23_lpFlip_closeLong_mode4_exists front cpi hdr _ rfl hLeg H parse len opcode
  exact ⟨sMid, sPost, hHnd, hDisp, hEnt, hOut, hTk⟩

/-- **Issue #157 Concrete Kernel-Verified Witness C (Case C — Atomic Single-Tx LP Flip Short → Long,
    Taker Closes Long, `Core.dispatch` / `Core.entrypoint` Op 23 `mode = 4`)**. -/
theorem witness_caseC_lpFlip_atomic_mode4 :
    ∃ sMid sPost : SvmState,
      handleTradeWithMatcher ACC_MEM_LO gStateCaseC = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO gStateCaseC = .ok () sPost ∧
      Core.entrypoint ACC_MEM_LO gStateCaseC = (0, sPost) ∧
      (gStateCOf gStateCaseC).readU64 (gMcDataV + AmmOff.quotesBase) = 999000 ∧
      (gStateCOf gStateCaseC).readU64 (gMcDataV + AmmOff.quotesBase + 8) = 400000 ∧
      (Leg.read sMid (legPtrAt gLpDataV 0)).active = 0 ∧
      (PortfolioHeader.read sPost gTakerDataV).capital = 525600 ∧
      (PortfolioHeader.read sPost gTakerDataV).totalLockedMm = 5000 ∧
      (Leg.read sPost (legPtrAt gTakerDataV 0)).active = 0 ∧
      Leg.read sPost (legPtrAt gTakerDataV 1) = Leg.read gStateCaseC (legPtrAt gTakerDataV 1) ∧
      (PortfolioHeader.read sPost gLpDataV).capital = 10002899 ∧
      (PortfolioHeader.read sPost gLpDataV).totalLockedMm = 10001 ∧
      (Leg.read sPost (legPtrAt gLpDataV 0)).active = 1 ∧
      (Leg.read sPost (legPtrAt gLpDataV 0)).side = SIDE_LONG ∧
      (Leg.read sPost (legPtrAt gLpDataV 0)).rawBasis = 250000 := by
  have B := gExtractPrefix gC_prefix rfl (by decide) (by decide)
    (by
      unfold offerLimitOk
      decide)
  let sK := gStateCoreOf gStateCaseC gCOffer 999000 400000
  let hFlipHyps : LpFlipCloseLongHyps gDDataV gMkt1DataV gTakerDataV gLpDataV gArgsBufV sK :=
    { D := gD0Val, M := gCM0, HTaker := gCHT, HLp := gCHL, LTaker := gCLT, LLp := gCLL
      slotTaker := 0, slotLp := 0, slotLp2 := 0, mktKey := gMkt1KeyV, allowWide := 0
      qty := 400000, execPrice := 999000, freshCtx := gFreshCtxV
      hiTaker := by decide, hiLp := by decide, hiLp2 := by decide
      room := ⟨B.spK.symm ▸ by decide, B.spK.symm ▸ by decide⟩
      align := B.spK.symm ▸ by decide
      argsRead := B.args
      cTaker := ⟨B.reads.1, B.reads.2.1, B.reads.2.2.1, B.reads.2.2.2.2.1, MemStackOr.refl _ _⟩
      cLp := ⟨B.reads.1, B.reads.2.1, B.reads.2.2.2.1, B.reads.2.2.2.2.2.2.2, MemStackOr.refl _ _⟩
      findTaker := gFindLeg0 B.reads.2.2.2.2.1 rfl rfl
      findLp := gFindLeg0 B.reads.2.2.2.2.2.2.2 rfl rfl
      mktKeyValid := sv_of_lt (by decide)
      mktKeyNotStack := fun x hx => Nat.le_trans (by decide) hx.1
      mktKeyDisj := gMkt1Key_not_qw
      actTaker := by decide, actLp := by decide, midTaker := rfl, midLp := rfl
      sideTaker := rfl, sideLp := rfl, oiLPos := by decide, oiSPos := by decide
      adlL := by decide, adlS := by decide, mktTaker := by decide, mktLp := by decide
      cBothPos := by decide, cBothLtQty := by decide, qtyLeCapTaker := by decide
      rem1LeCapMid := by decide
      prevTaker := fun j hj => absurd hj (Nat.not_lt_zero _)
      prevLp := fun j hj => absurd hj (Nat.not_lt_zero _)
      noOtherLp := fun j hj hne => Or.inl (B.inLp j hj hne)
      step1 := gC_step1 B
      step2 := fun sMid s6 subArgs hOut1 hTkM hLpM _ _ m6 b6 sl6 al6 rm6 md6 mk6 qy6 px6 fc6 =>
        gC_step2 B sMid s6 subArgs hOut1 hTkM hLpM m6 b6 sl6 al6 rm6 md6 mk6 qy6 px6 fc6 }
  let hTail := gBuildTail (needRoom := 1760) B rfl rfl rfl rfl rfl (by decide)
  obtain ⟨n, acc, ix, pid, hParse, hLen, hOp⟩ := B.parse
  obtain ⟨sMid, sPost, hHnd, hDisp, hEnt, hOut, hTkOth⟩ :=
    gC_run_flip B.fEq.1 B.fEq.2.1 B.fEq.2.2.1 B.front B.cpi B.hdr hTail rfl rfl B.leg hFlipHyps
      hParse hLen hOp
  have hMidM := hOut.1.2.1
  have hMidHT := hOut.1.2.2.1
  have hMidHL := hOut.1.2.2.2.1
  have hMidLT := hOut.1.2.2.2.2.1
  have hMidLL := hOut.1.2.2.2.2.2.1
  have hHT2 := hOut.2.2.2.1
  have hHL2 := hOut.2.2.2.2.1
  have hLT2 := hOut.2.2.2.2.2.1
  have hLL2 := hOut.2.2.2.2.2.2.1
  dsimp only [hFlipHyps] at hMidM hMidHT hMidHL hMidLT hMidLL hHT2 hHL2 hLT2 hLL2 hTkOth
  simp only [B.slotK] at hMidM hMidHT hMidHL hMidLT hMidLL hHT2 hHL2 hLT2 hLL2
  rw [hMidM, hMidHT, hMidHL, hMidLT, hMidLL] at hHT2 hHL2 hLT2 hLL2
  refine ⟨sMid, sPost, hHnd, hDisp, hEnt, B.quotes.1, B.quotes.2, ?_, ?_, ?_, ?_,
    (hTkOth 1 (by decide) (by decide)).trans (B.reads.2.2.2.2.2.1.trans B.reads.2.2.2.2.2.2.1.symm),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMidLL]
    decide
  · rw [hHT2]
    decide
  · rw [hHT2]
    decide
  · rw [hLT2]
    decide
  · rw [hHL2]
    decide
  · rw [hHL2]
    decide
  · rw [hLL2]
    decide
  · rw [hLL2]
    decide
  · rw [hLL2]
    decide

end Percolator.Verify.TypedOp23LpGrowWitnessC

#print axioms Percolator.Verify.TypedOp23LpGrowWitnessC.witness_caseC_lpFlip_atomic_mode4
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessC."
