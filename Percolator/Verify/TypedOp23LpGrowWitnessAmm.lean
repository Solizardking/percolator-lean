import Percolator.Verify.TypedOp23LpGrowWitnessStep

/-!
`OracleAmmMatcher.entrypoint` connection helper for Issue #157 concrete witnesses A, B, and C:
marshals the live CPI invocation from `gStateMOf s0`, checks `OracleAmmMatcher.entrypoint` +
32-byte `MatcherReturn` agreement + header in one `decide +kernel` prop, and instantiates the
headline generic composition theorem `dispatch_oracleAmm_lpGrow_mode4_entry_exists`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessAmm

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowMatcher Percolator.Verify.TypedOp23LpGrowPreHyps
open Percolator.Verify.TypedOp23LpGrowHyps Percolator.Verify.TypedOp23LpGrowDispatch
open Percolator.Verify.TypedOp23LpGrowWitnessFixture
open Percolator.Verify.TypedOp23LpGrowWitnessCommon
open Percolator.Verify.TypedOp23LpGrowWitnessStep

/-- Exact marshaled `OracleAmmMatcher` input state decoded from `gStateMOf s0`'s CPI wire. -/
def gAmmState0Of (s0 : SvmState) : SvmState :=
  let f := gFrontOf s0
  let sM := gStateMOf s0
  let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
    sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
  match inv.infos with
  | _ :: _ :: lpInfo :: _ =>
    gAmmState0 sM.mem lpInfo.dataPtr inv.dataPtr inv.dataLen
  | _ => SvmState.empty

/-- Post-state of `OracleAmmMatcher.entrypoint` on `gAmmState0Of s0`. -/
def gAmmState1Of (s0 : SvmState) : SvmState :=
  (OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of s0)).2

/-- `MatcherReturn` data pointer inside `gAmmState1Of s0` (account 0 data starts at `ACC_MEM_LO + 96`). -/
def gAmmCtxV : Ptr := ACC_MEM_LO + 96

/-- Decidable check that `OracleAmmMatcher.entrypoint` returns `0` and agrees with `gStateCOf s0`. -/
def gAmmEntryProp (s0 : SvmState) (px fq : UInt64) : Prop :=
  let f := gFrontOf s0
  let sC := gStateCOf s0
  let tAmm := gAmmState1Of s0
  (OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of s0)).1 = 0 ∧
  sC.readU32 (f.mcData + AmmOff.magic) = tAmm.readU32 (gAmmCtxV + AmmOff.magic) ∧
  sC.readU32 (f.mcData + AmmOff.status) = tAmm.readU32 (gAmmCtxV + AmmOff.status) ∧
  sC.readU64 (f.mcData + AmmOff.seq) = tAmm.readU64 (gAmmCtxV + AmmOff.seq) ∧
  sC.readU64 (f.mcData + AmmOff.quotesBase) = px ∧
  sC.readU64 (f.mcData + (AmmOff.quotesBase + 8)) = fq ∧
  tAmm.readU32 (gAmmCtxV + AmmOff.magic) = MAGIC_MRET ∧
  tAmm.readU32 (gAmmCtxV + AmmOff.status) = 0 ∧
  tAmm.readU64 (gAmmCtxV + AmmOff.seq) = f.reqSeq ∧
  tAmm.readU64 (gAmmCtxV + AmmOff.quotesBase) = px ∧
  tAmm.readU64 (gAmmCtxV + (AmmOff.quotesBase + 8)) = fq

theorem gAmmEntry_ok {s0 : SvmState} {px fq : UInt64} (h : gAmmEntryProp s0 px fq) :
    OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of s0) = (0, gAmmState1Of s0) := by
  have h1 : (OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of s0)).1 = 0 := h.1
  unfold gAmmState1Of
  cases he : OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of s0) with
  | mk rc t =>
    rw [he] at h1
    dsimp only at h1 ⊢
    rw [h1]

/-- Instantiate the headline `dispatch_oracleAmm_lpGrow_mode4_entry_exists` theorem on any concrete
    `mode = 4` witness state `s0`. -/
theorem gRunMode4Entry {kind : LpStartKind} {takerIsLong : UInt8}
    {s0 : SvmState} {maxQty limitPrice px fq : UInt64}
    {M0 : Market} {HT HL : PortfolioHeader} {LT LL : Leg}
    (B : gPrefixBundle s0
      ⟨1, gIxPtrV, gMktArrV, gMcDataV, gArgsBufV, gMkt1AccV, 4, takerIsLong, maxQty, limitPrice⟩
      px fq M0 HT HL LT LL)
    (hAmm : gAmmEntryProp s0 px fq)
    (hQOk : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧
      fq.toNat ≤ maxQty.toNat ∧ offerLimitOk px limitPrice 4 takerIsLong)
    (H : LpGrowCoreHyps 1040 kind (lpGrowHoMode takerIsLong)
      gDDataV gMkt1DataV gTakerDataV gLpDataV gArgsBufV
      (gStateCoreOf s0
        ⟨1, gIxPtrV, gMktArrV, gMcDataV, gArgsBufV, gMkt1AccV, 4, takerIsLong, maxQty, limitPrice⟩
        px fq)) :
    ∃ sPost : SvmState,
      OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of s0) = (0, gAmmState1Of s0) ∧
      handleTradeWithMatcher ACC_MEM_LO s0 = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      Core.entrypoint ACC_MEM_LO s0 = (0, sPost) ∧
      LpGrowTradeOutcome kind gDDataV gMkt1DataV gTakerDataV gLpDataV
        (readPubkey (gStateCoreOf s0
          ⟨1, gIxPtrV, gMktArrV, gMcDataV, gArgsBufV, gMkt1AccV, 4, takerIsLong, maxQty, limitPrice⟩
          px fq) H.mktKey)
        (lpGrowHoMode takerIsLong) H.qty H.execPrice
        (gStateCoreOf s0
          ⟨1, gIxPtrV, gMktArrV, gMcDataV, gArgsBufV, gMkt1AccV, 4, takerIsLong, maxQty, limitPrice⟩
          px fq).slot
        H.D H.M H.HSell H.HBuy H.LSell H.LBuy H.slotSell H.slotBuy sPost ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotSell →
        Leg.read sPost (legPtrAt gTakerDataV j) =
          Leg.read (gStateCoreOf s0
            ⟨1, gIxPtrV, gMktArrV, gMcDataV, gArgsBufV, gMkt1AccV, 4, takerIsLong, maxQty, limitPrice⟩
            px fq) (legPtrAt gTakerDataV j)) := by
  let off : MatcherOffer :=
    ⟨1, gIxPtrV, gMktArrV, gMcDataV, gArgsBufV, gMkt1AccV, 4, takerIsLong, maxQty, limitPrice⟩
  let hTail := gBuildTail (needRoom := 1040) B rfl rfl rfl rfl rfl (by decide)
  have hCtxSpan : SpanValid (gFrontOf s0).mcData AmmOff.size := by
    rw [B.fEq.2.2.2.1]
    exact sv_of_lt (by decide)
  obtain ⟨n, acc, ix, pid, hParse, hLen, hOp⟩ := B.parse
  have hRun : ∀ (f : MatcherFront) (sM sC : SvmState)
      (tail : LpGrowTailReady 1040 f sC px fq),
      f.dData = gDDataV → f.takerData = gTakerDataV → f.lpData = gLpDataV →
      tail.offer = off → tail.sCore = gStateCoreOf s0 off px fq →
      matcherFront ACC_MEM_LO s0 = .ok f sM →
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC →
      (sC.readU32 (f.mcData + AmmOff.magic) = (gAmmState1Of s0).readU32 (gAmmCtxV + AmmOff.magic) ∧
        sC.readU32 (f.mcData + AmmOff.status) = (gAmmState1Of s0).readU32 (gAmmCtxV + AmmOff.status) ∧
        sC.readU64 (f.mcData + AmmOff.seq) = (gAmmState1Of s0).readU64 (gAmmCtxV + AmmOff.seq) ∧
        sC.readU64 (f.mcData + AmmOff.quotesBase) = px ∧
        sC.readU64 (f.mcData + (AmmOff.quotesBase + 8)) = fq) →
      ((gAmmState1Of s0).readU32 (gAmmCtxV + AmmOff.magic) = MAGIC_MRET ∧
        (gAmmState1Of s0).readU32 (gAmmCtxV + AmmOff.status) = 0 ∧
        (gAmmState1Of s0).readU64 (gAmmCtxV + AmmOff.seq) = f.reqSeq ∧
        (gAmmState1Of s0).readU64 (gAmmCtxV + AmmOff.quotesBase) = px ∧
        (gAmmState1Of s0).readU64 (gAmmCtxV + (AmmOff.quotesBase + 8)) = fq) →
      SpanValid f.mcData AmmOff.size →
      ∃ sPost : SvmState,
        OracleAmmMatcher.entrypoint ACC_MEM_LO (gAmmState0Of s0) = (0, gAmmState1Of s0) ∧
        handleTradeWithMatcher ACC_MEM_LO s0 = .ok () sPost ∧
        Core.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
        Core.entrypoint ACC_MEM_LO s0 = (0, sPost) ∧
        LpGrowTradeOutcome kind gDDataV gMkt1DataV gTakerDataV gLpDataV
          (readPubkey (gStateCoreOf s0 off px fq) H.mktKey) (lpGrowHoMode takerIsLong)
          H.qty H.execPrice (gStateCoreOf s0 off px fq).slot
          H.D H.M H.HSell H.HBuy H.LSell H.LBuy H.slotSell H.slotBuy sPost ∧
        (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotSell →
          Leg.read sPost (legPtrAt gTakerDataV j) =
            Leg.read (gStateCoreOf s0 off px fq) (legPtrAt gTakerDataV j)) := by
    intro f sM sC tail hFd hFt hFl hOffEq hCoreEq hFront hCpi hRet hHdr hSpan
    cases f
    dsimp only at hFd hFt hFl
    subst hFd
    subst hFt
    subst hFl
    rcases tail with ⟨sLoop, sCore, offer, setup, frame, read, count, modeEq, context,
      write, quad, stackLe, room, align, slot, argsBound, argsBase, ctxAbove, ctxHi⟩
    dsimp only at hOffEq hCoreEq
    cases hOffEq
    cases hCoreEq
    obtain ⟨sPost, hE, _, hHnd, hDisp, hEnt, _, hOut, hTk, _⟩ :=
      dispatch_oracleAmm_lpGrow_mode4_entry_exists hFront (gAmmEntry_ok hAmm) hCpi hRet hHdr
        ⟨sLoop, gStateCoreOf s0 off px fq, off, setup, frame, read, count, modeEq, context,
          write, quad, stackLe, room, align, slot, argsBound, argsBase, ctxAbove, ctxHi⟩
        hSpan rfl rfl hQOk H hParse hLen hOp
    exact ⟨sPost, hE, hHnd, hDisp, hEnt, hOut, hTk⟩
  exact hRun (gFrontOf s0) (gStateMOf s0) (gStateCOf s0) hTail B.fEq.1 B.fEq.2.1 B.fEq.2.2.1
    rfl rfl B.front B.cpi
    ⟨hAmm.2.1, hAmm.2.2.1, hAmm.2.2.2.1, hAmm.2.2.2.2.1, hAmm.2.2.2.2.2.1⟩
    ⟨hAmm.2.2.2.2.2.2.1, hAmm.2.2.2.2.2.2.2.1, hAmm.2.2.2.2.2.2.2.2.1,
      hAmm.2.2.2.2.2.2.2.2.2.1, hAmm.2.2.2.2.2.2.2.2.2.2⟩
    hCtxSpan

end Percolator.Verify.TypedOp23LpGrowWitnessAmm

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessAmm."
