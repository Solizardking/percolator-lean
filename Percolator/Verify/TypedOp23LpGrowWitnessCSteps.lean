import Percolator.Verify.TypedOp23LpGrowWitnessAmm

/-!
Concrete Tx 1 & Tx 2 fixtures, `SettledMatcherTailReady` builder, and Tx 2 prefix extractor for
Issue #157 Witness C (genuinely linked 2-transaction compiled LP Flip Short → Long using REAL
`OracleAmmMatcher.entrypoint` on BOTH Tx 1 and Tx 2).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessCSteps

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23SettledMath
open Percolator.Verify.TypedOp23SettledOracleAmmHyps Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowMatcher Percolator.Verify.TypedOp23LpGrowTwoTxLink
open Percolator.Verify.TypedOp23LpGrowWitnessFixture Percolator.Verify.TypedOp23LpGrowWitnessCommon
open Percolator.Verify.TypedOp23LpGrowWitnessLock Percolator.Verify.TypedOp23LpGrowWitnessStep
open Percolator.Verify.TypedOp23LpGrowWitnessAmm

def zeroLeg : Leg := ⟨0, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, 0⟩

def gC1M0 : Market :=
  ⟨MAGIC_MARKET, 0, 0, 1, gDexKey, gOracleKey, 1000000, 99, 0, 99, 1000,
   1000, 500, 10, 0, 1000, 10000000, 50000, 0, 500, 0,
   800000, 800000, 1000000, 1000000, 800000, 800000, Percolator.K_ZERO + 10000000, Percolator.K_ZERO,
   0, 0, 2, 500, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0⟩

def gC1HT : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 1, 30000, gDexKey, gTakerOwnerKey, 500000, 30000, 60000, ⟨0, 0, 0, 0⟩⟩

def gC1HL : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 2, 12500, gDexKey, gLpOwnerKey, 10000000, 12500, 25000, gMatcherCtxKey⟩

def gC1LT : Leg :=
  ⟨1, SIDE_LONG, 0, 0, 1, gMktKey, 500000, Percolator.K_ZERO, 500, 25000, 50000, 100, 25000⟩

def gC1LL : Leg :=
  ⟨1, SIDE_SHORT, 0, 0, 1, gMktKey, 250000, Percolator.K_ZERO, 0, 12500, 25000, 100, 12500⟩

def gC1Offer : MatcherOffer :=
  ⟨1, gIxPtrV, gMktArrV, gMcDataV, gArgsBufV, gMkt1AccV, 1, 1, 200000, 0⟩

-- Post-Tx-1 literal account structs (proved equal to `postTrade*` and to `sMid` via `SameAccounts`).
def gC2D0 : Dex :=
  { gD0Val with totalCapital := 19001000, totalResidual := 49000 }

def gC2M0 : Market :=
  ⟨MAGIC_MARKET, 0, 0, 1, gDexKey, gOracleKey, 1000000, 99, 0, 99, 1000,
   1000, 500, 10, 0, 1000, 10000000, 49000, 0, 0, 0,
   600000, 600000, 750000, 750000, 800000000, 800000000, Percolator.K_ZERO + 10000000,
   Percolator.K_ZERO, 0, 0, 1, 500, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0⟩

def gC2HT : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 1, 15001, gDexKey, gTakerOwnerKey, 515799, 15001, 30001, ⟨0, 0, 0, 0⟩⟩

def gC2HL : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 2, 0, gDexKey, gLpOwnerKey, 10012700, 0, 0, gMatcherCtxKey⟩

def gC2LT : Leg :=
  ⟨1, SIDE_LONG, 0, 0, 1, gMktKey, 250000, Percolator.K_ZERO + 10000000, 0, 10001, 20001, 100, 10001⟩

def gC2LL : Leg := zeroLeg

theorem gC2_eq_postTrade :
    gC2D0 = postTradeDex gD0Val gC1M0 gC1HT gC1HL gC1LT gC1LL ∧
    gC2M0 = postTradeMkt gC1M0 gC1HT gC1HL gC1LT gC1LL 200000 ∧
    gC2HT = postTradeHdrL gC1M0 gC1HT gC1HL gC1LT gC1LL 200000 999000 100 ∧
    gC2HL = postTradeHdrS gC1M0 gC1HT gC1HL gC1LT gC1LL 200000 999000 100 ∧
    gC2LT = postTradeLegL gC1M0 gC1HT gC1HL gC1LT gC1LL 200000 100 ∧
    gC2LL = postTradeLegS gC1M0 gC1HT gC1HL gC1LT gC1LL 200000 100 := by
  decide

def gC2Offer : MatcherOffer :=
  ⟨1, gIxPtrV, gMktArrV, gMcDataV, gArgsBufV, gMkt1AccV, 4, 0, 200000, 0⟩

def gC2DexByte (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte (MAGIC_DEX.toUInt64 ||| ((6 : UInt64) <<< 48)) r
  else if off < 40 then gPubByte gMintKey (off - 8)
  else if off < 72 then gPubByte gVaultKey (off - 40)
  else if q == 9 then u64Byte 2 r
  else if q == 10 then u64Byte 3 r
  else if q == 11 then u64Byte 20000000 r
  else if q == 12 then u64Byte 19001000 r
  else if q == 14 then u64Byte 49000 r
  else 0

def gC2MktByte (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte MAGIC_MARKET.toUInt64 r
  else if q == 1 then u64Byte 1 r
  else if off < 48 then gPubByte gDexKey (off - 16)
  else if off < 80 then gPubByte gOracleKey (off - 48)
  else if q == 10 then u64Byte 1000000 r
  else if q == 11 || q == 13 then u64Byte 99 r
  else if q == 14 || q == 16 || q == 20 then u64Byte 1000 r
  else if q == 17 || q == 37 then u64Byte 500 r
  else if q == 18 then u64Byte 10 r
  else if q == 21 then u64Byte 10000000 r
  else if q == 22 then u64Byte 49000 r
  else if q == 26 || q == 27 then u64Byte 600000 r
  else if q == 28 || q == 29 then u64Byte 750000 r
  else if q == 30 || q == 31 then u64Byte 800000000 r
  else if q == 32 then u64Byte (Percolator.K_ZERO + 10000000) r
  else if q == 33 then u64Byte Percolator.K_ZERO r
  else if q == 36 then u64Byte 1 r
  else 0

def gC2TakerByte (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) r
  else if q == 1 then u64Byte 1 r
  else if q == 2 then u64Byte 15001 r
  else if off < 56 then gPubByte gDexKey (off - 24)
  else if off < 88 then gPubByte gTakerOwnerKey (off - 56)
  else if q == 11 then u64Byte 515799 r
  else if q == 12 then u64Byte 15001 r
  else if q == 13 then u64Byte 30001 r
  else if off < 144 then 0
  else if off < 248 then
    let o := off - 144
    let ql := o / 8
    if ql == 7 then u64Byte (Percolator.K_ZERO + 10000000) (o % 8)
    else gLegByte 1 gMktKey SIDE_LONG 250000 0 10001 20001 10001 o
  else if off < 352 then gLegByte 2 gMkt2Key SIDE_LONG 100000 0 5000 10000 5000 (off - 248)
  else 0

def gC2LpByte (off : Nat) : UInt8 :=
  let q := off / 8
  let r := off % 8
  if q == 0 then u64Byte (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) r
  else if q == 1 then u64Byte 2 r
  else if q == 2 then 0
  else if off < 56 then gPubByte gDexKey (off - 24)
  else if off < 88 then gPubByte gLpOwnerKey (off - 56)
  else if q == 11 then u64Byte 10012700 r
  else if off >= 112 && off < 144 then gPubByte gMatcherCtxKey (off - 112)
  else 0

/-- Serialized Tx 2 transaction state with the exact post-Tx-1 accounts (`Dex`, `Market 1`,
    `Taker`, `LP`, all 8 legs of both portfolios) and Op 23 `mode = 4, takerIsLong = 0, maxQty = 200_000`. -/
def gStateCaseC2Canon : SvmState :=
  let s0 := gBuildFastTx gC2MktByte gC2TakerByte gC2LpByte 4 0 200000
  { s0 with mem := fun a =>
      if ACC_MEM_LO.toNat + 8 ≤ a.toNat ∧ a.toNat < ACC_MEM_LO.toNat + 10480 then
        gAcctByte gDexKey gProgId false true false 136 gC2DexByte (a.toNat - (ACC_MEM_LO.toNat + 8))
      else s0.mem a }

def gBuildSettledTail {s0 : SvmState} {off : MatcherOffer} {px fq : UInt64}
    {M0 : Market} {HT HL : PortfolioHeader} {LT LL : Leg}
    (B : gPrefixBundle s0 off px fq M0 HT HL LT LL)
    (hCnt : off.k = 1) (hMode : off.mode = 1) (hSide : off.takerIsLong = 1)
    (hMc : off.mcData = gMcDataV) (hMkt : off.mkt = gMkt1AccV) (hArgs : off.argsBuf = gArgsBufV) :
    SettledMatcherTailReady (gFrontOf s0) (gStateCOf s0) px fq :=
  { sLoop := gStateLOf s0, sCore := gStateCoreOf s0 off px fq, offer := off, setup := B.setup
    frame := fun x hx =>
      (TypedVaultLpOracleAmmHandler.matcherBackSetup_above_stack_mem
        (B.spC.symm ▸ by decide) (B.spC.symm ▸ by decide)
        (B.fEq.2.2.2.2.1.symm ▸ by decide) B.setup).1 x
        (Nat.le_of_not_lt fun hlt => hx (Or.inl hlt))
    read := B.read, count := hCnt, modeOk := Or.inl hMode, context := hMc.trans B.fEq.2.2.2.1.symm
    write := B.write
    quad := by
      rw [hMode, hSide, B.fEq.1, B.fEq.2.1, B.fEq.2.2.1, hMkt]
      exact gQuadFrame_tkLp
    stackLe := B.spL.symm ▸ B.spC.symm ▸ by decide
    room := ⟨B.spL.symm ▸ by decide, B.spL.symm ▸ by decide⟩
    align := B.spL.symm ▸ by decide
    slot := B.slotL.trans B.slotC.symm
    argsBound := hArgs.symm ▸ B.spC.symm ▸ by decide
    argsBase := hArgs.symm ▸ B.spC.symm ▸ by decide
    ctxAbove := B.spC.symm ▸ B.fEq.2.2.2.2.1.symm ▸ by decide
    ctxHi := B.fEq.2.2.2.2.1.symm ▸ by decide }

/-- All Tx 2 prefix + pre-Core equalities (with post-Tx-1 `gC2D0` instead of `gD0Val`). -/
def gC2PrefixPropAux (s0 : SvmState) (off : MatcherOffer) (px fq : UInt64)
    (f : MatcherFront) (sM sC sL sK : SvmState) : Prop :=
  ((match parseIxOnly ACC_MEM_LO s0 with
    | .ok (_, _, ix, _) _ => decide (1 ≤ ix.len.toNat) && (s0.readU8 ix.ptr == 23) | _ => false) = true) ∧
  ((match matcherFront ACC_MEM_LO s0 with | .ok _ _ => true | _ => false) = true) ∧
  ((match sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM with
    | .ok rc _ => rc == 0 | _ => false) = true) ∧
  (sC.readU32 (f.mcData + AmmOff.magic) = MAGIC_MRET ∧ sC.readU32 (f.mcData + AmmOff.status) = 0 ∧
    sC.readU64 (f.mcData + AmmOff.seq) = f.reqSeq ∧ sC.stackSp = 12884901056 ∧ sC.slot = 100) ∧
  ((match matcherBackSetup f sC with | .ok _ _ => true | _ => false) = true) ∧
  ((match matcherOfferWrite off px fq sL with | .ok _ _ => true | _ => false) = true) ∧
  (f.dData = gDDataV ∧ f.takerData = gTakerDataV ∧ f.lpData = gLpDataV ∧
    f.mcData = gMcDataV ∧ f.ctxBuf = gCtxBufV ∧ f.mktArr = gMktArrV ∧ f.k = 1) ∧
  (sL.stackSp = gArgsBufV ∧ sL.slot = 100 ∧
    sL.readU64 (gCtxBufV + 0) = gIxPtrV ∧ sL.readU64 (gCtxBufV + 8) = gMktArrV ∧
    sL.readU64 (gCtxBufV + 16) = gMcDataV ∧ sL.readU64 (gCtxBufV + 24) = 1 ∧
    sL.readU64 (gCtxBufV + 32) = gArgsBufV ∧ sL.readU64 (gMktArrV + 0 * 8) = gMkt1AccV ∧
    sL.readU8 (gIxPtrV + (2 + 0 * 18)) = off.mode ∧ sL.readU8 (gIxPtrV + (2 + 0 * 18 + 1)) = off.takerIsLong ∧
    sL.readU64 (gIxPtrV + (2 + 0 * 18 + 2)) = off.maxQty ∧ sL.readU64 (gIxPtrV + (2 + 0 * 18 + 10)) = off.limitPrice ∧
    sL.readU64 (gMcDataV + 16 + 0 * 16 + 0) = px ∧ sL.readU64 (gMcDataV + 16 + 0 * 16 + 8) = fq) ∧
  (sK.stackSp = gArgsBufV ∧ sK.slot = 100 ∧
    sK.readU64 (gArgsBufV + TradeArgs.mktKeyOff) = gMkt1KeyV ∧ sK.readU8 (gArgsBufV + TradeArgs.allowWideCloseOff) = 0 ∧
    sK.readU64 (gArgsBufV + TradeArgs.qtyOff) = fq ∧ sK.readU64 (gArgsBufV + TradeArgs.execPriceOff) = px ∧
    sK.readU64 (gArgsBufV + TradeArgs.freshCtxOff) = gFreshCtxV) ∧
  (Dex.read sK gDDataV = gC2D0 ∧ Market.read sK gMkt1DataV = gC2M0 ∧
    PortfolioHeader.read sK gTakerDataV = gC2HT ∧ PortfolioHeader.read sK gLpDataV = gC2HL ∧
    Leg.read sK (legPtrAt gTakerDataV 0) = gC2LT ∧ Leg.read sK (legPtrAt gTakerDataV 1) = gSibVal ∧
    Leg.read s0 (legPtrAt gTakerDataV 1) = gSibVal ∧ Leg.read sK (legPtrAt gLpDataV 0) = gC2LL) ∧
  (Leg.read sK (legPtrAt gTakerDataV 2) = zeroLeg ∧ Leg.read sK (legPtrAt gTakerDataV 3) = zeroLeg ∧
    Leg.read sK (legPtrAt gTakerDataV 4) = zeroLeg ∧ Leg.read sK (legPtrAt gTakerDataV 5) = zeroLeg ∧
    Leg.read sK (legPtrAt gTakerDataV 6) = zeroLeg ∧ Leg.read sK (legPtrAt gTakerDataV 7) = zeroLeg) ∧
  ((Leg.read sK (legPtrAt gLpDataV 1)).active = 0 ∧ (Leg.read sK (legPtrAt gLpDataV 2)).active = 0 ∧
    (Leg.read sK (legPtrAt gLpDataV 3)).active = 0 ∧ (Leg.read sK (legPtrAt gLpDataV 4)).active = 0 ∧
    (Leg.read sK (legPtrAt gLpDataV 5)).active = 0 ∧ (Leg.read sK (legPtrAt gLpDataV 6)).active = 0 ∧
    (Leg.read sK (legPtrAt gLpDataV 7)).active = 0) ∧
  gStaticEnv sK ∧
  (sC.readU64 (gMcDataV + AmmOff.quotesBase) = px ∧ sC.readU64 (gMcDataV + AmmOff.quotesBase + 8) = fq)

def gC2PrefixProp : Prop :=
  gC2PrefixPropAux gStateCaseC2Canon gC2Offer 996900 200000
    (gFrontOf gStateCaseC2Canon) (gStateMOf gStateCaseC2Canon) (gStateCOf gStateCaseC2Canon)
    (gStateLOf gStateCaseC2Canon) (gStateCoreOf gStateCaseC2Canon gC2Offer 996900 200000)

/-- Every account (`Dex`, `Market 1`, `Taker`, `LP`, all 8 legs of both) of `gStateCaseC2Canon`
    matches the exact post-Tx-1 values (`gC2D0`, `gC2M0`, `gC2HT`, `gC2HL`, `gC2LT`, `gC2LL`). -/
theorem gC2Canon_accounts :
    Dex.read gStateCaseC2Canon gDDataV = gC2D0 ∧
    Market.read gStateCaseC2Canon gMkt1DataV = gC2M0 ∧
    PortfolioHeader.read gStateCaseC2Canon gTakerDataV = gC2HT ∧
    PortfolioHeader.read gStateCaseC2Canon gLpDataV = gC2HL ∧
    Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV 0) = gC2LT ∧
    Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV 1) = gSibVal ∧
    Leg.read gStateCaseC2Canon (legPtrAt gLpDataV 0) = gC2LL ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → j ≠ 1 →
      Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV j) = zeroLeg) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      Leg.read gStateCaseC2Canon (legPtrAt gLpDataV j) = zeroLeg) := by
  have h0 : Dex.read gStateCaseC2Canon gDDataV = gC2D0 ∧
      Market.read gStateCaseC2Canon gMkt1DataV = gC2M0 ∧
      PortfolioHeader.read gStateCaseC2Canon gTakerDataV = gC2HT ∧
      PortfolioHeader.read gStateCaseC2Canon gLpDataV = gC2HL ∧
      Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV 0) = gC2LT ∧
      Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV 1) = gSibVal ∧
      Leg.read gStateCaseC2Canon (legPtrAt gLpDataV 0) = gC2LL := by
    decide +kernel
  have hTk : ∀ j : Fin 8, j.val ≠ 0 → j.val ≠ 1 →
      Leg.read gStateCaseC2Canon (legPtrAt gTakerDataV (UInt64.ofNat j.val)) = zeroLeg := by
    decide +kernel
  have hLp : ∀ j : Fin 8, j.val ≠ 0 →
      Leg.read gStateCaseC2Canon (legPtrAt gLpDataV (UInt64.ofNat j.val)) = zeroLeg := by
    decide +kernel
  refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2,
    fun j hj h0' h1' => ?_, fun j hj h0' => ?_⟩
  · have hEq : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
    rw [← hEq]
    exact hTk ⟨j.toNat, hj⟩ (fun h => h0' (UInt64.toNat_inj.mp h)) (fun h => h1' (UInt64.toNat_inj.mp h))
  · have hEq : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
    rw [← hEq]
    exact hLp ⟨j.toNat, hj⟩ (fun h => h0' (UInt64.toNat_inj.mp h))

end Percolator.Verify.TypedOp23LpGrowWitnessCSteps

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessCSteps."
