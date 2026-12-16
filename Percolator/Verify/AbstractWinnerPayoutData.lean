import Percolator.Verify.TypedWinnerPayoutSetup
import Percolator.Verify.TypedWinnerPayoutBytes
import Percolator.Verify.TypedExactTrace
import Percolator.Verify.TypedMarketCreateRules
import LeanSVM.Verify.Hygiene

/-!
Exact Stage 1 / Stage A trace predicates and creation-compatible concrete `concreteTypedWorld`
fixture (`wKeys`, `wChain`, `wMktAcct`, `wMkt_creation_valid`, `wDepSpl`, `wVltPda`, `wSigOf`)
for the 7-transaction `Core.dispatch` winner payout witness (`principal = 1000`, `qty = POS_SCALE`,
`p0 = 1000 -> p1 = 1020`, `openFee = 10`, `realisedPnL = 20`, `payout = 1010`).
-/

namespace Percolator.Verify.AbstractWinnerPayoutData

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedDepositStep Percolator.Verify.TypedOracleChain
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.AbstractTradeOpenCore
open Percolator.Verify.TypedTradeCloseStep Percolator.Verify.TypedWinnerPayoutSetup
open Percolator.Verify.TypedWinnerPayoutBytes Percolator.Verify.TypedExactTrace
open Percolator.Verify.TypedMarketCreateRules Percolator.Verify.AbstractCoreExactRules

def Stage1Trace (K : WinnerStoryKeys) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop) (principal qty p0 p1 : UInt64) (c0 c3 : Chain) : Prop :=
  ∃ c1 c2 c2t,
    CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      (depositMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey K.tokProgKey)
      [K.ownerWKey] (depositIx principal) IxOp.depositCollateral c0 c1 ∧
    CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      (tradeMetas K.dexKey K.mktKey K.pflWKey K.ownerWKey K.pflSKey K.ownerSKey)
      [K.ownerWKey, K.ownerSKey] (tradeIx 0 qty p0) IxOp.trade c1 c2 ∧
    CompiledTickStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c2 c2t ∧
    CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      (updateOracleMetas K.mktKey K.oracleKey) [K.oracleKey] (updateOracleIx p1)
      IxOp.updateOracle c2t c3

theorem Stage1Trace.toAT {K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    principal qty p0 p1 c0 c3}
    (h : Stage1Trace K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      principal qty p0 p1 c0 c3) :
    AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 c3 := by
  obtain ⟨_, _, _, h1, h2, hT, h3⟩ := h
  exact h1.toAT.trans (h2.toAT.trans (hT.toAT.trans h3.toAT))

def StageATrace (K : WinnerStoryKeys) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop) (principal qty p0 p1 : UInt64) (c0 cClose : Chain) : Prop :=
  ∃ c3,
    Stage1Trace K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      principal qty p0 p1 c0 c3 ∧
    CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      (tradeMetas K.dexKey K.mktKey K.pflWKey K.ownerWKey K.pflCKey K.ownerCKey)
      [K.ownerWKey, K.ownerCKey] (tradeIx 2 qty p1) IxOp.trade c3 cClose

theorem StageATrace.toAT {K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    principal qty p0 p1 c0 cClose}
    (h : StageATrace K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      principal qty p0 p1 c0 cClose) :
    AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cClose := by
  obtain ⟨_, h1, h4⟩ := h
  exact h1.toAT.trans h4.toAT

def wOracle : Pubkey := ⟨1, 0, 0, 0⟩
def wMkt : Pubkey := ⟨2, 0, 0, 0⟩
def wOwnerW : Pubkey := ⟨3, 0, 0, 0⟩
def wOwnerS : Pubkey := ⟨4, 0, 0, 0⟩
def wOwnerC : Pubkey := ⟨5, 0, 0, 0⟩
def wPflW : Pubkey := ⟨6, 0, 0, 0⟩
def wPflS : Pubkey := ⟨7, 0, 0, 0⟩
def wPflC : Pubkey := ⟨8, 0, 0, 0⟩
def wTokW : Pubkey := ⟨9, 0, 0, 0⟩
def wMint : Pubkey := ⟨10, 0, 0, 0⟩
def wRewardRecip : Pubkey := ⟨11, 0, 0, 0⟩

def wKeys : WinnerStoryKeys :=
  { pid := concreteTypedWorld.progId, dexKey := concreteTypedWorld.dexKey, mktKey := wMkt
    oracleKey := wOracle, pflWKey := wPflW, ownerWKey := wOwnerW, pflSKey := wPflS
    ownerSKey := wOwnerS, pflCKey := wPflC, ownerCKey := wOwnerC, tokWKey := wTokW
    mintKey := wMint, vaultKey := concreteTypedWorld.vaultKey, tokProgKey := splTokenProgId }

def wDexData : ByteArray :=
  wSparse 136 (wU32 Dex.magicOff.toNat MAGIC_DEX ++ wPk Dex.quoteMintOff.toNat wMint ++
    wPk Dex.vaultPdaOff.toNat concreteTypedWorld.vaultKey ++ [(Dex.vaultBumpOff.toNat, 255)] ++
    wU64 Dex.vaultBalanceOff.toNat 1000 ++ wU64 Dex.totalCapitalOff.toNat 1000)

def wMktData : ByteArray :=
  wSparse 464 (wU32 Market.magicOff.toNat MAGIC_MARKET ++
    wPk Market.dexOff.toNat concreteTypedWorld.dexKey ++ wPk Market.oracleAuthOff.toNat wOracle ++
    wU64 Market.marketIdOff.toNat 1 ++ wU64 Market.markPriceOff.toNat 1000 ++
    wU64 Market.lastOracleSlotOff.toNat 1 ++ wU64 Market.maxStalenessOff.toNat 10 ++
    wU64 Market.imBpsOff.toNat 2800 ++ wU64 Market.mmBpsOff.toNat 2200 ++
    wU64 Market.tradeFeeBpsOff.toNat 100 ++ wU64 Market.maxMoveBpsOff.toNat 400 ++
    wU64 Market.maxOiOff.toNat 10000000 ++ wU64 Market.kLongOff.toNat K_ZERO ++
    wU64 Market.kShortOff.toNat K_ZERO ++ wU64 Market.adlLongOff.toNat ADL_ONE ++
    wU64 Market.adlShortOff.toNat ADL_ONE ++ wU64 Market.minMmOff.toNat 1 ++
    wPk Market.rewardRecipientOff.toNat wRewardRecip)

def wPflData (owner : Pubkey) (cap : UInt64) : ByteArray :=
  wSparse 976 (wPflCells concreteTypedWorld.dexKey owner cap)

def wTokData (auth : Pubkey) (amt : UInt64) : ByteArray :=
  wSparse 165 (wPk 0 wMint ++ wPk 32 auth ++ wU64 64 amt ++ [(108, 1)])

def wMintData : ByteArray := wSparse 82 [(45, 1)]

def wDexAcct : ChainAcct := ⟨wKeys.dexKey, wKeys.pid, 1, wDexData, false⟩
def wMktAcct : ChainAcct := ⟨wKeys.mktKey, wKeys.pid, 1, wMktData, false⟩
def wPflWAcct : ChainAcct := ⟨wKeys.pflWKey, wKeys.pid, 1, wPflData wOwnerW 0, false⟩
def wPflSAcct : ChainAcct := ⟨wKeys.pflSKey, wKeys.pid, 1, wPflData wOwnerS 500, false⟩
def wPflCAcct : ChainAcct := ⟨wKeys.pflCKey, wKeys.pid, 1, wPflData wOwnerC 500, false⟩
def wTokWAcct : ChainAcct := ⟨wKeys.tokWKey, splTokenProgId, 1, wTokData wOwnerW 2000, false⟩
def wMintAcct : ChainAcct := ⟨wKeys.mintKey, splTokenProgId, 1, wMintData, false⟩
def wVltAcct : ChainAcct := ⟨wKeys.vaultKey, splTokenProgId, 1, wTokData wKeys.vaultKey 1000, false⟩

private def wAccts : List ChainAcct :=
  [wDexAcct, wMktAcct, wPflWAcct, wPflSAcct, wPflCAcct, wTokWAcct, wMintAcct, wVltAcct]

def wChain : Chain where
  slot := 1
  accts := fun k => wAccts.find? (fun a => a.key == k)
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

def wDexRec : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 255, decimals := 0, allowFreeze := 0
    quoteMint := wMint, vaultPda := concreteTypedWorld.vaultKey, nextMarketId := 0
    nextPortfolioId := 0, vaultBalance := 1000, totalCapital := 1000, totalInsurance := 0
    totalResidual := 0, totalRewards := 0, totalBuffer := 0 }

def wMktRec : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0, marketId := 1
    dex := concreteTypedWorld.dexKey, oracleAuth := wOracle, markPrice := 1000
    lastOracleSlot := 1, windDownSlot := 0, exitWindow := 0, maxStaleness := 10
    imBps := 2800, mmBps := 2200, liqFeeBps := 0, tradeFeeBps := 100, maxMoveBps := 400
    maxOi := 10000000, realizedPool := 0, insurance := 0, totalPosPnl := 0
    totalInsShares := 0, oiLong := 0, oiShort := 0, rawBasisLong := 0, rawBasisShort := 0
    adlLong := ADL_ONE, adlShort := ADL_ONE, kLong := K_ZERO, kShort := K_ZERO
    resolvedNum := 0, resolvedDen := 0, activeLegs := 0, minMm := 1, rewardAccrued := 0
    rewardRecipient := wRewardRecip, fundingCfg := 0, premiumEwma := 0, insFronted := 0
    insuranceAuth := Pubkey.zero, buffer := 0, bufferAuth := Pubkey.zero, cumFronted := 0
    cumRepaid := 0, cumBadDebtPaid := 0 }

def wPflRec (owner : Pubkey) (cap : UInt64) : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 0, portfolioId := 0, totalLockedMm := 0
    dex := concreteTypedWorld.dexKey, owner := owner, capital := cap, totalMm := 0
    totalIm := 0, matcherCtx := Pubkey.zero }

def wD1Rec : Dex := { wDexRec with vaultBalance := 2000, totalCapital := 2000 }
def wM2Rec : Market := openedMkt wMktRec POS_SCALE 10
def wM3Rec : Market :=
  { wM2Rec with kLong := K_ZERO + 20 * K_SCALE, kShort := K_ZERO - 20 * K_SCALE
                markPrice := 1020, lastOracleSlot := 2 }
def wD4Rec : Dex := { wDexRec with vaultBalance := 2000, totalCapital := 1969, totalRewards := 31 }
def wHW4Rec : PortfolioHeader := { wPflRec wOwnerW 0 with capital := 990 }
def wLW4Rec : Leg :=
  { zeroLeg with active := 1, postOracle := 1, marketId := 1, market := wMkt
                 entryK := K_ZERO + 20 * K_SCALE, posPnl := 20, lastRefreshSlot := 2 }
def wM4Rec : Market :=
  { wMktRec with markPrice := 1020, lastOracleSlot := 2, totalPosPnl := 20, oiLong := POS_SCALE
                 oiShort := POS_SCALE, rawBasisLong := POS_SCALE, rawBasisShort := POS_SCALE
                 kLong := K_ZERO + 20 * K_SCALE, kShort := K_ZERO - 20 * K_SCALE
                 activeLegs := 2, rewardAccrued := 31 }
def wHS2Rec : PortfolioHeader :=
  { wPflRec wOwnerS 500 with capital := 270, totalMm := 220, totalIm := 280, totalLockedMm := 220 }
def wLS2Rec : Leg :=
  { zeroLeg with active := 1, side := SIDE_SHORT, postOracle := 1, marketId := 1, market := wMkt
                 rawBasis := POS_SCALE, entryK := K_ZERO, cachedMm := 220, cachedIm := 280
                 lastRefreshSlot := 1, lockedMm := 220 }

theorem wDex_read : Dex.readBytes wDexAcct.data = wDexRec := by decide +kernel
theorem wMkt_read : Market.readBytes wMktAcct.data = wMktRec := by decide +kernel
theorem wPflW_read : PortfolioHeader.readBytes wPflWAcct.data = wPflRec wOwnerW 0 :=
  (wPfl_hdr_eq concreteTypedWorld.dexKey wOwnerW 0).trans (by decide +kernel)
theorem wPflS_read : PortfolioHeader.readBytes wPflSAcct.data = wPflRec wOwnerS 500 :=
  (wPfl_hdr_eq concreteTypedWorld.dexKey wOwnerS 500).trans (by decide +kernel)
theorem wPflC_read : PortfolioHeader.readBytes wPflCAcct.data = wPflRec wOwnerC 500 :=
  (wPfl_hdr_eq concreteTypedWorld.dexKey wOwnerC 500).trans (by decide +kernel)
theorem wTokW_spl : wTokWAcct.splAmount = 2000 := by decide +kernel
theorem wVlt_spl : wVltAcct.splAmount = 1000 := by decide +kernel

theorem wDistinct :
    [wKeys.dexKey, wKeys.mktKey, wKeys.oracleKey, wKeys.pflWKey, wKeys.ownerWKey,
     wKeys.pflSKey, wKeys.ownerSKey, wKeys.pflCKey, wKeys.ownerCKey,
     wKeys.tokWKey, wKeys.mintKey, wKeys.vaultKey, wKeys.tokProgKey].Nodup := by
  decide

theorem wChain_accts :
    wChain.accts wKeys.dexKey = some wDexAcct ∧ wChain.accts wKeys.mktKey = some wMktAcct ∧
    wChain.accts wKeys.pflWKey = some wPflWAcct ∧ wChain.accts wKeys.pflSKey = some wPflSAcct ∧
    wChain.accts wKeys.pflCKey = some wPflCAcct ∧ wChain.accts wKeys.tokWKey = some wTokWAcct ∧
    wChain.accts wKeys.mintKey = some wMintAcct ∧ wChain.accts wKeys.vaultKey = some wVltAcct := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rfl

theorem wCdb0 : ChainDataBounded wChain := by
  intro k a ha
  change wAccts.find? (fun x => x.key == k) = some a at ha
  simp only [wAccts, List.find?] at ha
  repeat' split at ha
  all_goals cases ha
  all_goals exact (wSparse_size _ _).symm ▸ (by decide)

theorem wMkt_creation_valid :
    let M := Market.readBytes wMktAcct.data
    CreateMarketBounds M ∧
    0 < M.minMm.toNat ∧ M.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
    (0 < M.tradeFeeBps.toNat → M.rewardRecipient ≠ Pubkey.zero) ∧
    0 < M.markPrice.toNat ∧ M.markPrice.toNat ≤ MAX_PRICE.toNat ∧
    M.tradeFeeBps.toNat ≤ 1000 ∧ 0 < M.maxOi.toNat ∧ M.maxOi.toNat ≤ MAX_OI.toNat ∧
    M.fundingCfg = 0 ∧
    (M.maxOi.toNat * M.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤
      MAX_MKT_NOTIONAL.toNat := by
  dsimp only [CreateMarketBounds, k5MoveBps, liqAtP5]
  rw [wMkt_read]
  decide

theorem wDepSpl :
    DepositSplFacts wKeys.dexKey wKeys.mintKey wKeys.vaultKey wKeys.tokProgKey wKeys.ownerWKey
      wDexAcct wTokWAcct wMintAcct wVltAcct 1000 :=
  ⟨by decide, rfl, wDex_read ▸ rfl, wDex_read ▸ rfl, ⟨rfl, rfl, rfl⟩,
    ⟨wSparse_size 165 _, wSparse_size 82 _, wSparse_size 165 _⟩,
    by decide +kernel, wDex_read.symm ▸ by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
    wTokW_spl.symm ▸ by decide, wVlt_spl.symm ▸ by decide⟩

theorem wVltPda :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT wKeys.dexKey (Dex.readBytes wDexAcct.data).vaultBump)
      (pubkeyToBytes wKeys.pid) = pubkeyToBytes wKeys.vaultKey ∧
    ConcreteIsOffCurvePda wKeys.vaultKey ∧ byteArrayReadPubkey wVltAcct.data 32 = wKeys.vaultKey ∧
    (byteArrayReadU32 wVltAcct.data 72 = 1 → byteArrayReadPubkey wVltAcct.data 76 ≠ wKeys.vaultKey) :=
  ⟨wDex_read ▸ concreteTypedWorld.hVaultDerived, concreteTypedWorld.hVaultOff,
    by decide +kernel, fun h => absurd h (by decide +kernel)⟩

theorem wSigOf {k : Pubkey} (hNe : k ≠ concreteTypedWorld.vaultKey := by decide +kernel)
    (hOn : ¬ ConcreteIsOffCurvePda k := by
      unfold ConcreteIsOffCurvePda
      decide +kernel) :
    concreteTypedWorld.allowedSigners k ∧ ¬ concreteTypedWorld.isOffCurve k := ⟨hNe, hOn⟩

end Percolator.Verify.AbstractWinnerPayoutData

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerPayoutData."
