import Percolator.Verify.AbstractWinnerFrontedMultiLegChain
import Percolator.Verify.AbstractWinnerFrontedHarness
import LeanSVM.Verify.Hygiene

/-!
Shared concrete record values, `OpenSiblingLegsPre` builder, `WitnessMath` arithmetic bundle, and
pointer-arithmetic helpers reused by all three fronting-enabled concrete non-vacuity witnesses
(Issue #162 1-leg Long, Issue #168 2-leg Long, and Issue #168 2-leg Short).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerFrontedWitnessBase

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WitnessAuto LeanSVM.Verify.HandlerAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.AbstractReduceOnlyCoreHelpers
open Percolator.Verify.AbstractReduceOnlyGuard Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.AbstractOp23SettledHyps
open Percolator.Verify.AbstractLiveRefresh Percolator.Verify.AbstractWithdrawOpenMultiLeg
open Percolator.Verify.AbstractWinnerFrontedOp23Core Percolator.Verify.AbstractWinnerFrontedOp23
open Percolator.Verify.AbstractWinnerFrontedSetup Percolator.Verify.AbstractWinnerFrontedDirectChain
open Percolator.Verify.AbstractWinnerFrontedFixture Percolator.Verify.AbstractWinnerFrontedHarness

def mkDexVal (nextMkt vltBal totCap totIns : UInt64) : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 255, decimals := 0, allowFreeze := 0
    quoteMint := fMintKey, vaultPda := fVaultKey, nextMarketId := nextMkt, nextPortfolioId := 3
    vaultBalance := vltBal, totalCapital := totCap, totalInsurance := totIns
    totalResidual := 0, totalRewards := 0, totalBuffer := 0 }

def fD0Val : Dex := mkDexVal 2 610000 600000 10000
def mD0Val : Dex := mkDexVal 3 670000 650000 20000

def mkMktVal (kL kS : UInt64) : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 5000, marketId := 1
    dex := fDexKey, oracleAuth := fOracleKey, markPrice := 1000000, lastOracleSlot := 99
    windDownSlot := 0, exitWindow := 100, maxStaleness := 1000, imBps := 1000, mmBps := 500
    liqFeeBps := 0, tradeFeeBps := 0, maxMoveBps := 1000, maxOi := 10000000
    realizedPool := 0, insurance := 10000, totalPosPnl := 0, totalInsShares := 0
    oiLong := 1000000, oiShort := 1000000, rawBasisLong := 1000000, rawBasisShort := 1000000
    adlLong := ADL_ONE, adlShort := ADL_ONE, kLong := kL, kShort := kS
    resolvedNum := 0, resolvedDen := 0, activeLegs := 2, minMm := 1000, rewardAccrued := 0
    rewardRecipient := fRewardRecip, fundingCfg := 0, premiumEwma := 0, insFronted := 10000
    insuranceAuth := Pubkey.zero, buffer := 0, bufferAuth := Pubkey.zero, cumFronted := 10000
    cumRepaid := 0, cumBadDebtPaid := 0 }

def fM0Val : Market := mkMktVal (K_ZERO + 50000000) (K_ZERO - 50000000)
def sM0Val : Market := mkMktVal (K_ZERO - 50000000) (K_ZERO + 50000000)

def fHL0Val : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 1, portfolioId := 1, totalLockedMm := 50000
    dex := fDexKey, owner := fOwnerWKey, capital := 200000, totalMm := 50000
    totalIm := 100000, matcherCtx := Pubkey.zero }

def mHL0Val : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 2, portfolioId := 1, totalLockedMm := 100000
    dex := fDexKey, owner := fOwnerWKey, capital := 200000, totalMm := 100000
    totalIm := 200000, matcherCtx := Pubkey.zero }

def fHS0Val : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 1, portfolioId := 2, totalLockedMm := 50000
    dex := fDexKey, owner := fLpOwnerKey, capital := 300000, totalMm := 50000
    totalIm := 100000, matcherCtx := fMatcherCtxKey }

def fLegVal (side : UInt8) : Leg :=
  { active := 1, side := side, bankruptMark := 0, postOracle := 0, marketId := 1
    market := fMktKey, rawBasis := 1000000, entryK := K_ZERO, posPnl := 0
    cachedMm := 50000, cachedIm := 100000, lastRefreshSlot := 100, lockedMm := 50000 }

def fLL0Val : Leg := fLegVal SIDE_LONG
def fLS0Val : Leg := fLegVal SIDE_SHORT

/-- Reusable `b.nonDup` witness from 8 `decide +kernel` checks. -/
theorem mkNonDup8 {c0 : Chain} {ix : ByteArray}
    (b : TxSlotBundle c0 fMetas23 [fOwnerWKey] ix fProgId 8)
    (h0 : b.nonDup ⟨0, by decide⟩ = true) (h1 : b.nonDup ⟨1, by decide⟩ = true)
    (h2 : b.nonDup ⟨2, by decide⟩ = true) (h3 : b.nonDup ⟨3, by decide⟩ = true)
    (h4 : b.nonDup ⟨4, by decide⟩ = true) (h5 : b.nonDup ⟨5, by decide⟩ = true)
    (h6 : b.nonDup ⟨6, by decide⟩ = true) (h7 : b.nonDup ⟨7, by decide⟩ = true) :
    ∀ i : Fin 8, b.nonDup i = true := by
  intro ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7

/-- Reusable `OpenSiblingLegsPre` builder for 2-leg portfolios with ETH in slot 1 and slots 2..7 empty. -/
theorem mkOpenSibs {c0 : Chain} {fW0 : ChainAcct}
    (hSlot : c0.slot = 100) (hEth : c0.accts mEthMktKey = some mEthMktAcct)
    (h1 :
      let l := portfolioLayout.readSlotBytes fW0.data 1
      let M := Market.readBytes mEthMktAcct.data
      l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = mEthMktKey ∧
      l.lastRefreshSlot = 100 ∧ l.bankruptMark = 0 ∧
      l.cachedMm.toNat ≤ l.lockedMm.toNat ∧
      l.cachedMm.toNat = newMarginNat l M M.mmBps ∧
      l.cachedIm.toNat = newMarginNat l M M.imBps ∧
      l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ 100 ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
      LiveMarginFits l M ∧
      (if (100 : UInt64) ≥ M.lastOracleSlot then (100 : UInt64) - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
      M.status = STATUS_ACTIVE)
    (hEmpty : ∀ j, 2 ≤ j → j < 8 → (portfolioLayout.readSlotBytes fW0.data j).active = 0) :
    OpenSiblingLegsPre c0 fKeys fW0 0 [mEthMktKey] (fun _ => mEthMktAcct) := by
  refine ⟨by decide, by decide, ?_, fun _ _ => rfl,
    fun _ _ => (by decide +kernel : mEthMktAcct.data.size = Market.size.toNat),
    fun _ _ => (by decide +kernel : (Market.readBytes mEthMktAcct.data).magic = MAGIC_MARKET), ?_⟩
  · intro r hr
    have hr0 : r = 0 := by
      simp at hr
      omega
    subst hr0
    exact hEth
  · intro ⟨n, hn⟩ hNe
    dsimp only at hNe
    have h0 : (0 : UInt64).toNat = 0 := rfl
    by_cases h1n : n = 1
    · subst h1n
      exact Or.inr (Or.inr ⟨⟨0, by decide⟩, hSlot.symm ▸ h1⟩)
    · exact Or.inl (hEmpty n (by omega) hn)

/-- Address helper for portfolio leg slots at either concrete portfolio address. -/
theorem legPtrAt_bounds {p : Ptr} (hp : p = ACC_MEM_LO + 10568 ∨ p = ACC_MEM_LO + 32216)
    {j : UInt64} (hj : j.toNat < 8) :
    (legPtrAt p j).toNat = p.toNat + 144 + j.toNat * 104 ∧
    STACK_MEM_HI.toNat ≤ (legPtrAt p j).toNat ∧
    (legPtrAt p j).toNat + Leg.size.toNat ≤ (ACC_MEM_LO + 53864).toNat ∧
    (legPtrAt p j).toNat + Leg.size.toNat < 2 ^ 64 := by
  have hP : STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + 976 ≤ (ACC_MEM_LO + 53864).toNat ∧
      p.toNat + 976 < 2 ^ 64 := by
    rcases hp with rfl | rfl
    · exact ⟨by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide⟩
  have hBase : (legPtrAt p j).toNat = p.toNat + 144 + j.toNat * 104 := by
    unfold legPtrAt slotAddr
    have hHdr : PortfolioHeader.size.toNat = 144 := rfl
    have hA : (p + PortfolioHeader.size).toNat = p.toNat + 144 := u64_add_toNat_noWrap (by omega)
    have hMul : (j * Leg.size).toNat = j.toNat * 104 := by
      rw [UInt64.toNat_mul, show Leg.size.toNat = 104 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have hSum : (p + PortfolioHeader.size).toNat + (j * Leg.size).toNat < 2 ^ 64 := by
      rw [hA, hMul]
      omega
    rw [u64_add_toNat_noWrap hSum, hA, hMul]
  have hLs : Leg.size.toNat = 104 := rfl
  exact ⟨hBase, by omega, by omega, by omega⟩

/-- Reusable `SettledMultiHyps` arithmetic bundle at concrete slot `100`, `slotL = slotS = 0`. -/
structure WitnessMath (D : Dex) (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg)
    (px fq : UInt64) : Prop where
  settleL : SettleFits D M HL LL
  settleS : SettleFits (settleFullD D M HL LL) (settleFullM M HL LL) HS LS
  fullMmL : LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq →
    (if (settleFullH M HL LL).totalMm ≥ (settleFullL M HL LL 100).cachedMm
      then (settleFullH M HL LL).totalMm - (settleFullL M HL LL 100).cachedMm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullImL : LL.rawBasis = sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq →
    (if (settleFullH M HL LL).totalIm ≥ (settleFullL M HL LL 100).cachedIm
      then (settleFullH M HL LL).totalIm - (settleFullL M HL LL 100).cachedIm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullMmS : LS.rawBasis = sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq →
    let M1 := settleFullM M HL LL
    (if (settleFullH M1 HS LS).totalMm ≥ (settleFullL M1 HS LS 100).cachedMm
      then (settleFullH M1 HS LS).totalMm - (settleFullL M1 HS LS 100).cachedMm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullImS : LS.rawBasis = sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq →
    let M1 := settleFullM M HL LL
    (if (settleFullH M1 HS LS).totalIm ≥ (settleFullL M1 HS LS 100).cachedIm
      then (settleFullH M1 HS LS).totalIm - (settleFullL M1 HS LS 100).cachedIm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fitsRedL : TypedGeneralLiveness.SyncFits (debitedLeg (settleFullL M HL LL 100)
      (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq))
    (debitedMkt (baseRedMktAdl (settleFullM (settleFullM M HL LL) HS LS) fq
      (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq)
      (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq))
      (settleFullL M HL LL 100) (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq))
    (settleFullH M HL LL)
  fitsRedS : TypedGeneralLiveness.SyncFits (debitedLeg (settleFullL (settleFullM M HL LL) HS LS 100)
      (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq))
    (postTradeMkt M HL HS LL LS fq) (settleFullH (settleFullM M HL LL) HS LS)
  clampOk : (0 : UInt8) = 0 → px ≠ 0 → px ≠ M.markPrice →
    M.mmBps ≤ M.imBps ∧
    floorMulDiv M.markPrice.toNat (M.imBps - M.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
    absDiffNat px.toNat M.markPrice.toNat ≤
      coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat
  sprBound : execSpreadNat fq.toNat px.toNat M.markPrice.toNat < 2 ^ 64
  payS : px ≠ 0 → px > M.markPrice →
    let M1 := settleFullM M HL LL
    execSpreadNat fq.toNat px.toNat M.markPrice.toNat ≤
      (reducedHdrAdl (settleFullH M1 HS LS) (settleFullL M1 HS LS 100)
        (postTradeMkt M HL HS LL LS fq)
        (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq)).capital.toNat
  recvL : px ≠ 0 → px > M.markPrice →
    (reducedHdrAdl (settleFullH M HL LL) (settleFullL M HL LL 100)
      (postTradeMkt M HL HS LL LS fq)
      (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq)).capital.toNat +
      execSpreadNat fq.toNat px.toNat M.markPrice.toNat < 2 ^ 64
  payL : px ≠ 0 → px < M.markPrice →
    execSpreadNat fq.toNat px.toNat M.markPrice.toNat ≤
      (reducedHdrAdl (settleFullH M HL LL) (settleFullL M HL LL 100)
        (postTradeMkt M HL HS LL LS fq)
        (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq)).capital.toNat
  recvS : px ≠ 0 → px < M.markPrice →
    let M1 := settleFullM M HL LL
    (reducedHdrAdl (settleFullH M1 HS LS) (settleFullL M1 HS LS 100)
      (postTradeMkt M HL HS LL LS fq)
      (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis fq)).capital.toNat +
      execSpreadNat fq.toNat px.toNat M.markPrice.toNat < 2 ^ 64
  postCapL : px ≠ 0 → px < M.markPrice →
    let Hpost := postTradeHdrL M HL HS LL LS fq px 100
    Hpost.capital.toNat + Hpost.totalLockedMm.toNat < 2 ^ 64 ∧
    Hpost.totalIm.toNat ≤ Hpost.capital.toNat + Hpost.totalLockedMm.toNat
  postFlatL : px ≠ 0 → px < M.markPrice →
    (reducedLegAdl (settleFullH M HL LL) (settleFullL M HL LL 100)
      (postTradeMkt M HL HS LL LS fq)
      (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis fq) 100).side = SIDE_FLAT

/-- Canonical `TxSlotBundle` for single-market Op 23 against `OracleAmmMatcher`. -/
def op23Bundle {c0 : Chain}
    {pid dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey : Pubkey}
    {ix : ByteArray} (hc0 : ChainDataBounded c0)
    (hDistinct : [dexKey, pflWKey, ownerWKey, lpPflKey, matcherProgKey, matcherCtxKey, mktKey, feedKey].Nodup)
    (hIxSz : ix.size ≤ PACKET_DATA_SIZE) :
    TxSlotBundle c0 (op23AmmMetas dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey)
      [ownerWKey] ix pid 8 :=
  AgaveConstructiveStep.ofChainDataBounded (progId := pid)
    (metas := op23AmmMetas dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey)
    (signers := [ownerWKey]) hc0 (by simp [op23AmmMetas, MAX_TX_ACCOUNTS]) hIxSz hDistinct

#print axioms mkOpenSibs
#print axioms legPtrAt_bounds
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerFrontedWitnessBase."

end Percolator.Verify.AbstractWinnerFrontedWitnessBase
