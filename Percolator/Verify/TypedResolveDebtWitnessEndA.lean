import Percolator.Verify.TypedLiveWinnerOpen
import Percolator.Verify.TypedLiqMultiLegComplete
import Percolator.Verify.TypedLiqChainCommit
import LeanSVM.Verify.Hygiene

/-!
Exact chain-level `RefreshLeg` (winner) and `Liquidate mode=0` (with positive capital/lock repayment
into fronted insurance) wrappers for the closed genesis-to-resolve witness of Issue #158.
-/

namespace Percolator.Verify.TypedResolveDebtWitnessEndA

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedLiqMultiLegFinal Percolator.Verify.TypedLiqMultiLegExists
open Percolator.Verify.TypedLiqMultiLegComplete Percolator.Verify.TypedLiqChainCommit
open Percolator.Verify.TypedLiqForwardHelpers Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedLiveRefresh
open Percolator.Verify.TypedLiveWinnerRealize
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)

private theorem settle_open_winner_exact {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c0 : Ctx s0 s0 d m p (legPtrAt p i) D M H L) (room : StackRoom s0 80)
    (active : M.status = STATUS_ACTIVE) (side : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat)
    (nonbankrupt : legShortfallNat H L M = 0) (fits : LiveFits D M H L)
    (hNonLoss : L.entryK ≤ kSideOf L M) (funded : PoolOrFrontFunded (markedM H L M))
    (hSync : SyncFits { markedL H L M with posPnl := 0 }
      (realizeM (markedM H L M) (markedPnl L M)) (realizeH H (markedPnl L M))) :
    let pp := L.posPnl + winGain L M
    let M1 := markedM H L M
    let L0 := { markedL H L M with posPnl := 0 }
    ∃ t nM nI, settleAndRefreshLeg d m p i curSlot false s0 = .ok 0 t ∧
      nM.toNat = newMarginNat L0 (realizeM M1 pp) (realizeM M1 pp).mmBps ∧
      nI.toNat = newMarginNat L0 (realizeM M1 pp) (realizeM M1 pp).imBps ∧
      Ctx s0 t d m p (legPtrAt p i) (realizeD D M1 pp) (realizeM M1 pp)
        (TypedWindDownLosingLeg.syncH (realizeH H pp) L0 nM nI)
        (TypedWindDownLosingLeg.syncL L0 (realizeM M1 pp).lastOracleSlot (realizeH H pp) curSlot nM nI) := by
  dsimp only
  let pp := L.posPnl + winGain L M
  let M1 := markedM H L M
  have hNotLt : ¬ (kSideOf L M < L.entryK) := UInt64.not_lt.mpr hNonLoss
  have hMd : markedD D H L M = D := by simp [markedD, hNotLt]
  have hMh : markedH H L M = H := by simp [markedH, hNotLt]
  have hPp : markedPnl L M = pp := by simp [markedPnl, hNotLt, pp]
  have solvent : legLossNat L M ≤ L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat := by
    unfold legShortfallNat at nonbankrupt
    omega
  obtain ⟨a, ar, ca, roomA, expand⟩ := mark_exists pf hi c0 (room.mono (by omega))
    side risk solvent fits.loss
  have hAct1 : M1.status = STATUS_ACTIVE := by
    change (markedM H L M).status = STATUS_ACTIVE
    rw [markedM, ite_eq_right hNotLt]
    exact active
  have hFitsP : PayoutFits D M1 H pp := by
    have hp := fits.payout
    rw [hMd, hMh, hPp] at hp
    exact hp
  obtain ⟨b, br, cb⟩ := realizeWinnerPnl_funded_exists (pf.leg hi)
    (hMd ▸ hMh ▸ ca) (roomA.mono (by omega)) pp hAct1 funded hFitsP
  have stepR := Percolator.Verify.TypedCommitAndSplBridge.realizeWinnerPnl_stackStep
    d m p pp (roomA.mono (by omega)) br
  obtain ⟨u, ur, usp, cu⟩ := ctx_set_Leg_posPnl (pf.leg hi) cb 0
  have hSideM : (markedL H L M).side = L.side := by simp [markedL, hNotLt]
  have hRawM : (markedL H L M).rawBasis = L.rawBasis := by simp [markedL, hNotLt]
  obtain ⟨t, nM, nI, tr, hNmVal, hNiVal, ct, -, -⟩ := TypedWindDownLosingLeg.syncLegMargins_act_exists
    pf hi curSlot cu ((stepR.room_after roomA).of_sp_eq usp) (hSideM ▸ side) (hRawM ▸ risk)
    (hPp ▸ hSync)
  have hSettle : settleAndRefreshLeg d m p i curSlot false s0 = .ok 0 t := by
    rw [expand curSlot]
    exact bind_step (hPp ▸ ar) (bind_step br (bind_step ur (bind_step tr rfl)))
  exact ⟨t, nM, nI, hSettle, hNmVal, hNiVal, ct⟩

/-- Exact chain-level Op 10 (`RefreshLeg`) on an open non-losing winner leg, exposing full `Dex`,
`Market`, `PortfolioHeader`, and `Leg` post-states for downstream wind-down steps. -/
theorem op10_refreshWinner_open_exact_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
    (d m f : ChainAcct) (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (i : UInt64) (h : RefreshAccounts dexKey mktKey d m f i)
    (hNonLoss : (portfolioLayout.readSlotBytes f.data i.toNat).entryK ≤
      kSideOf (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data))
    (funded : PoolOrFrontFunded (markedM (PortfolioHeader.readBytes f.data)
      (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data)))
    (hSync : SyncFits { markedL (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data) with posPnl := 0 }
      (realizeM (markedM (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data))
        (markedPnl (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data)))
      (realizeH (PortfolioHeader.readBytes f.data)
        (markedPnl (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data)))) :
    let D := Dex.readBytes d.data
    let M := Market.readBytes m.data
    let H := PortfolioHeader.readBytes f.data
    let L := portfolioLayout.readSlotBytes f.data i.toNat
    let pp := L.posPnl + winGain L M
    let M1 := markedM H L M
    let L0 := { markedL H L M with posPnl := 0 }
    ∃ t nM nI, Core.dispatch ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshIx pid) = .ok () t ∧
      nM.toNat = newMarginNat L0 (realizeM M1 pp) (realizeM M1 pp).mmBps ∧
      nI.toNat = newMarginNat L0 (realizeM M1 pp) (realizeM M1 pp).imBps ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧ d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = realizeD D M1 pp ∧ Market.readBytes m'.data = realizeM M1 pp ∧
        PortfolioHeader.readBytes f'.data = TypedWindDownLosingLeg.syncH (realizeH H pp) L0 nM nI ∧
        portfolioLayout.readSlotBytes f'.data i.toNat =
          TypedWindDownLosingLeg.syncL L0 (realizeM M1 pp).lastOracleSlot (realizeH H pp) c.slot nM nI ∧
        (∀ j, j < 8 → j ≠ i.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  dsimp only
  let S := exitSetup (ix := refreshIx) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size h.magic h.linked h.index h.first h.target
  obtain ⟨clk, clock, clockFrame, clockSp⟩ := clock_sample S.slots
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  obtain ⟨t, nM, nI, hSettle, hNm, hNi, ct⟩ :=
    settle_open_winner_exact pf h.index c.slot c0 ⟨clockSp ▸ by decide, clockSp ▸ by decide⟩
      h.live.active h.side h.risk h.nonbankrupt h.fits hNonLoss funded hSync
  have hSideNe : (TypedWindDownLosingLeg.syncL
      { markedL (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data i.toNat)
        (Market.readBytes m.data) with posPnl := 0 }
      (realizeM (markedM (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data))
        ((portfolioLayout.readSlotBytes f.data i.toNat).posPnl +
          winGain (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data))).lastOracleSlot
      (realizeH (PortfolioHeader.readBytes f.data)
        ((portfolioLayout.readSlotBytes f.data i.toNat).posPnl +
          winGain (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data)))
      c.slot nM nI).side ≠ SIDE_FLAT := by
    dsimp only [TypedWindDownLosingLeg.syncL]
    have hNL : ¬ (kSideOf (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data) <
        (portfolioLayout.readSlotBytes f.data i.toNat).entryK) := UInt64.not_lt.mpr hNonLoss
    simpa [markedL, hNL] using h.side
  have free : freeLegIfEmpty (S.slots.dataPtr 2) i t = .ok () t := by
    apply free_of_side_ne
    intro bad
    exact hSideNe ((congrArg Leg.side ct.rl).symm.trans bad)
  have run : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO S.slots.sPre = .ok () t := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step (dexMarketPortfolio_unpack S.slots rfl rfl rfl) ?_
    dsimp only
    refine checks _ _ (bind_step (fieldRun Market.status (rd _ (MemStackOr.refl _ _)).1.rm)
      (bind_step (guard (by simp [h.live.active])) (bind_step clock ?_)))
    refine scan _ _ ?_
    rw [ite_eq_right (by decide : ¬ (UInt64.ofNat refreshIx.size ≥ 2))]
    refine bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [ite_eq_right (by decide : ¬ ((0 : UInt8) == 2) = true)]
    exact bind_step (guard (by decide : ((0 : UInt8) == 0) = true)) (bind_step hSettle free)
  refine ⟨t, nM, nI, (route_serialized bounds (by decide)).trans run, hNm, hNi, ?_⟩
  apply epi clk t clockFrame (op17_wall_of_ctx (pf.leg h.index) ct)
  intro d' m' f' eD eM eH eL eO
  exact ⟨eD.trans ct.rd, eM.trans ct.rm, eH.trans ct.rh, eL.trans ct.rl, eO⟩

/-- Chain-level inputs for Mode 0 bankruptcy liquidation on a single-leg portfolio with arbitrary
positive capital/locked-MM repayment into fronted insurance (`trailing = []`). -/
structure Mode0RepayConds (c : Chain) (pid dexKey mktKey pflKey liqTokKey mintKey vaultKey
    tokProgKey : Pubkey) where
  bounds : AgaveTxBounds c (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []) [] liqMode0Ix
  d : ChainAcct
  m : ChainAcct
  f : ChainAcct
  q : ChainAcct
  mint : ChainAcct
  v : ChainAcct
  hd : c.accts dexKey = some d
  hm : c.accts mktKey = some m
  hf : c.accts pflKey = some f
  hq : c.accts liqTokKey = some q
  hmint : c.accts mintKey = some mint
  hv : c.accts vaultKey = some v
  keys : [dexKey, mktKey, pflKey, liqTokKey, mintKey, vaultKey, tokProgKey].Nodup
  owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid
  size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
    f.data.size = portfolioLayout.totalSize.toNat
  magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
    (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO
  linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey
  vault : (Dex.readBytes d.data).quoteMint = mintKey ∧ (Dex.readBytes d.data).vaultPda = vaultKey ∧
    tokProgKey = ⟨SPL_TOK_W0, SPL_TOK_W1, SPL_TOK_W2, SPL_TOK_W3⟩
  mintOwner : mint.owner = tokProgKey
  vaultOwner : v.owner = tokProgKey
  i : UInt64
  idx : i.toNat < 8
  first : ∀ j < i.toNat, let l := portfolioLayout.readSlotBytes f.data j
    l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId
  target : let l := portfolioLayout.readSlotBytes f.data i.toNat
    l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey
  otherZero : ∀ j < 8, j ≠ i.toNat → portfolioLayout.readSlotBytes f.data j = zeroLeg
  singleLock : (PortfolioHeader.readBytes f.data).totalLockedMm =
    (portfolioLayout.readSlotBytes f.data i.toNat).lockedMm
  singleMm : (PortfolioHeader.readBytes f.data).totalMm =
    (portfolioLayout.readSlotBytes f.data i.toNat).cachedMm
  singleIm : (PortfolioHeader.readBytes f.data).totalIm =
    (portfolioLayout.readSlotBytes f.data i.toNat).cachedIm
  activeMarket : (Market.readBytes m.data).status = STATUS_ACTIVE
  fresh : (if c.slot ≥ (Market.readBytes m.data).lastOracleSlot then
      c.slot - (Market.readBytes m.data).lastOracleSlot else 0) ≤ (Market.readBytes m.data).maxStaleness
  activeLeg : (portfolioLayout.readSlotBytes f.data i.toNat).active ≠ 0
  openLeg : (portfolioLayout.readSlotBytes f.data i.toNat).side = SIDE_LONG ∨
    (portfolioLayout.readSlotBytes f.data i.toNat).side = SIDE_SHORT
  risk : 0 < (portfolioLayout.readSlotBytes f.data i.toNat).rawBasis.toNat
  liveOi : 0 < (if (portfolioLayout.readSlotBytes f.data i.toNat).side = SIDE_LONG
    then (Market.readBytes m.data).oiLong else (Market.readBytes m.data).oiShort).toNat
  cachedPos : 0 < (portfolioLayout.readSlotBytes f.data i.toNat).cachedMm.toNat
  shortfall : 0 < legShortfallNat (PortfolioHeader.readBytes f.data)
    (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data)
  fits : SyncFits (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data)
    (PortfolioHeader.readBytes f.data)
  totPnl : (portfolioLayout.readSlotBytes f.data i.toNat).posPnl.toNat ≤
    (Market.readBytes m.data).totalPosPnl.toNat
  capDex : (PortfolioHeader.readBytes f.data).capital.toNat +
    (portfolioLayout.readSlotBytes f.data i.toNat).lockedMm.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat
  bufDex : (Market.readBytes m.data).buffer.toNat ≤ (Dex.readBytes d.data).totalBuffer.toNat
  insMktFit : (Market.readBytes m.data).insurance.toNat + (Market.readBytes m.data).buffer.toNat +
    (PortfolioHeader.readBytes f.data).capital.toNat +
    (portfolioLayout.readSlotBytes f.data i.toNat).lockedMm.toNat < 2 ^ 64
  insDexFit : (Dex.readBytes d.data).totalInsurance.toNat + (Market.readBytes m.data).buffer.toNat +
    (PortfolioHeader.readBytes f.data).capital.toNat +
    (portfolioLayout.readSlotBytes f.data i.toNat).lockedMm.toNat < 2 ^ 64
  realMktFit : (Market.readBytes m.data).realizedPool.toNat + (Market.readBytes m.data).buffer.toNat +
    (PortfolioHeader.readBytes f.data).capital.toNat +
    (portfolioLayout.readSlotBytes f.data i.toNat).lockedMm.toNat < 2 ^ 64
  resDexFit : (Dex.readBytes d.data).totalResidual.toNat + (Market.readBytes m.data).buffer.toNat +
    (PortfolioHeader.readBytes f.data).capital.toNat +
    (portfolioLayout.readSlotBytes f.data i.toNat).lockedMm.toNat < 2 ^ 64
  feeLe : (Market.readBytes m.data).liqFeeBps.toNat ≤ BPS_DEN.toNat
  rawFits : (portfolioLayout.readSlotBytes f.data i.toNat).rawBasis.toNat ≤
    (if (portfolioLayout.readSlotBytes f.data i.toNat).side = SIDE_LONG
      then (Market.readBytes m.data).rawBasisLong else (Market.readBytes m.data).rawBasisShort).toNat
  balOi : (Market.readBytes m.data).oiLong = (Market.readBytes m.data).oiShort
  oiLongLe : (Market.readBytes m.data).oiLong.toNat ≤ (Market.readBytes m.data).rawBasisLong.toNat
  oiShortLe : (Market.readBytes m.data).oiShort.toNat ≤ (Market.readBytes m.data).rawBasisShort.toNat
  count : 1 ≤ (Market.readBytes m.data).activeLegs.toNat
  mm : (if (PortfolioHeader.readBytes f.data).totalMm ≥
      (portfolioLayout.readSlotBytes f.data i.toNat).cachedMm
      then (PortfolioHeader.readBytes f.data).totalMm -
        (portfolioLayout.readSlotBytes f.data i.toNat).cachedMm else 0).toNat +
    (Market.readBytes m.data).minMm.toNat < 2 ^ 64
  im : (if (PortfolioHeader.readBytes f.data).totalIm ≥
      (portfolioLayout.readSlotBytes f.data i.toNat).cachedIm
      then (PortfolioHeader.readBytes f.data).totalIm -
        (portfolioLayout.readSlotBytes f.data i.toNat).cachedIm else 0).toNat +
    (Market.readBytes m.data).minMm.toNat < 2 ^ 64

/-- Single-slot `legSum` collapses to the unique active slot when all other slots are `zeroLeg`. -/
theorem single_slot_sum (f : Leg → UInt64) (hf0 : f zeroLeg = 0) {s : SvmState} {p : Ptr}
    {i : UInt64} (hi : i.toNat < 8)
    (hZero : ∀ j : Nat, j < 8 → j ≠ i.toNat → Leg.read s (legPtrAt p (UInt64.ofNat j)) = zeroLeg) :
    ((List.range 8).map fun j => (f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat).sum =
      (f (Leg.read s (legPtrAt p i))).toNat := by
  have hZ (k : Nat) (hk : k < 8) (hne : k ≠ i.toNat) :
      (f (Leg.read s (legPtrAt p (UInt64.ofNat k)))).toNat = 0 := by
    rw [hZero k hk hne, hf0]
    rfl
  have hM (k : Nat) (hk : k < 8) :
      (f (Leg.read s (legPtrAt p (UInt64.ofNat k)))).toNat =
        if k = i.toNat then (f (Leg.read s (legPtrAt p i))).toNat else 0 := by
    by_cases hki : k = i.toNat
    · subst hki
      rw [ite_eq_left rfl, UInt64.ofNat_toNat]
    · rw [ite_eq_right hki, hZ k hk hki]
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hM 0 (by decide), hM 1 (by decide), hM 2 (by decide), hM 3 (by decide),
    hM 4 (by decide), hM 5 (by decide), hM 6 (by decide), hM 7 (by decide)]
  have hi8 : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨
      i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 ∨ i.toNat = 7 := by omega
  rcases hi8 with h | h | h | h | h | h | h | h
  all_goals simp [h]

#print axioms op10_refreshWinner_open_exact_constructive
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtWitnessEndA."

end Percolator.Verify.TypedResolveDebtWitnessEndA
