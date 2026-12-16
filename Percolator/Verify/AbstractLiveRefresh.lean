import Percolator.Verify.AbstractLiveRefreshB
/-! Permissionless Op 10 refresh on an accepted ACTIVE market, its dispatch lift and the funding witnesses. -/
namespace Percolator.Verify.AbstractLiveRefresh
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness AbstractLiqMultiCoverA AbstractLiqMultiCoverB
open AbstractLiqMultiFinalA Percolator.Verify.AbstractWindDownAndLiveness
open AbstractLiqMultiExistsA
open Percolator.Verify.AbstractWindDownTrace Percolator.Verify.AbstractLiqForwardHelpers
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)
/-- The exact account, scan and live-settlement hypotheses for ordinary Op 10 (`optFlag = 0`). -/
structure RefreshAccounts (dexKey mktKey : Pubkey) (d m f : ChainAcct) (i : UInt64) : Prop where
  magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
    (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO
  linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey
  index : i.toNat < 8
  first : ∀ j < i.toNat, (portfolioLayout.readSlotBytes f.data j).active = 0 ∨
    (portfolioLayout.readSlotBytes f.data j).marketId ≠ (Market.readBytes m.data).marketId
  target : (portfolioLayout.readSlotBytes f.data i.toNat).active ≠ 0 ∧
    (portfolioLayout.readSlotBytes f.data i.toNat).marketId = (Market.readBytes m.data).marketId ∧
    (portfolioLayout.readSlotBytes f.data i.toNat).market = mktKey
  side : (portfolioLayout.readSlotBytes f.data i.toNat).side ≠ SIDE_FLAT
  risk : 0 < (portfolioLayout.readSlotBytes f.data i.toNat).rawBasis.toNat
  live : LiveMarket (Market.readBytes m.data) (portfolioLayout.readSlotBytes f.data i.toNat)
  nonbankrupt : legShortfallNat (PortfolioHeader.readBytes f.data)
    (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data) = 0
  fits : LiveFits (Dex.readBytes d.data) (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
    (portfolioLayout.readSlotBytes f.data i.toNat)
/-- Committed stamp, sibling slots and unrelated accounts. The three writable accounts keep
both their owners and data sizes. -/
def RefreshPost (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (i : UInt64) (t : SvmState) : Prop :=
  let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
  (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧ d'.owner = pid
    ∧ m'.owner = pid ∧ f'.owner = pid ∧ d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size =
    f.data.size ∧ (portfolioLayout.readSlotBytes f'.data i.toNat).lastRefreshSlot = c.slot ∧ (∀ j, j < 8 → j ≠ i.toNat →
    portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
  ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key
private theorem free_of_side {s : SvmState} {p i : Ptr}
    (side : (Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT) : freeLegIfEmpty p i s = .ok () s := by
  have hE : ¬ (s.readU8 (legPtrAt p i + Leg.sideOff) == SIDE_FLAT &&
      s.readU64 (legPtrAt p i + Leg.rawBasisOff) == 0 &&
      s.readU64 (legPtrAt p i + Leg.posPnlOff) == 0 &&
      s.readU64 (legPtrAt p i + Leg.lockedMmOff) == 0) = true := by
    simp [show s.readU8 (legPtrAt p i + Leg.sideOff) ≠ SIDE_FLAT from side]
  by_cases hA : (s.readU8 (legPtrAt p i + Leg.activeOff) != 0) = true
  all_goals
    obtain ⟨_, t, run, rfl⟩ : ExecAuto.ExecOk (freeLegIfEmpty p i) s (fun _ t => t = s) := by
      svm_fwd
    exact run
/-- Permissionless refresh on an accepted ACTIVE market with live OI. The serialized one-byte
instruction selects ordinary settlement, and permits arbitrarily stale accepted oracle marks. -/
theorem handleRefreshLeg_active_exists (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (distinct : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧ f.data.size =
    portfolioLayout.totalSize.toNat) (i : UInt64) (h : RefreshAccounts dexKey mktKey d m f i) :
    ∃ t, Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshIx pid) = .ok () t ∧
      RefreshPost c pid dexKey mktKey pflKey d m f i t := by
  let S := exitSetup (ix := refreshIx) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size h.magic h.linked h.index h.first h.target
  obtain ⟨clk, clock, clockFrame, clockSp⟩ := clock_sample S.slots
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  obtain ⟨t, D', M', H', L', settle, ct, stamp, side, -, -⟩ :=
    settle_live_nonbankrupt_exists pf h.index c.slot c0 ⟨clockSp ▸ by decide, clockSp ▸ by decide⟩
      h.live h.side h.risk h.nonbankrupt h.fits
  have free : freeLegIfEmpty (S.slots.dataPtr 2) i t = .ok () t := by
    apply free_of_side
    intro bad
    exact h.side (side.symm.trans ((congrArg Leg.side ct.rl).symm.trans bad))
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
    exact bind_step (guard (by decide : ((0 : UInt8) == 0) = true)) (bind_step settle free)
  refine ⟨t, run, ?_⟩
  apply epi clk t clockFrame (op17_wall_of_ctx (pf.leg h.index) ct)
  intro d' m' f' _ _ _ leg siblings
  exact ⟨by rw [leg, ct.rl, stamp], siblings⟩
/-- Direct Op 10 dispatch lift of the handler existence theorem, with identical postcondition. -/
theorem dispatch_refreshLeg_active_exists (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshIx) (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧ f.data.size =
    portfolioLayout.totalSize.toNat) (i : UInt64) (h : RefreshAccounts dexKey mktKey d m f i) :
    ∃ t, Core.dispatch ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshIx pid) = .ok () t ∧
      RefreshPost c pid dexKey mktKey pflKey d m f i t := by
  obtain ⟨t, run, post⟩ := handleRefreshLeg_active_exists c pid dexKey mktKey pflKey d m f
    distinct hd hm hf owner size i h
  exact ⟨t, (route_serialized bounds (by decide)).trans run, post⟩
/-- Small pure witnesses ensure the funding hypotheses include every winner branch. -/
def witnessD : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 0, decimals := 0, allowFreeze := 0, quoteMint := ⟨0, 0, 0, 0⟩,
    vaultPda := ⟨0, 0, 0, 0⟩, nextMarketId := 0, nextPortfolioId := 0, vaultBalance := 200, totalCapital := 0,
    totalInsurance := 100, totalResidual := 100, totalRewards := 0, totalBuffer := 0 }
def witnessH : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 1, portfolioId := 0, totalLockedMm := 0, dex := ⟨0, 0, 0, 0⟩, owner := ⟨0, 0,
    0, 0⟩, capital := 0, totalMm := 0, totalIm := 0, matcherCtx := ⟨0, 0, 0, 0⟩ }
def witnessL : Leg :=
  { active := 1, side := SIDE_LONG, bankruptMark := 0, postOracle := 0, marketId := 0, market := ⟨0, 0, 0, 0⟩, rawBasis
    := POS_SCALE, entryK := 0, posPnl := 0, cachedMm := 0, cachedIm := 0, lastRefreshSlot := 0, lockedMm := 0 }
def witnessM (backed full : Bool) : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 10000, marketId := 0, dex := ⟨0, 0, 0, 0⟩, oracleAuth
    := ⟨0, 0, 0, 0⟩, markPrice := POS_SCALE, lastOracleSlot := 1, windDownSlot := 0, exitWindow := 0, maxStaleness := 0,
    imBps := 0, mmBps := 0, liqFeeBps := 0, tradeFeeBps := 0, maxMoveBps := 0, maxOi := POS_SCALE, realizedPool := (if
    backed then 100 else 0), insurance := (if full then 100 else 20), totalPosPnl := 0, totalInsShares := 0, oiLong :=
    POS_SCALE, oiShort := POS_SCALE, rawBasisLong := POS_SCALE, rawBasisShort := POS_SCALE, adlLong := ADL_ONE, adlShort
    := ADL_ONE, kLong := 1000000, kShort := 0, resolvedNum := 0, resolvedDen := 0, activeLegs := 1, minMm := 0,
    rewardAccrued := 0, rewardRecipient := ⟨0, 0, 0, 0⟩, fundingCfg := 0, premiumEwma := 0, insFronted := 0,
    insuranceAuth := ⟨0, 0, 0, 0⟩, buffer := 0, bufferAuth := ⟨0, 0, 0, 0⟩, cumFronted := 0, cumRepaid := 0,
    cumBadDebtPaid := 0 }
/-- All three `LiveFits` fields of a closed fixture: a decided (or vacuous) loss branch, decided payout bounds,
and decided margin bounds for each `Payout` outcome. -/
local macro "fits_witness" : tactic => `(tactic| (
  constructor
  · intro loss
    first
    | exact absurd loss (by decide)
    | constructor
      all_goals decide
  · constructor
    all_goals decide
  · intro D' M' H' r pay
    cases pay
    all_goals
      unfold SyncFits
      decide))
theorem winner_fits_witness (backed full : Bool) :
    LiveFits witnessD (witnessM backed full) witnessH witnessL := by
  cases backed
  all_goals cases full
  all_goals fits_witness
theorem winner_live_witness (backed full : Bool) :
    LiveMarket (witnessM backed full) witnessL ∧
      legShortfallNat witnessH witnessL (witnessM backed full) = 0 := by
  cases backed
  all_goals cases full
  all_goals
    refine ⟨?_, by decide⟩
    constructor
    all_goals decide
/-- A losing leg spends 40 free capital and its own 60 locked margin, with no bad debt. -/
def lossWitnessH : PortfolioHeader := { witnessH with capital := 40, totalLockedMm := 60 }
def lossWitnessL : Leg := { witnessL with entryK := 2000000, lockedMm := 60 }
theorem loss_fits_witness :
    LiveFits { witnessD with totalCapital := 100 } (witnessM true true) lossWitnessH lossWitnessL ∧
      legShortfallNat lossWitnessH lossWitnessL (witnessM true true) = 0 := by
  exact ⟨by fits_witness, by decide⟩
/-- Zero delta and zero pending PnL are included even while the market has live OI. -/
theorem zero_delta_fits_witness :
    LiveFits witnessD (witnessM false false) witnessH { witnessL with entryK := 1000000 } ∧
      markedPnl { witnessL with entryK := 1000000 } (witnessM false false) = 0 := by
  exact ⟨by fits_witness, by decide⟩
/-- Gain is 100 in all fixtures. The latter two have no realized pool:
100 insurance fronts the gain, whereas 20 insurance leaves it pending. -/
theorem winner_branch_witnesses :
    markedPnl witnessL (witnessM true true) = 100 ∧
    markedPnl witnessL (witnessM false true) = 100 ∧
    markedPnl witnessL (witnessM false false) = 100 ∧
    (markedM witnessH witnessL (witnessM true true)).totalPosPnl ≤
      (markedM witnessH witnessL (witnessM true true)).realizedPool ∧
    (markedM witnessH witnessL (witnessM false true)).realizedPool <
      (markedM witnessH witnessL (witnessM false true)).totalPosPnl ∧
    (markedM witnessH witnessL (witnessM false true)).totalPosPnl ≤
      (markedM witnessH witnessL (witnessM false true)).realizedPool +
        frontAvail (markedM witnessH witnessL (witnessM false true)) ∧
    (markedM witnessH witnessL (witnessM false false)).realizedPool +
        frontAvail (markedM witnessH witnessL (witnessM false false)) <
      (markedM witnessH witnessL (witnessM false false)).totalPosPnl := by
  decide
end Percolator.Verify.AbstractLiveRefresh
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiveRefresh."
