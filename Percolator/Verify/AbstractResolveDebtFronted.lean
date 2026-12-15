import Percolator.Verify.AbstractResolveDebtRally
import Percolator.Verify.TypedLiveWinnerOpen
import Percolator.Verify.TypedLiqMultiLegComplete
import Percolator.Verify.TypedLiqChainCommit

/-! # Concrete Genesis-to-Resolve Witness: Op 10 Exact, `c15` & `Mode0RepayConds` (Issue #158) -/
namespace Percolator.Verify.AbstractResolveDebtFronted

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Math LeanSVM.Verify.ChainLiveness
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto Percolator TypedAccounts Core.Kernels
open Core.Kernels.Specs TypedChainComposition TypedGenesisReachable TypedResolveFrontedDebt TypedResolveDebtBase
open TypedResolveDebtSteps TypedResolveDebtTrace AbstractResolveDebtRally TypedResolveDebtWitnessFixture
open TypedResolveDebtWitnessPfl TypedResolveDebtWitnessMidA TypedResolveDebtWitnessMidB TypedLiveRefresh
open TypedLiveWinnerRealize TypedWindDownTrace TypedWindDownAndLiveness TypedLiqChainCommit TypedLiqMultiLegCover
open TypedLiqMultiLegFinal TypedLiqMultiLegExists TypedLiqMultiLegComplete TypedWindDownLosingLeg TypedGeneralLiveness
open TypedMultiMarketOutageExit (refreshIx)

theorem recUncoveredDebt_slot0 {o : LiveOp} {c post : AccountDb} {metas : List TxAccMeta} {ix : ByteArray} {fKey :
    Pubkey} {m f : ChainAcct} {M : Market} {H : PortfolioHeader} {L : Leg} (h1 : metaKeyAt metas 1 = some wMkt) (h2 :
    metaKeyAt metas 2 = some fKey) (hm : c.accts wMkt = some m) (hf : c.accts fKey = some f) (hmEq : Market.readBytes
    m.data = M) (hfH : PortfolioHeader.readBytes f.data = H) (hf0 : portfolioLayout.readSlotBytes f.data 0 = L) (hOp :
    (o = .liquidate ∧ (if 2 ≤ ix.size then byteArrayRead ix 1 else 0) = 0) ∨ o = .clearDeadLeg) (hAct : L.active ≠ 0)
    (hId : L.marketId = M.marketId) (hMk : L.market = wMkt) : recUncoveredDebt ⟨.live o, c, post, metas, ix⟩ wMkt =
    legUncoveredDebt M H L := by
  have hF : findLegIdx f M.marketId = some 0 := by rw [findLegIdx, show MAX_LEGS.toNat = 8 from rfl,
    show List.range 8 = 0 :: [1, 2, 3, 4, 5, 6, 7] from rfl, List.find?_cons, show (((legOf f 0).active != 0) &&
    ((legOf f 0).marketId == M.marketId)) = true by simp [show legOf f 0 = L from hf0, hId, hAct]]
  have hPair : acctPairDebt slotUncoveredDebt c wMkt fKey = legUncoveredDebt M H L := by
    dsimp only [acctPairDebt, slotUncoveredDebt]
    rw [hm, hf]
    dsimp only
    rw [show mktOf m = M from hmEq, hF]
    dsimp only
    rw [show pflOf f = H from hfH, show legOf f 0 = L from hf0, ite_eq_left (by simp [hMk])]
  rcases hOp with ⟨rfl, _⟩ | rfl
  all_goals simp [recUncoveredDebt, *]

private theorem settle_open_winner_exact {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot :
    UInt64) {s0 : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c0 : Ctx s0 s0 d m p (legPtrAt p
    i) D M H L) (room : StackRoom s0 80) (act : M.status = STATUS_ACTIVE) (side : L.side ≠ SIDE_FLAT) (risk : 0 <
    L.rawBasis.toNat) (nb : legShortfallNat H L M = 0) (fits : LiveFits D M H L) (hNL : L.entryK ≤ kSideOf L M)
    (funded : PoolOrFrontFunded (markedM H L M)) (hSync : SyncFits { markedL H L M with posPnl := 0 } (realizeM
    (markedM H L M) (markedPnl L M)) (realizeH H (markedPnl L M))) : let pp := L.posPnl + winGain L M
    let M1 := markedM H L M
    let L0 := { markedL H L M with posPnl := 0 }
    ∃ t nM nI, settleAndRefreshLeg d m p i curSlot false s0 = .ok 0 t ∧ nM.toNat = newMarginNat L0 (realizeM M1 pp)
      (realizeM M1 pp).mmBps ∧ nI.toNat = newMarginNat L0 (realizeM M1 pp) (realizeM M1 pp).imBps ∧ Ctx s0 t d m p
      (legPtrAt p i) (realizeD D M1 pp) (realizeM M1 pp) (syncH (realizeH H pp) L0 nM nI) (syncL L0 (realizeM M1
      pp).lastOracleSlot (realizeH H pp) curSlot nM nI) ∧ (syncL L0 (realizeM M1 pp).lastOracleSlot (realizeH H pp)
      curSlot nM nI).side = L.side := by
  dsimp only
  have hNot : ¬ (kSideOf L M < L.entryK) := UInt64.not_lt.mpr hNL
  have hE : markedD D H L M = D ∧ markedH H L M = H ∧ markedPnl L M = L.posPnl + winGain L M ∧ (markedL H L M).side =
    L.side ∧ (markedL H L M).rawBasis = L.rawBasis := by simp [markedD, markedH, markedPnl, markedL, ite_eq_right hNot]
  obtain ⟨a, ar, ca, rA, exp⟩ := mark_exists pf hi c0 (room.mono (by omega)) side risk (Nat.le_of_sub_eq_zero nb)
    fits.loss
  obtain ⟨b, br, cb⟩ := realizeWinnerPnl_funded_exists (pf.leg hi) (hE.1 ▸ hE.2.1 ▸ ca) (rA.mono (by omega)) _ (by simp
    [markedM, ite_eq_right hNot, act]) funded (hE.1 ▸ hE.2.1 ▸ hE.2.2.1 ▸ fits.payout)
  obtain ⟨u, ur, usp, cu⟩ := ctx_set_Leg_posPnl (pf.leg hi) cb 0
  obtain ⟨t, nM, nI, tr, hNm, hNi, ct, -, -⟩ := syncLegMargins_act_exists pf hi curSlot cu
    ((TypedCommitAndSplBridge.realizeWinnerPnl_stackStep _ _ _ _ (rA.mono (by omega)) br).room_after rA |>.of_sp_eq
    usp) (hE.2.2.2.1 ▸ side) (hE.2.2.2.2 ▸ risk) (hE.2.2.1 ▸ hSync)
  exact ⟨t, nM, nI, (exp curSlot).trans (bind_step (hE.2.2.1 ▸ ar) (bind_step br (bind_step ur (bind_step tr rfl)))),
    hNm, hNi, ct, hE.2.2.2.1⟩

/-- Exact chain-level Op 10 (`RefreshLeg`) on an open non-losing winner leg, exposing full post-states. -/
theorem op10_refreshWinner_open_exact_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f :
    ChainAcct) (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshIx) (distinct : [dexKey, mktKey,
    pflKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid) (size : d.data.size = Dex.size.toNat ∧ m.data.size =
    Market.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat) (i : UInt64) (h : RefreshAccounts dexKey mktKey d
    m f i) (hNonLoss : (portfolioLayout.readSlotBytes f.data i.toNat).entryK ≤ kSideOf (portfolioLayout.readSlotBytes
    f.data i.toNat) (Market.readBytes m.data)) (funded : PoolOrFrontFunded (markedM (PortfolioHeader.readBytes f.data)
    (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data))) (hSync : SyncFits { markedL
    (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data) with
    posPnl := 0 } (realizeM (markedM (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data i.toNat)
    (Market.readBytes m.data)) (markedPnl (portfolioLayout.readSlotBytes f.data i.toNat) (Market.readBytes m.data)))
    (realizeH (PortfolioHeader.readBytes f.data) (markedPnl (portfolioLayout.readSlotBytes f.data i.toNat)
    (Market.readBytes m.data)))) : let D := Dex.readBytes d.data
    let M := Market.readBytes m.data
    let H := PortfolioHeader.readBytes f.data
    let L := portfolioLayout.readSlotBytes f.data i.toNat
    let pp := L.posPnl + winGain L M
    let M1 := markedM H L M
    let L0 := { markedL H L M with posPnl := 0 }
    ∃ t nM nI, Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshIx pid) = .ok () t
      ∧ nM.toNat = newMarginNat L0 (realizeM M1 pp) (realizeM M1 pp).mmBps ∧ nI.toNat = newMarginNat L0 (realizeM M1 pp)
      (realizeM M1 pp).imBps ∧ let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧ d'.owner =
        pid ∧ m'.owner = pid ∧ f'.owner = pid ∧ d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size
        = f.data.size ∧ Dex.readBytes d'.data = realizeD D M1 pp ∧ Market.readBytes m'.data = realizeM M1 pp ∧
        PortfolioHeader.readBytes f'.data = syncH (realizeH H pp) L0 nM nI ∧ portfolioLayout.readSlotBytes f'.data
        i.toNat = syncL L0 (realizeM M1 pp).lastOracleSlot (realizeH H pp) c.slot nM nI ∧ ∀ j, j < 8 → j ≠ i.toNat →
        portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧ ∀ key, key ≠ dexKey → key ≠
        mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  dsimp only
  let S := exitSetup (ix := refreshIx) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size h.magic h.linked h.index h.first h.target
  obtain ⟨clk, clock, clockFrame, clockSp⟩ := clock_sample S.slots
  obtain ⟨t, nM, nI, hSettle, hNm, hNi, ct, hSide⟩ := settle_open_winner_exact pf h.index c.slot (rd clk
    clockFrame).1 ⟨clockSp ▸ by decide, clockSp ▸ by decide⟩ h.live.active h.side h.risk h.nonbankrupt h.fits hNonLoss
    funded hSync
  have run : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO S.slots.sPre = .ok () t := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step (dexMarketPortfolio_unpack S.slots rfl rfl rfl) ?_
    dsimp only
    exact checks _ _ (bind_step (fieldRun Market.status (rd _ (MemStackOr.refl _ _)).1.rm) (bind_step (guard (by simp
      [h.live.active])) (bind_step clock ((rd clk clockFrame).2 _ _ (ite_eq_right (by decide : ¬ (UInt64.ofNat
      refreshIx.size ≥ 2)) ▸ bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) (ite_eq_right (by decide : ¬ ((0 : UInt8) == 2)
      = true) ▸ bind_step (guard (by decide : ((0 : UInt8) == 0) = true)) (bind_step hSettle (free_of_side_ne fun bad =>
      h.side (hSide.symm.trans ((congrArg Leg.side ct.rl).symm.trans bad))))))))))
  exact ⟨t, nM, nI, (route_serialized bounds (by decide)).trans run, hNm, hNi, epi clk t clockFrame
    (op17_wall_of_ctx (pf.leg h.index) ct) fun _ _ _ eD eM eH eL eO => ⟨eD.trans ct.rd, eM.trans ct.rm, eH.trans
    ct.rh, eL.trans ct.rl, eO⟩⟩

def wMkt15 : Market := { wMktAt 1771 13 with insurance := 1229, insFronted := 771, cumFronted := 771 }
def wHdrW15 : PortfolioHeader := { wHdrWOpen with
  capital := 472, totalLockedMm := 1099, totalMm := 1099, totalIm := 1276 }
def wLegW15 : Leg := { wLegWOpen with
  entryK := K_ZERO + (1771 - 1000) * K_SCALE, cachedMm := 1099, cachedIm := 1276, lockedMm := 1099,
  lastRefreshSlot := 13 }
def wMkt16 : Market := { wMkt15 with
  status := STATUS_WINDDOWN, insurance := 1949, insFronted := 51, cumRepaid := 720, oiShort := 0, rawBasisShort := 0,
  activeLegs := 1 }
def wMkt17 : Market := { wMkt16 with oiLong := 0, rawBasisLong := 0, activeLegs := 0 }

structure PostLiq16 (c : Chain) : Prop where
  (db : NonPayerBounded c) (pflW : PflSlot0 wPflW wHdrW15 wLegW15 c) (noSat : AllActiveNoSatLoss wPid c) (dex : ∃ d,
  c.accts wDex = some d ∧ d.owner = wPid ∧ d.data.size = Dex.size.toNat ∧ (Dex.readBytes d.data).magic = MAGIC_DEX)
  (mkt : ∃ m, c.accts wMkt = some m ∧ m.owner = wPid ∧ m.data.size = Market.size.toNat ∧ Market.readBytes m.data =
  wMkt16)

structure ReadyResolve (c : Chain) : Prop where
  (db : NonPayerBounded c) (dex : ∃ d, c.accts wDex = some d ∧ d.owner = wPid ∧ d.data.size = Dex.size.toNat ∧
  (Dex.readBytes d.data).magic = MAGIC_DEX) (mkt : ∃ m, c.accts wMkt = some m ∧ m.owner = wPid ∧ m.data.size =
  Market.size.toNat ∧ Market.readBytes m.data = wMkt17)

structure Fronted15 (c : Chain) : Prop where
  (slot : c.slot = 13) (db : NonPayerBounded c) (dex : ∃ d, c.accts wDex = some d ∧ d.owner = wPid ∧ d.data.size =
  Dex.size.toNat ∧ (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Dex.readBytes d.data).quoteMint = wMint ∧ (Dex.readBytes
  d.data).vaultPda = wVlt ∧ (Dex.readBytes d.data).totalCapital = 2291 ∧ (Dex.readBytes d.data).totalInsurance = 1229 ∧
  (Dex.readBytes d.data).totalResidual = 0 ∧ (Dex.readBytes d.data).totalBuffer = 0) (mkt : ∃ m, c.accts wMkt = some m ∧
  m.owner = wPid ∧ m.data.size = Market.size.toNat ∧ Market.readBytes m.data = wMkt15) (pflW : PflSlot0 wPflW wHdrW15
  wLegW15 c) (pflL : PflSlot0 wPflL wHdrLOpen wLegLOpen c) (vlt : ∃ v, c.accts wVlt = some v ∧ v.owner =
  splTokenProgId) (mint : c.accts wMint = some ⟨wMint, splTokenProgId, 1, mkMintData, false⟩) (liq : c.accts wTokLiq
  = some ⟨wTokLiq, splTokenProgId, 1, mkTokData wOracle 0, false⟩) (onlyPfl : ∀ pk pA, c.accts pk = some pA → IsPflAcct
  wPid pA → pk = wPflW ∨ pk = wPflL) (onlyMkt : ∀ mk mA, c.accts mk = some mA → IsMktAcct wPid mA → mk = wMkt)

/-- Compiled trace from clean `InitDex` genesis through winner W's fronting `RefreshLeg` (`c15`). -/
theorem wGenesis_to_c15 : ∃ c1 c15 log15, InitDexStep wW wC0 [wPayer] wMint wPayer c1 ∧ DebtChainTrace wW log15 c1
    c15 ∧ (∀ r ∈ log15, AllActiveNoSatLoss wPid r.pre) ∧ traceUncoveredDebt log15 wMkt = 0 ∧ Fronted15 c15 := by
  obtain ⟨c1, c14, _, hInit, hTr14, hNo14, hU14, o14⟩ := wGenesis_to_c14
  obtain ⟨d14, hd14, hd14O, hd14S, hd14M, _, hd14QM, hd14VP, _, hd14TC, hd14TI, hd14TR, _, hd14TB⟩ := o14.dex
  obtain ⟨m14, hm14, hm14O, hm14S, hm14R⟩ := o14.mkt
  obtain ⟨v14, hv14, hv14O, _⟩ := o14.vlt
  obtain ⟨fW14, hfW14, hfW14O, hfW14S, hfW14H, hfW140, hfW14Rest⟩ := o14.pflW
  obtain ⟨fL14, hfL14, hfL14O, hfL14S, hfL14H, hfL140, hfL14Rest⟩ := o14.pflL
  have hB15 : AgaveTxBounds c14 (op17Metas wDex wMkt wPflW) [] refreshIx := wBounds o14.db (by decide) (by decide)
    (by decide)
  have hMd14 : markedD _ wHdrWOpen wLegWOpen (wMktAt 1771 13) = Dex.readBytes d14.data := ite_eq_right (by decide)
  obtain ⟨t15, nM15, nI15, hDisp15, hNm15, hNi15, ⟨d15, m15, fW15, hd15, hm15, hfW15, hd15O, hm15O, hfW15O, hd15S,
      hm15S, hfW15S, hd15R, hm15R, hfW15H, hfW150, hfW15Rest⟩, hFr15⟩ := op10_refreshWinner_open_exact_constructive
    c14 wPid wDex wMkt wPflW d14 m14 fW14 hB15 (by decide) hd14 hm14 hfW14 ⟨hd14O, hm14O, hfW14O⟩ ⟨hd14S, hm14S,
    hfW14S⟩ 0 {
    magic := ⟨hd14M, hm14R ▸ rfl, hfW14H ▸ rfl⟩, linked := ⟨hm14R ▸ rfl, hfW14H ▸ rfl⟩, index := by decide
    first := fun _ hj => absurd hj (Nat.not_lt_zero _), target := hm14R ▸ hfW140 ▸ ⟨by decide, rfl, rfl⟩
    side := hfW140.symm ▸ by decide, risk := hfW140.symm ▸ by decide, live := hm14R ▸ hfW140 ▸ ⟨rfl, by decide, by
      decide, by decide⟩, nonbankrupt := hm14R ▸ hfW14H ▸ hfW140 ▸ by decide, fits := {
      loss := fun hLt => absurd (hm14R ▸ hfW140 ▸ hLt) (by decide), payout := hm14R ▸ hfW14H ▸ hfW140 ▸ hMd14 ▸ ⟨by
        decide, hd14TR.symm ▸ by decide, fun _ => by decide, fun _ => hd14TI.symm ▸ by decide, fun _ => by decide, by
        decide, hd14TC.symm ▸ by decide, by decide, by decide⟩, margins := hm14R ▸ hfW14H ▸ hfW140 ▸ fun _ _ _ _ hP =>
        by
          rw [hMd14] at hP
          cases hP
          all_goals unfold SyncFits
          all_goals decide } } (hm14R ▸ hfW140 ▸ by decide) (hm14R ▸ hfW14H ▸ hfW140 ▸ by
      unfold PoolOrFrontFunded
      decide) (hm14R ▸ hfW14H ▸ hfW140 ▸ by
      unfold SyncFits
      decide)
  have hT15 := wStep_append hTr14 rfl rfl (wLiveStep (o := .refreshLeg) hB15 (by decide) (by decide) (by decide) (fun
    h => by cases h) hDisp15) hNo14 (openAt_noSat (by decide) (by decide) o14) hU14 rfl
  have hfW140' : portfolioLayout.readSlotBytes fW14.data (0 : UInt64).toNat = wLegWOpen := hfW140
  have hm15Eq : Market.readBytes m15.data = wMkt15 := hm15R ▸ hm14R ▸ hfW14H ▸ hfW140' ▸ by decide
  have hNmEq : nM15 = 1099 := UInt64.toNat_inj.mp (hNm15 ▸ hm14R ▸ hfW14H ▸ hfW140' ▸ by decide)
  have hNiEq : nI15 = 1276 := UInt64.toNat_inj.mp (hNi15 ▸ hm14R ▸ hfW14H ▸ hfW140' ▸ by decide)
  have hfW15HEq : PortfolioHeader.readBytes fW15.data = wHdrW15 := hfW15H ▸ hNmEq ▸ hNiEq ▸ hm14R ▸ hfW14H ▸ hfW140' ▸
    by decide
  have hD15Eq : Dex.readBytes d15.data = { Dex.readBytes d14.data with
    totalResidual := (Dex.readBytes d14.data).totalResidual - 0, totalInsurance := (Dex.readBytes
    d14.data).totalInsurance - 771, totalCapital := (Dex.readBytes d14.data).totalCapital + 771 } := hd15R ▸ hm14R ▸
    hfW14H ▸ hfW140' ▸ rfl
  have hd15M : (Dex.readBytes d15.data).magic = MAGIC_DEX := hD15Eq ▸ hd14M
  refine ⟨c1, _, _, hInit, hT15.1, hT15.2.1, hT15.2.2, ⟨o14.slot, npb_upd3 o14.db hd15 hm15 hfW15 hFr15 (hd15S ▸ hd14S
    ▸ by decide) (hm15S ▸ hm14S ▸ by decide) (hfW15S ▸ hfW14S ▸ by decide), ⟨d15, hd15, hd15O, hd15S.trans hd14S,
    hd15M, hD15Eq ▸ hd14QM, hD15Eq ▸ hd14VP, by simp [hD15Eq, hd14TC], by simp [hD15Eq, hd14TI], by simp [hD15Eq,
    hd14TR], hD15Eq ▸ hd14TB⟩, ⟨m15, hm15, hm15O, hm15S.trans hm14S, hm15Eq⟩, ⟨fW15, hfW15, hfW15O, hfW15S.trans
    hfW14S, hfW15HEq, by
      change portfolioLayout.readSlotBytes fW15.data (0 : UInt64).toNat = wLegW15
      rw [hfW150, hNmEq, hNiEq, hm14R, hfW14H, hfW140', o14.slot]
      decide, fun j hj hne => (hfW15Rest j hj hne).trans (hfW14Rest j hj hne)⟩, ⟨fL14, (hFr15 wPflL (by decide) (by
    decide) (by decide)).trans hfL14, hfL14O, hfL14S, hfL14H, hfL140, hfL14Rest⟩, ⟨v14, (hFr15 wVlt (by decide) (by
    decide) (by decide)).trans hv14, hv14O⟩, (hFr15 wMint (by decide) (by decide) (by decide)).trans (o14.clean_ne.trans
    wC0_acct_mint), (hFr15 wTokLiq (by decide) (by decide) (by decide)).trans (o14.clean_ne.trans wC0_acct_tokLiq),
    onlyPfl_upd3 hd15 hm15 hfW15 hFr15 (fun h => (by decide : MAGIC_DEX ≠ MAGIC_PORTFOLIO) (hd15M.symm.trans h.2.2))
    (fun h => (by decide : MAGIC_MARKET ≠ MAGIC_PORTFOLIO) ((congrArg Market.magic hm15Eq).symm.trans h.2.2)) (Or.inl
    rfl) o14.onlyPfl, onlyMkt_upd3 hd15 hfW15 hFr15 (fun h => (by decide : MAGIC_DEX ≠ MAGIC_MARKET) (hd15M.symm.trans
    h.2.2)) rfl (fun h => (by decide : MAGIC_PORTFOLIO ≠ MAGIC_MARKET) ((congrArg PortfolioHeader.magic hfW15HEq).symm
    |>.trans h.2.2)) o14.onlyMkt⟩⟩

structure Mode0RepayArith (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) (slot : UInt64) : Prop where
  (activeMarket : M.status = STATUS_ACTIVE) (activeLeg : L.active ≠ 0) (balOi : M.oiLong = M.oiShort) (fresh : (if slot
  ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness) (openLeg : L.side = SIDE_LONG ∨ L.side =
  SIDE_SHORT) (risk : 0 < L.rawBasis.toNat) (fits : SyncFits L M H) (liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong
  else M.oiShort).toNat) (cachedPos : 0 < L.cachedMm.toNat) (shortfall : 0 < legShortfallNat H L M) (feeLe :
  M.liqFeeBps.toNat ≤ BPS_DEN.toNat) (count : 1 ≤ M.activeLegs.toNat) (totPnl : L.posPnl.toNat ≤ M.totalPosPnl.toNat)
  (capDex : H.capital.toNat + L.lockedMm.toNat ≤ D.totalCapital.toNat) (bufDex : M.buffer.toNat ≤ D.totalBuffer.toNat)
  (rawFits : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) (insMktFit :
  M.insurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64) (insDexFit : D.totalInsurance.toNat
  + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64) (realMktFit : M.realizedPool.toNat + M.buffer.toNat +
  H.capital.toNat + L.lockedMm.toNat < 2 ^ 64) (resDexFit : D.totalResidual.toNat + M.buffer.toNat + H.capital.toNat +
  L.lockedMm.toNat < 2 ^ 64) (oiLongLe : M.oiLong.toNat ≤ M.rawBasisLong.toNat) (oiShortLe : M.oiShort.toNat ≤
  M.rawBasisShort.toNat) (mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat <
  2 ^ 64) (im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)

/-- Chain-level inputs for Mode 0 liquidation on a single-leg portfolio with arbitrary positive repayment. -/
structure Mode0RepayConds (c : Chain) (pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey : Pubkey) where
  (bounds : AgaveTxBounds c (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []) [] liqMode0Ix) (d m
  f q mint v : ChainAcct) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
  (hq : c.accts liqTokKey = some q) (hmint : c.accts mintKey = some mint) (hv : c.accts vaultKey = some v) (keys :
  [dexKey, mktKey, pflKey, liqTokKey, mintKey, vaultKey, tokProgKey].Nodup) (owner : d.owner = pid ∧ m.owner = pid ∧
  f.owner = pid) (mintOwner : mint.owner = tokProgKey) (vaultOwner : v.owner = tokProgKey) (i : UInt64) (idx : i.toNat <
  8) (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧ f.data.size =
  portfolioLayout.totalSize.toNat) (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic =
  MAGIC_MARKET ∧ (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO) (linked : (Market.readBytes m.data).dex =
  dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey) (vault : (Dex.readBytes d.data).quoteMint = mintKey ∧
  (Dex.readBytes d.data).vaultPda = vaultKey ∧ tokProgKey = ⟨SPL_TOK_W0, SPL_TOK_W1, SPL_TOK_W2, SPL_TOK_W3⟩) (first :
  ∀ j < i.toNat, (portfolioLayout.readSlotBytes f.data j).active = 0 ∨ (portfolioLayout.readSlotBytes f.data j).marketId
  ≠ (Market.readBytes m.data).marketId) (target : (portfolioLayout.readSlotBytes f.data i.toNat).marketId =
  (Market.readBytes m.data).marketId ∧ (portfolioLayout.readSlotBytes f.data i.toNat).market = mktKey) (otherZero : ∀ j
  < 8, j ≠ i.toNat → portfolioLayout.readSlotBytes f.data j = zeroLeg) (singleLock : (PortfolioHeader.readBytes
  f.data).totalLockedMm = (portfolioLayout.readSlotBytes f.data i.toNat).lockedMm) (singleMm :
  (PortfolioHeader.readBytes f.data).totalMm = (portfolioLayout.readSlotBytes f.data i.toNat).cachedMm) (singleIm :
  (PortfolioHeader.readBytes f.data).totalIm = (portfolioLayout.readSlotBytes f.data i.toNat).cachedIm) (arith :
  Mode0RepayArith (Dex.readBytes d.data) (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
  (portfolioLayout.readSlotBytes f.data i.toNat) c.slot)

theorem mode0_mktHdr_facts {c metas sg ix pid} (b : TxSlotBundle c metas sg ix pid 7) (nd : ∀ j : Fin 7, b.nonDup j
    = true) (facts : ∀ j : Fin 7, SlotFacts b j.val j.isLt) {m : ChainAcct} (am : b.acct 1 = m) (hmO : m.owner = pid)
    (hmS : m.data.size = Market.size.toNat) {mktKey : Pubkey} (hmKey : mktKey = b.key 1) {clk : SvmState}
    (clockFrame : MemStackOr b.sPre clk (fun _ => False)) {pL : Ptr} (wall : ∀ {x}, Op17Wall (b.dataPtr 0) (b.dataPtr
    1) (b.dataPtr 2) pL x → b.inDirtyDataSlots [0, 1, 2] x) : (∀ u, MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr
    1) (b.dataPtr 2) pL) → readPubkey u (AccountView.ownerPtr (b.slotPtr 1)) = readPubkey u b.progIdPtr ∧ u.readU64
    (b.slotPtr 1 + ABI.accDataLenOffset) = Market.size ∧ readPubkey u (AccountView.keyPtr (b.slotPtr 1)) = mktKey) ∧ (∀
    x, (inSpan (AccountView.keyPtr (b.slotPtr 1)) 32 x ∨ inSpan (AccountView.ownerPtr (b.slotPtr 1)) 32 x ∨ inSpan
    (b.slotPtr 1 + ABI.accDataLenOffset) 8 x ∨ inSpan b.progIdPtr 32 x) → ¬ Op17Wall (b.dataPtr 0) (b.dataPtr 1)
    (b.dataPtr 2) pL x) ∧ (SpanValid (AccountView.keyPtr (b.slotPtr 1)) 32 ∧ SpanValid (AccountView.ownerPtr (b.slotPtr
    1)) 32 ∧ SpanValid (b.slotPtr 1 + ABI.accDataLenOffset) 8 ∧ SpanValid b.progIdPtr 32) := ⟨fun u hu =>
  let wrU := MemStackOr.stack_then clockFrame (hu.weaken fun _ => wall)
  let hdr := am ▸ b.slot_hdr_info_of_unchanged (nd 1) (b.hdr_unchanged_of_inDirtyDataSlots wrU (nd 1))
  ⟨hdr.2.1.trans (hmO.trans (TypedLiqForwardHelpers.bundle_progId_stable b wrU (nd 1)).symm), hdr.2.2.1.trans (by rw
    [hmS, UInt64.ofNat_toNat]), hdr.1.trans hmKey.symm⟩, fun x hx hwl =>
  let go {o w} (h : o.toNat + w.toNat ≤ 88 := by decide) (s : inSpan (b.slotPtr 1 + o) w x) :=
    TypedLiqMultiLegMode1.dirty_disj_slotField b (nd 1) (dirty := [0, 1, 2]) h s (wall hwl)
  hx.elim (go (by decide)) (·.elim (go (by decide)) (·.elim (go (by decide)) fun p =>
    TypedLiqMultiLegMode1.dirty_disj_progId b (nd 0) (dirty := [0, 1, 2]) p (wall hwl))), ⟨slotHdrSpan b facts 1 (off :=
    ABI.accKeyOffset) (w := 32) (by decide), slotHdrSpan b facts 1 (off := ABI.accOwnerOffset) (w := 32) (by decide),
    slotHdrSpan b facts 1 (off := ABI.accDataLenOffset) (w := 8) (by decide), ⟨(fun _ _ _ => by omega) (facts 0).above
    (b.disj_stack (nd 0)).1 (b.disj_progId (nd 0)), (b.disj_progId (nd 0)).2⟩⟩⟩

end Percolator.Verify.AbstractResolveDebtFronted

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtFronted."
