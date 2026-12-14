import Percolator.Verify.TypedResolveDebtWitnessEnd1
import Percolator.Verify.TypedResolveDebtWitnessEndB
import Percolator.Verify.TypedGeneralLiveness
/-! Bankruptcy Liquidation Step (`c15 → c16`, Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtWitnessEnd2
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.Verify.ChainLiveness
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedGenesisReachable
open Percolator.Verify.TypedResolveFrontedDebt
open Percolator.Verify.TypedResolveDebtBase Percolator.Verify.TypedResolveDebtSteps
open Percolator.Verify.TypedResolveDebtTrace
open Percolator.Verify.TypedResolveDebtWitnessFixture
open Percolator.Verify.TypedResolveDebtWitnessMidA Percolator.Verify.TypedResolveDebtWitnessMid1
open Percolator.Verify.TypedResolveDebtWitnessEndA Percolator.Verify.TypedResolveDebtWitnessEndB
open Percolator.Verify.TypedResolveDebtWitnessEnd1
open Percolator.Verify.TypedLiqChainCommit Percolator.Verify.TypedLiqMultiLegExists
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedWindDownTrace
/-- Post-liquidation state `c16`: `wMkt16` in `STATUS_WINDDOWN` with `insFronted = 51`. -/
structure PostLiq16 (c : Chain) : Prop where
  db : NonPayerBounded c
  dex : ∃ d, c.accts wDex = some d ∧ d.owner = wPid ∧ d.data.size = Dex.size.toNat ∧
    (Dex.readBytes d.data).magic = MAGIC_DEX
  mkt : ∃ m, c.accts wMkt = some m ∧ m.owner = wPid ∧ m.data.size = Market.size.toNat ∧
    Market.readBytes m.data = wMkt16
  pflW : ∃ f, c.accts wPflW = some f ∧ f.owner = wPid ∧ f.data.size = portfolioLayout.totalSize.toNat ∧
    PortfolioHeader.readBytes f.data = wHdrW15 ∧
    portfolioLayout.readSlotBytes f.data 0 = wLegW15 ∧
    (∀ j, j < MAX_LEGS.toNat → j ≠ 0 → portfolioLayout.readSlotBytes f.data j = zeroLeg)
  noSat : AllActiveNoSatLoss wPid c
private theorem lossDex_magic (D : Dex) (M : Market) (c capDeb : UInt64) :
    (lossDex D M c capDeb).magic = D.magic := rfl
private theorem legUncoveredDebt_wL15 :
    legUncoveredDebt wMkt15 wHdrLOpen wLegLOpen = 51 := by
  unfold legUncoveredDebt TypedResolveDebtBase.legLossNat TypedAdlSafety.ceilDivN
  rw [ite_eq_right (by
    dsimp only [wMkt15, wLegLOpen, TypedChainComposition.kSideOf, SIDE_SHORT, SIDE_FLAT]
    decide)]
  dsimp only [wMkt15, wHdrLOpen, wLegLOpen, TypedChainComposition.kSideOf, D, POS_SCALE, K_SCALE]
  decide
private theorem recUncoveredDebt_liq16 {c15 post : AccountDb} {m15 fL15 : ChainAcct}
    (hm15 : c15.accts wMkt = some m15) (hfL15 : c15.accts wPflL = some fL15)
    (hm15Eq : Market.readBytes m15.data = wMkt15)
    (hfL15H : PortfolioHeader.readBytes fL15.data = wHdrLOpen)
    (hfL150 : portfolioLayout.readSlotBytes fL15.data 0 = wLegLOpen) :
    recUncoveredDebt ⟨.live .liquidate, c15, post,
      liqMetas wDex wMkt wPflL wTokLiq wMint wVlt splTokenProgId [], liqMode0Ix⟩ wMkt = 51 := by
  dsimp only [recUncoveredDebt]
  have hM1 : metaKeyAt (liqMetas wDex wMkt wPflL wTokLiq wMint wVlt splTokenProgId []) 1 = some wMkt := rfl
  have hM2 : metaKeyAt (liqMetas wDex wMkt wPflL wTokLiq wMint wVlt splTokenProgId []) 2 = some wPflL := rfl
  have hMode : (if 2 ≤ liqMode0Ix.size then byteArrayRead liqMode0Ix 1 else 0) = 0 := by decide
  rw [hM1, hM2, hMode]
  have hCond : (((0 : UInt8) == 0) && (some wMkt == some wMkt)) = true := by decide
  rw [ite_eq_left hCond]
  dsimp only [acctPairDebt]
  rw [hm15, hfL15]
  dsimp only [slotUncoveredDebt]
  have hF : findLegIdx fL15 (mktOf m15).marketId = some 0 := by
    unfold findLegIdx
    have hM : mktOf m15 = wMkt15 := hm15Eq
    have hL : legOf fL15 0 = wLegLOpen := hfL150
    rw [hM]
    change (List.range 8).find? _ = some 0
    rw [show List.range 8 = 0 :: [1, 2, 3, 4, 5, 6, 7] from rfl, List.find?_cons]
    have hP : ((legOf fL15 0).active != 0 && (legOf fL15 0).marketId == wMkt15.marketId) = true := by
      rw [hL]
      decide
    rw [hP]
  rw [hF]
  dsimp only
  have hM : mktOf m15 = wMkt15 := hm15Eq
  have hH : pflOf fL15 = wHdrLOpen := hfL15H
  have hL : legOf fL15 0 = wLegLOpen := hfL150
  rw [hM, hH, hL]
  have hEqMk : (wLegLOpen.market == wMkt) = true := by decide
  rw [ite_eq_left hEqMk]
  exact legUncoveredDebt_wL15
private abbrev mkC16Conds {c15 : Chain} {d15 m15 fL15 v15 : ChainAcct}
    (hB16 : AgaveTxBounds c15 (liqMetas wDex wMkt wPflL wTokLiq wMint wVlt splTokenProgId []) [] liqMode0Ix)
    (hd15 : c15.accts wDex = some d15) (hd15O : d15.owner = wPid) (hd15S : d15.data.size = Dex.size.toNat)
    (hd15M : (Dex.readBytes d15.data).magic = MAGIC_DEX) (hd15QM : (Dex.readBytes d15.data).quoteMint = wMint)
    (hd15VP : (Dex.readBytes d15.data).vaultPda = wVlt)
    (hd15TC : (Dex.readBytes d15.data).totalCapital = 2291) (hd15TI : (Dex.readBytes d15.data).totalInsurance = 1229)
    (hd15TR : (Dex.readBytes d15.data).totalResidual = 0) (hd15TB : (Dex.readBytes d15.data).totalBuffer = 0)
    (hm15 : c15.accts wMkt = some m15) (hm15O : m15.owner = wPid) (hm15S : m15.data.size = Market.size.toNat)
    (hm15Eq : Market.readBytes m15.data = wMkt15)
    (hfL15 : c15.accts wPflL = some fL15) (hfL15O : fL15.owner = wPid)
    (hfL15S : fL15.data.size = portfolioLayout.totalSize.toNat)
    (hfL15H : PortfolioHeader.readBytes fL15.data = wHdrLOpen)
    (hfL150 : portfolioLayout.readSlotBytes fL15.data 0 = wLegLOpen)
    (hfL15Rest : ∀ j, j < MAX_LEGS.toNat → j ≠ 0 → portfolioLayout.readSlotBytes fL15.data j = zeroLeg)
    (hv15 : c15.accts wVlt = some v15) (hv15O : v15.owner = splTokenProgId)
    (hLiq : c15.accts wTokLiq = some ⟨wTokLiq, splTokenProgId, 1, mkTokData wOracle 0, false⟩)
    (hMint : c15.accts wMint = some ⟨wMint, splTokenProgId, 1, mkMintData, false⟩)
    (hSlot : c15.slot = 13) :
    Mode0RepayConds c15 wPid wDex wMkt wPflL wTokLiq wMint wVlt splTokenProgId :=
  have hfL150' : portfolioLayout.readSlotBytes fL15.data (0 : UInt64).toNat = wLegLOpen := hfL150
  { bounds := hB16, d := d15, m := m15, f := fL15
    q := ⟨wTokLiq, splTokenProgId, 1, mkTokData wOracle 0, false⟩
    mint := ⟨wMint, splTokenProgId, 1, mkMintData, false⟩, v := v15
    hd := hd15, hm := hm15, hf := hfL15, hq := hLiq, hmint := hMint, hv := hv15
    keys := by decide, owner := ⟨hd15O, hm15O, hfL15O⟩, size := ⟨hd15S, hm15S, hfL15S⟩
    magic := ⟨hd15M, hm15Eq ▸ rfl, hfL15H ▸ rfl⟩
    linked := ⟨hm15Eq ▸ rfl, hfL15H ▸ rfl⟩, vault := ⟨hd15QM, hd15VP, rfl⟩
    mintOwner := rfl, vaultOwner := hv15O, i := 0, idx := by decide
    first := fun j hj => absurd hj (by change ¬ j < 0
                                       omega)
    target := ⟨hm15Eq ▸ hfL150' ▸ rfl, hfL150' ▸ rfl⟩, otherZero := hfL15Rest
    singleLock := (congrArg PortfolioHeader.totalLockedMm hfL15H).trans (congrArg Leg.lockedMm hfL150').symm
    singleMm := (congrArg PortfolioHeader.totalMm hfL15H).trans (congrArg Leg.cachedMm hfL150').symm
    singleIm := (congrArg PortfolioHeader.totalIm hfL15H).trans (congrArg Leg.cachedIm hfL150').symm
    activeMarket := hm15Eq ▸ rfl
    fresh := by rw [hm15Eq, hSlot]
                decide
    activeLeg := hfL150' ▸ (by decide), openLeg := Or.inr (hfL150' ▸ rfl)
    risk := hfL150' ▸ (by decide)
    liveOi := by rw [hm15Eq, hfL150']
                 decide
    cachedPos := hfL150' ▸ (by decide)
    shortfall := by rw [hm15Eq, hfL15H, hfL150']
                    decide
    fits := by rw [hm15Eq, hfL15H, hfL150']
               unfold SyncFits
               decide
    totPnl := by rw [hm15Eq, hfL150']
                 decide
    capDex := by rw [hd15TC, hfL15H, hfL150']
                 decide
    bufDex := by rw [hm15Eq, hd15TB]
                 decide
    insMktFit := by rw [hm15Eq, hfL15H, hfL150']
                    decide
    insDexFit := by rw [hd15TI, hm15Eq, hfL15H, hfL150']
                    decide
    realMktFit := by rw [hm15Eq, hfL15H, hfL150']
                     decide
    resDexFit := by rw [hd15TR, hm15Eq, hfL15H, hfL150']
                    decide
    feeLe := by rw [hm15Eq]
                decide
    rawFits := by rw [hm15Eq, hfL150']
                  decide
    balOi := hm15Eq ▸ rfl
    oiLongLe := by rw [hm15Eq]
                   decide
    oiShortLe := by rw [hm15Eq]
                    decide
    count := by rw [hm15Eq]
                decide
    mm := by rw [hm15Eq, hfL15H, hfL150']
             decide
    im := by rw [hm15Eq, hfL15H, hfL150']
             decide }
/-- Compiled `Core.dispatch` trace from clean `InitDex` genesis to post-liquidation `c16`
with exact deterministic `traceUncoveredDebt log16 wMkt = 51`. -/
theorem wGenesis_to_c16 :
    ∃ c1 c16 log16,
      InitDexStep wW wC0 [wPayer] wMint wPayer c1 ∧
      DebtChainTrace wW log16 c1 c16 ∧
      (∀ r ∈ log16, AllActiveNoSatLoss wPid r.pre) ∧
      traceUncoveredDebt log16 wMkt = 51 ∧
      PostLiq16 c16 := by
  obtain ⟨c1, c15, log15, hInit, hTr15, hNo15Pre, hU15, f15⟩ := wGenesis_to_c15
  obtain ⟨d15, hd15, hd15O, hd15S, hd15M, hd15QM, hd15VP, hd15TC, hd15TI, hd15TR, hd15TB⟩ := f15.dex
  obtain ⟨m15, hm15, hm15O, hm15S, hm15Eq⟩ := f15.mkt
  obtain ⟨fW15, hfW15, hfW15O, hfW15S, hfW15HEq, hfW150Eq, hfW15Rest⟩ := f15.pflW
  obtain ⟨fL15, hfL15, hfL15O, hfL15S, hfL15H, hfL150, hfL15Rest⟩ := f15.pflL
  obtain ⟨v15, hv15, hv15O⟩ := f15.vlt
  have hfL150' : portfolioLayout.readSlotBytes fL15.data (0 : UInt64).toNat = wLegLOpen := hfL150
  have hNo15 : AllActiveNoSatLoss wPid c15 := by
    intro mk mA pk pA j hma hmi hpa hpi hj hAct _
    have hMk := f15.onlyMkt mk mA hma hmi
    subst hMk
    rw [hm15] at hma
    cases hma
    by_cases hj0 : j = 0
    · subst hj0
      rcases f15.onlyPfl pk pA hpa hpi with rfl | rfl
      · rw [hfW15] at hpa
        cases hpa
        have hM : mktOf m15 = wMkt15 := hm15Eq
        have hL : legOf fW15 0 = wLegW15 := hfW150Eq
        rw [hM, hL]
        unfold NoSatLoss
        decide
      · rw [hfL15] at hpa
        cases hpa
        have hM : mktOf m15 = wMkt15 := hm15Eq
        have hL : legOf fL15 0 = wLegLOpen := hfL150
        rw [hM, hL]
        unfold NoSatLoss
        decide
    · rcases f15.onlyPfl pk pA hpa hpi with rfl | rfl
      · rw [hfW15] at hpa
        cases hpa
        have hEq : (legOf fW15 j).active = (portfolioLayout.readSlotBytes fW15.data j).active := rfl
        rw [hEq, hfW15Rest j hj hj0] at hAct
        exact absurd rfl hAct
      · rw [hfL15] at hpa
        cases hpa
        have hEq : (legOf fL15 j).active = (portfolioLayout.readSlotBytes fL15.data j).active := rfl
        rw [hEq, hfL15Rest j hj hj0] at hAct
        exact absurd rfl hAct
  let liqM := liqMetas wDex wMkt wPflL wTokLiq wMint wVlt splTokenProgId []
  have hB16 : AgaveTxBounds c15 liqM [] liqMode0Ix := wBounds f15.db (by decide) (by decide) (by decide)
  let hC16 := mkC16Conds hB16 hd15 hd15O hd15S hd15M hd15QM hd15VP hd15TC hd15TI hd15TR hd15TB
    hm15 hm15O hm15S hm15Eq hfL15 hfL15O hfL15S hfL15H hfL150 hfL15Rest hv15 hv15O f15.liq f15.mint f15.slot
  obtain ⟨t16, hDisp16, ⟨d16, m16, fL16, hd16, hm16, hfL16, hd16O, hm16O, _, hd16S, hm16S, hfL16S,
      hd16R, hm16R, hfL16H, hfL160, hfL16Rest⟩, hFr16⟩ :=
    op12_liquidate_mode0_repay_constructive c15 wPid wDex wMkt wPflL wTokLiq wMint wVlt splTokenProgId hC16
      (by rw [hm15Eq, hfL15H, hfL150']
          decide)
  let c16 := commitTx c15 liqM [] t16
  have hStep16 := wLiveStep (o := .liquidate) hB16 (by decide) rfl (by decide)
    (fun _ _ bump => ⟨bump, rfl⟩) hDisp16
  have hU16Rec := recUncoveredDebt_liq16 (post := c16) hm15 hfL15 hm15Eq hfL15H hfL150
  have hm16Eq : Market.readBytes m16.data = wMkt16 := by
    rw [hm16R, hm15Eq, hfL15H, hfL150']
    decide
  have hd16M : (Dex.readBytes d16.data).magic = MAGIC_DEX := by
    rw [hd16R, lossDex_magic]
    exact hd15M
  have hfL16M : (PortfolioHeader.readBytes fL16.data).magic = MAGIC_PORTFOLIO := by
    rw [hfL16H, hfL15H]
    rfl
  have hDb16 : NonPayerBounded c16 := npb_step f15.db (ks := [wDex, wMkt, wPflL])
    (fun k hk => hFr16 k (by simp_all) (by simp_all) (by simp_all)) (fun k a hk _ ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · rw [hd16] at ha
        cases ha
        rw [hd16S, hd15S]
        decide
      · rw [hm16] at ha
        cases ha
        rw [hm16S, hm15S]
        decide
      · rw [hfL16] at ha
        cases ha
        rw [hfL16S, hfL15S]
        decide)
  have hOnlyPfl16 := onlyPfl_upd3 hd16 hm16 hfL16 hFr16
    (fun h => (by decide : MAGIC_DEX ≠ MAGIC_PORTFOLIO) (hd16M.symm.trans h.2.2))
    (fun h => (by decide : MAGIC_MARKET ≠ MAGIC_PORTFOLIO) ((congrArg Market.magic hm16Eq).symm.trans h.2.2))
    (Or.inr rfl) f15.onlyPfl
  have hOnlyMkt16 := onlyMkt_upd3 hd16 hfL16 hFr16
    (fun h => (by decide : MAGIC_DEX ≠ MAGIC_MARKET) (hd16M.symm.trans h.2.2)) rfl
    (fun h => (by decide : MAGIC_PORTFOLIO ≠ MAGIC_MARKET) (hfL16M.symm.trans h.2.2)) f15.onlyMkt
  have hfW16 : c16.accts wPflW = some fW15 := (hFr16 wPflW (by decide) (by decide) (by decide)).trans hfW15
  have hNo16 : AllActiveNoSatLoss wPid c16 := by
    intro mk mA pk pA j hma hmi hpa hpi hj hAct _
    have hMk := hOnlyMkt16 mk mA hma hmi
    subst hMk
    rw [hm16] at hma
    cases hma
    by_cases hj0 : j = 0
    · subst hj0
      rcases hOnlyPfl16 pk pA hpa hpi with rfl | rfl
      · rw [hfW16] at hpa
        cases hpa
        have hM : mktOf m16 = wMkt16 := hm16Eq
        have hL : legOf fW15 0 = wLegW15 := hfW150Eq
        rw [hM, hL]
        unfold NoSatLoss
        decide
      · rw [hfL16] at hpa
        cases hpa
        have hEq : (legOf fL16 0).active = (portfolioLayout.readSlotBytes fL16.data (0 : UInt64).toNat).active := rfl
        rw [hEq, hfL160] at hAct
        exact absurd rfl hAct
    · rcases hOnlyPfl16 pk pA hpa hpi with rfl | rfl
      · rw [hfW16] at hpa
        cases hpa
        have hEq : (legOf fW15 j).active = (portfolioLayout.readSlotBytes fW15.data j).active := rfl
        rw [hEq, hfW15Rest j hj hj0] at hAct
        exact absurd rfl hAct
      · rw [hfL16] at hpa
        cases hpa
        have hEq : (legOf fL16 j).active = (portfolioLayout.readSlotBytes fL16.data j).active := rfl
        rw [hEq, hfL16Rest j hj hj0, hfL15Rest j hj hj0] at hAct
        exact absurd rfl hAct
  refine ⟨c1, c16, _, hInit, DebtChainTrace.step hTr15 rfl rfl hStep16, ?_, ?_,
    ⟨hDb16, ⟨d16, hd16, hd16O, hd16S.trans hd15S, hd16M⟩,
      ⟨m16, hm16, hm16O, hm16S.trans hm15S, hm16Eq⟩,
      ⟨fW15, hfW16, hfW15O, hfW15S, hfW15HEq, hfW150Eq, hfW15Rest⟩, hNo16⟩⟩
  · intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with h | rfl
    · exact hNo15Pre r h
    · exact hNo15
  · rw [traceUncoveredDebt_append, hU15]
    simp only [traceUncoveredDebt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.zero_add, Nat.add_zero]
    exact hU16Rec
#print axioms wGenesis_to_c16
end Percolator.Verify.TypedResolveDebtWitnessEnd2
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtWitnessEnd2."
