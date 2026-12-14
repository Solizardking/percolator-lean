import Percolator.Verify.TypedResolveDebtWitnessEnd2
import Percolator.Verify.TypedGeneralLiveness
/-! Wind-Down ClearDeadLeg Step (`c16 → c17`, Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtWitnessEnd
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.Verify.ChainLiveness
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedGenesisReachable
open Percolator.Verify.TypedResolveFrontedDebt
open Percolator.Verify.TypedResolveDebtBase Percolator.Verify.TypedResolveDebtSteps
open Percolator.Verify.TypedResolveDebtTrace
open Percolator.Verify.TypedResolveDebtWitnessFixture
open Percolator.Verify.TypedResolveDebtWitnessMidA Percolator.Verify.TypedResolveDebtWitnessMid1
open Percolator.Verify.TypedResolveDebtWitnessEnd1 Percolator.Verify.TypedResolveDebtWitnessEnd2
open Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
/-- Ready-to-resolve post-wind-down state `c17` with `insFronted = 51` and `insurance = 1949`. -/
structure ReadyResolve (c : Chain) : Prop where
  db : NonPayerBounded c
  dex : ∃ d, c.accts wDex = some d ∧ d.owner = wPid ∧ d.data.size = Dex.size.toNat ∧
    (Dex.readBytes d.data).magic = MAGIC_DEX
  mkt : ∃ m, c.accts wMkt = some m ∧ m.owner = wPid ∧ m.data.size = Market.size.toNat ∧
    Market.readBytes m.data = wMkt17
private theorem legUncoveredDebt_wW16 :
    legUncoveredDebt wMkt16 wHdrW15 wLegW15 = 0 := by
  unfold legUncoveredDebt TypedResolveDebtBase.legLossNat
  rw [ite_eq_left (by
    dsimp only [wMkt16, wLegW15, TypedChainComposition.kSideOf, SIDE_LONG, SIDE_FLAT]
    decide)]
  rfl
private theorem recUncoveredDebt_clr17 {c16 post : AccountDb} {m16 fW15 : ChainAcct}
    (hm16 : c16.accts wMkt = some m16) (hfW16 : c16.accts wPflW = some fW15)
    (hm16Eq : Market.readBytes m16.data = wMkt16)
    (hfW15HEq : PortfolioHeader.readBytes fW15.data = wHdrW15)
    (hfW150Eq : portfolioLayout.readSlotBytes fW15.data 0 = wLegW15) :
    recUncoveredDebt ⟨.live .clearDeadLeg, c16, post,
      op17Metas wDex wMkt wPflW, clearDeadIx⟩ wMkt = 0 := by
  dsimp only [recUncoveredDebt]
  have hM1 : metaKeyAt (op17Metas wDex wMkt wPflW) 1 = some wMkt := rfl
  have hM2 : metaKeyAt (op17Metas wDex wMkt wPflW) 2 = some wPflW := rfl
  rw [hM1, hM2]
  have hCond : (some wMkt == some wMkt) = true := by decide
  rw [ite_eq_left hCond]
  dsimp only [acctPairDebt]
  rw [hm16, hfW16]
  dsimp only [slotUncoveredDebt]
  have hF : findLegIdx fW15 (mktOf m16).marketId = some 0 := by
    unfold findLegIdx
    have hM : mktOf m16 = wMkt16 := hm16Eq
    have hL : legOf fW15 0 = wLegW15 := hfW150Eq
    rw [hM]
    change (List.range 8).find? _ = some 0
    rw [show List.range 8 = 0 :: [1, 2, 3, 4, 5, 6, 7] from rfl, List.find?_cons]
    have hP : ((legOf fW15 0).active != 0 && (legOf fW15 0).marketId == wMkt16.marketId) = true := by
      rw [hL]
      decide
    rw [hP]
  rw [hF]
  dsimp only
  have hM : mktOf m16 = wMkt16 := hm16Eq
  have hH : pflOf fW15 = wHdrW15 := hfW15HEq
  have hL : legOf fW15 0 = wLegW15 := hfW150Eq
  rw [hM, hH, hL]
  have hEqMk : (wLegW15.market == wMkt) = true := by decide
  rw [ite_eq_left hEqMk]
  exact legUncoveredDebt_wW16
/-- Full compiled `Core.dispatch` trace from clean `InitDex` genesis to ready-to-resolve `c17`
with exact deterministic `traceUncoveredDebt log17 wMkt = 51` and `AllActiveNoSatLoss` everywhere. -/
theorem wGenesis_to_c17 :
    ∃ c1 c17 log17,
      InitDexStep wW wC0 [wPayer] wMint wPayer c1 ∧
      DebtChainTrace wW log17 c1 c17 ∧
      (∀ r ∈ log17, AllActiveNoSatLoss wPid r.pre) ∧
      traceUncoveredDebt log17 wMkt = 51 ∧
      ReadyResolve c17 := by
  obtain ⟨c1, c16, log16, hInit, hTr16, hNo16Pre, hU16, f16⟩ := wGenesis_to_c16
  obtain ⟨d16, hd16, hd16O, hd16S, hd16M⟩ := f16.dex
  obtain ⟨m16, hm16, hm16O, hm16S, hm16Eq⟩ := f16.mkt
  obtain ⟨fW15, hfW16, hfW15O, hfW15S, hfW15HEq, hfW150Eq, _⟩ := f16.pflW
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have hfW150Eq' : portfolioLayout.readSlotBytes fW15.data (0 : UInt64).toNat = wLegW15 := hfW150Eq
  have hB17 : AgaveTxBounds c16 (op17Metas wDex wMkt wPflW) [] clearDeadIx :=
    wBounds f16.db (by decide) (by decide) (by decide)
  obtain ⟨t17, _, hDisp17, ⟨d17, m17, fW17, hd17, hm17, hfW17, hd17O, hm17O, _, hd17S, hm17S, hfW17S,
      hd17R, hm17R, _, _, _, _⟩, hFr17⟩ :=
    op13_clearDeadLeg_winddown_nonlosing c16 wPid wDex wMkt wPflW d16 m16 fW15 hB17 (by decide)
      hd16 hm16 hfW16 ⟨hd16O, hm16O, hfW15O⟩ ⟨hd16S, hm16S, hfW15S⟩
      ⟨hd16M, hm16Eq ▸ rfl, hfW15HEq ▸ rfl⟩ ⟨hm16Eq ▸ rfl, hfW15HEq ▸ rfl⟩ (hm16Eq ▸ rfl)
      0 (by decide) (fun j hj => absurd hj (by rw [h0]
                                               omega))
      ⟨hfW150Eq' ▸ (by decide), hm16Eq ▸ hfW150Eq' ▸ rfl, hfW150Eq' ▸ rfl, hfW150Eq' ▸ (by decide),
        hfW150Eq' ▸ (by decide)⟩
      (by rw [hm16Eq, hfW150Eq']
          decide)
      (by rw [hm16Eq, hfW150Eq']
          decide)
      (by rw [hm16Eq]
          decide)
      (by rw [hm16Eq, hfW15HEq, hfW150Eq']
          decide)
      (by rw [hfW15HEq, hfW150Eq']
          decide)
      (by rw [hfW15HEq]
          decide)
  let c17 := commitTx c16 (op17Metas wDex wMkt wPflW) [] t17
  have hStep17 := wLiveStep (o := .clearDeadLeg) hB17 (by decide) rfl (by decide)
    (fun h => by cases h) hDisp17
  have hU17Rec := recUncoveredDebt_clr17 (post := c17) hm16 hfW16 hm16Eq hfW15HEq hfW150Eq
  have hDb17 : NonPayerBounded c17 := npb_step f16.db (ks := [wDex, wMkt, wPflW])
    (fun k hk => hFr17 k (by simp_all) (by simp_all) (by simp_all)) (fun k a hk _ ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · rw [hd17] at ha
        cases ha
        rw [hd17S, hd16S]
        decide
      · rw [hm17] at ha
        cases ha
        rw [hm17S, hm16S]
        decide
      · rw [hfW17] at ha
        cases ha
        rw [hfW17S, hfW15S]
        decide)
  have hm17Eq : Market.readBytes m17.data = wMkt17 := by
    rw [hm17R, hm16Eq, hfW150Eq']
    decide
  refine ⟨c1, c17, _, hInit, DebtChainTrace.step hTr16 rfl rfl hStep17, ?_, ?_,
    ⟨hDb17, ⟨d17, hd17, hd17O, hd17S.trans hd16S, hd17R ▸ hd16M⟩,
      ⟨m17, hm17, hm17O, hm17S.trans hm16S, hm17Eq⟩⟩⟩
  · intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with h | rfl
    · exact hNo16Pre r h
    · exact f16.noSat
  · rw [traceUncoveredDebt_append, hU16]
    simp only [traceUncoveredDebt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
    rw [hU17Rec]
#print axioms wGenesis_to_c17
end Percolator.Verify.TypedResolveDebtWitnessEnd
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtWitnessEnd."
