import Percolator.Verify.TypedResolveDebtWitnessMid2
import Percolator.Verify.TypedTradeOpenChain

/-!
# Concrete Genesis-to-Resolve Witness: Trade & Oracle Rally `c7 → c14` (Issue #158)

Chains compiled `Core.dispatch` from `SetupC7 c7` through Op 11 (`Trade` Open,
`qty = POS_SCALE @ 1000`) and 6×(`tick +2` + Op 4 `UpdateOracle`: `1000 → 1100 →
1210 → 1331 → 1464 → 1610 → 1771` at slots `3, 5, 7, 9, 11, 13`) to `OpenAt 1771 13 c14`.
-/

namespace Percolator.Verify.TypedResolveDebtWitnessMid

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.Verify.ChainLiveness
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedGenesisReachable
open Percolator.Verify.TypedResolveFrontedDebt
open Percolator.Verify.TypedResolveDebtBase Percolator.Verify.TypedResolveDebtSteps
open Percolator.Verify.TypedResolveDebtTrace
open Percolator.Verify.TypedResolveDebtWitnessFixture
open Percolator.Verify.TypedResolveDebtWitnessMidA Percolator.Verify.TypedResolveDebtWitnessMidB
open Percolator.Verify.TypedResolveDebtWitnessMid1 Percolator.Verify.TypedResolveDebtWitnessMid2
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeOpenCore
open Percolator.Verify.TypedTradeOpenChain

/-- Full compiled `Core.dispatch` trace from clean `InitDex` genesis through Trade Open + 6-step rally to `1771`. -/
theorem wGenesis_to_c14 :
    ∃ c1 c14 log14,
      InitDexStep wW wC0 [wPayer] wMint wPayer c1 ∧
      DebtChainTrace wW log14 c1 c14 ∧
      (∀ r ∈ log14, AllActiveNoSatLoss wPid r.pre) ∧
      traceUncoveredDebt log14 wMkt = 0 ∧
      OpenAt 1771 13 c14 := by
  obtain ⟨c1, c7, logA, hInit, hTr7, hNo7, hU7, s7⟩ := wSetup_to_c7
  obtain ⟨d7, hd7, hd7O, hd7S, hd7M, hd7Dec, hd7QM, hd7VP, hd7VB, hd7TC, hd7TI, hd7TR, hd7TW, hd7TB⟩ := s7.dex
  obtain ⟨m7, hm7, hm7O, hm7S, hm7R⟩ := s7.mkt
  obtain ⟨fW7, hfW7, hfW7O, hfW7S, hfW7H, hfW7L⟩ := s7.pflW
  obtain ⟨fL7, hfL7, hfL7O, hfL7S, hfL7H, hfL7L⟩ := s7.pflL
  have hFlat7 : ∀ pk pA, c7.accts pk = some pA → IsPflAcct wPid pA →
      ∀ j, j < 8 → portfolioLayout.readSlotBytes pA.data j = zeroLeg := fun pk pA ha hp => by
    rcases s7.onlyPfl pk pA ha hp with rfl | rfl
    · rw [hfW7] at ha
      cases ha
      exact hfW7L
    · rw [hfL7] at ha
      cases ha
      exact hfL7L
  have hB8 : AgaveTxBounds c7 (tradeMetas wDex wMkt wPflW wOwnerW wPflL wOwnerL)
      [wOwnerW, wOwnerL] (tradeIx 0 POS_SCALE (Market.readBytes m7.data).markPrice) :=
    wBounds s7.db (by decide) (by decide) (by rw [tradeIx_size]
                                              decide)
  have hOM0 : OpenMode0Data (Dex.readBytes d7.data) (Market.readBytes m7.data)
      (PortfolioHeader.readBytes fW7.data) (PortfolioHeader.readBytes fL7.data) POS_SCALE c7.slot := by
    rw [hm7R, hfW7H, hfL7H, s7.slot]
    refine ⟨rfl, by decide, ⟨rfl, rfl, rfl, rfl⟩, rfl, by decide, by decide, by decide, by decide,
      by decide, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by decide, by decide, by decide, by decide,
      by rw [hd7TC]
         decide, by decide, by rw [hd7TW]
                               decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨t8, hDisp8, _, hCl8, d8, m8, fW8, fL8, hd8, hm8, hfW8, hfL8, hd8O, hm8O, hfW8O, hfL8O,
      hd8S, hm8S, hfW8S, hfL8S, hd8R, hm8R, hfW8H, hfL8H, hfW80, hfL80, hfW8R, hfL8R⟩ :=
    op11_trade_open_constructive c7 wPid wDex wMkt wPflW wOwnerW wPflL wOwnerL d7 m7 fW7 fL7 POS_SCALE
      hB8 (by decide) hd7 hm7 hfW7 hfL7 ⟨hd7O, hm7O, hfW7O, hfL7O⟩ ⟨hd7S, hm7S, hfW7S, hfL7S⟩
      ⟨hd7M, hm7R ▸ rfl, hfW7H ▸ rfl, hfL7H ▸ rfl⟩ ⟨hm7R ▸ rfl, hfW7H ▸ rfl, hfL7H ▸ rfl, hfW7H ▸ rfl, hfL7H ▸ rfl⟩
      (hm7R ▸ (by decide)) hfW7L hfL7L hOM0
  let c8 := commitTx c7 (tradeMetas wDex wMkt wPflW wOwnerW wPflL wOwnerL) [wOwnerW, wOwnerL] t8
  have hT8 := wStep_append hTr7 rfl rfl
    (wLiveStep (o := .trade) hB8 (by rw [tradeIx_size]
                                     decide) (by rw [tradeIx_op]
                                                 rfl) (by decide) (fun h => by cases h) hDisp8)
    hNo7 (noSat_of_flat hFlat7) hU7 rfl
  have hDb8 : NonPayerBounded c8 := npb_step s7.db (ks := [wDex, wMkt, wPflW, wPflL])
    (fun k hk => hCl8 k (by simp_all) (by simp_all) (by simp_all) (by simp_all)) (fun k a hk _ ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · rw [hd8] at ha
        cases ha
        exact (hd8S.trans hd7S) ▸ (by decide)
      · rw [hm8] at ha
        cases ha
        exact (hm8S.trans hm7S) ▸ (by decide)
      · rw [hfW8] at ha
        cases ha
        exact (hfW8S.trans hfW7S) ▸ (by decide)
      · rw [hfL8] at ha
        cases ha
        exact (hfL8S.trans hfL7S) ▸ (by decide))
  have hFee0 : UInt64.ofNat (tradeFeeNat POS_SCALE (Market.readBytes m7.data).markPrice
      (Market.readBytes m7.data).tradeFeeBps) = 0 := by
    rw [hm7R]
    decide
  have hMm620 : UInt64.ofNat (balMarginNat POS_SCALE (Market.readBytes m7.data).markPrice
      (Market.readBytes m7.data).mmBps (Market.readBytes m7.data).minMm) = 620 := by
    rw [hm7R]
    decide
  have hIm720 : UInt64.ofNat (balMarginNat POS_SCALE (Market.readBytes m7.data).markPrice
      (Market.readBytes m7.data).imBps (Market.readBytes m7.data).minMm) = 720 := by
    rw [hm7R]
    decide
  have hd8M : (Dex.readBytes d8.data).magic = MAGIC_DEX := by
    rw [hd8R, openedDex]
    exact hd7M
  have hm8Eq : Market.readBytes m8.data = wMktAt 1000 1 := by
    rw [hm8R, hFee0, hm7R]
    rfl
  have hfW8Eq : PortfolioHeader.readBytes fW8.data = wHdrWOpen := by
    rw [hfW8H, hFee0, hMm620, hIm720, hfW7H]
    rfl
  have hfL8Eq : PortfolioHeader.readBytes fL8.data = wHdrLOpen := by
    rw [hfL8H, hFee0, hMm620, hIm720, hfL7H]
    rfl
  have hO8 : OpenAt 1000 1 c8 := ⟨s7.slot, hDb8,
    ⟨d8, hd8, hd8O, hd8S.trans hd7S, hd8M, hd8R ▸ hd7Dec, hd8R ▸ hd7QM, hd8R ▸ hd7VP, hd8R ▸ hd7VB,
      by rw [hd8R, hFee0, openedDex, hd7TC]
         rfl, hd8R ▸ hd7TI, hd8R ▸ hd7TR, by rw [hd8R, hFee0, openedDex, hd7TW]
                                             rfl, hd8R ▸ hd7TB⟩,
    ⟨m8, hm8, hm8O, hm8S.trans hm7S, hm8Eq⟩,
    ⟨fW8, hfW8, hfW8O, hfW8S.trans hfW7S, hfW8Eq, by rw [hfW80, hMm620, hIm720, hm7R, s7.slot]
                                                     rfl, hfW8R⟩,
    ⟨fL8, hfL8, hfL8O, hfL8S.trans hfL7S, hfL8Eq, by rw [hfL80, hMm620, hIm720, hm7R, s7.slot]
                                                     rfl, hfL8R⟩,
    by obtain ⟨v, hv, rest⟩ := s7.vlt
       exact ⟨v, (hCl8 wVlt (by decide) (by decide) (by decide) (by decide)).trans hv, rest⟩,
    fun pk pA ha hp => by
      by_cases hW : pk = wPflW
      · exact Or.inl hW
      · by_cases hL : pk = wPflL
        · exact Or.inr hL
        · by_cases hD : pk = wDex
          · subst hD
            rw [hd8] at ha
            cases ha
            exact absurd (hd8M.symm.trans hp.2.2) (by decide)
          · by_cases hM : pk = wMkt
            · subst hM
              rw [hm8] at ha
              cases ha
              exact absurd ((congrArg Market.magic hm8Eq).symm.trans hp.2.2) (by decide)
            · exact s7.onlyPfl pk pA ((hCl8 pk hD hM hW hL).symm.trans ha) hp,
    fun mk mA ha hm => by
      by_cases hM : mk = wMkt
      · exact hM
      · by_cases hD : mk = wDex
        · subst hD
          rw [hd8] at ha
          cases ha
          exact absurd (hd8M.symm.trans hm.2.2) (by decide)
        · by_cases hW : mk = wPflW
          · subst hW
            rw [hfW8] at ha
            cases ha
            exact absurd ((congrArg PortfolioHeader.magic hfW8Eq).symm.trans hm.2.2) (by decide)
          · by_cases hL : mk = wPflL
            · subst hL
              rw [hfL8] at ha
              cases ha
              exact absurd ((congrArg PortfolioHeader.magic hfL8Eq).symm.trans hm.2.2) (by decide)
            · exact s7.onlyMkt mk mA ((hCl8 mk hD hM hW hL).symm.trans ha) hm,
    fun k hD hV hP hM hW hL hI hTW hTL =>
      (hCl8 k hD hM hW hL).trans (s7.clean k hD hV hP hM hW hL hI hTW hTL)⟩
  obtain ⟨c9, l9, t9, n9, u9, o9⟩ :=
    oracleUpStep (px' := 1100) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hO8
  obtain ⟨c10, l10, t10, n10, u10, o10⟩ :=
    oracleUpStep (px' := 1210) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) o9
  obtain ⟨c11, l11, t11, n11, u11, o11⟩ :=
    oracleUpStep (px' := 1331) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) o10
  obtain ⟨c12, l12, t12, n12, u12, o12⟩ :=
    oracleUpStep (px' := 1464) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) o11
  obtain ⟨c13, l13, t13, n13, u13, o13⟩ :=
    oracleUpStep (px' := 1610) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) o12
  obtain ⟨c14, l14, t14, n14, u14, o14⟩ :=
    oracleUpStep (px' := 1771) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) o13
  let trAll :=
    trace_append (trace_append (trace_append (trace_append (trace_append
      (trace_append hT8.1 t9) t10) t11) t12) t13) t14
  refine ⟨c1, c14, _, hInit, trAll, ?_, ?_, o14⟩
  · intro r hr
    simp only [List.mem_append] at hr
    rcases hr with (((((h | h) | h) | h) | h) | h) | h
    · exact hT8.2.1 r (List.mem_append.mpr h)
    · exact n9 r h
    · exact n10 r h
    · exact n11 r h
    · exact n12 r h
    · exact n13 r h
    · exact n14 r h
  · simp only [traceUncoveredDebt_append, hT8.2.2, u9, u10, u11, u12, u13, u14]

#print axioms wGenesis_to_c14

end Percolator.Verify.TypedResolveDebtWitnessMid

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtWitnessMid."
