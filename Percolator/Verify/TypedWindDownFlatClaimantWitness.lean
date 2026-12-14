import Percolator.Verify.TypedWindDownFlatWitnessFixture

/-!
# Concrete Non-Vacuity Witness: Open Leg + Flat `posPnl > 0` Claimant (Issue #146 Item 4)

Proves `GenesisBookInv concreteTypedWorld wfChain` on the 5-account fixture containing BOTH:
- an open long leg (`wfOpenPflKey`: `side = SIDE_LONG`, `rawBasis = POS_SCALE`, `posPnl = 50`,
  `capital = 100`), AND
- a flat winner (`wfFlatPflKey`: `side = SIDE_FLAT`, `rawBasis = 0`, `posPnl = 100`,
  `capital = 200`),
with `totalPosPnl = 150 = 50 + 100` (so the legacy open-only `totalPosPnl = sumPosPnl es` premise
is FALSE: `150 ≠ 50`), executes wind-down `ClearDeadLeg` (Op 13) -> `ResolveMarket` (Op 16) ->
`ClaimResolved` (`Core.dispatch` Op 17), and verifies that the flat claimant receives exact
positive payout `+100` (`capital = 300`), leaving `totalPosPnl = 0`, `realizedPool = 0`, and
`GenesisBookInv` intact.
-/

namespace Percolator.Verify.TypedWindDownFlatClaimantWitness

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums TypedGenesisNonFlatBacking TypedPoolBucketBase
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownPlan
open TypedWindDownReachableAux TypedWindDownBookBase TypedWindDownBookEntry
open TypedMarketBookBase TypedMarketBookTrace TypedWindDownGenesisBookAux TypedWindDownGenesisBook
open TypedWindDownFlatWitnessFixture

/-- Concrete `GenesisBookInv` holds on `wfChain` with both an open leg and a flat `posPnl > 0` winner. -/
theorem wf_genesisBookInv : GenesisBookInv wfW wfChain := by
  have hDx := wf_dex_facts
  have hVt := wf_vault_facts
  have hMk := wf_mkt_facts
  have hOp := wf_open_facts
  have hFl := wf_flat_facts
  have hInv : wfW.Inv wfChain := by
    refine ⟨wfDexAcct, wfVaultAcct, wf_lookup_dex, hDx.1, hDx.2.1, hDx.2.2.1, wf_lookup_vault,
      hVt.1, by rw [hVt.2.1, hDx.2.2.2.1], hVt.2.2.1, hVt.2.2.2.1,
      by rw [hDx.2.2.2.2.1, hVt.2.2.2.2]
         exact Nat.le_refl _, ?_, ?_⟩
    · intro k a ha hm _
      exact (wf_only_mkt ha hm).2 ▸ hMk.2.2.1
    · intro k a ha hp _
      rcases wf_only_pfl ha hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hOp.2.2.1
      · exact hFl.2.2.1
  have hPsums : PortfolioSums wfW.progId wfChain wfW.dexKey :=
    ⟨[wfOpenPflKey, wfFlatPflKey], by decide, fun k a hp => by
      rcases wf_only_pfl hp.1 hp.2.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      all_goals simp, by
      simp only [sumListMap, portfolioCreditAt, accountCreditAt, wf_lookup_open, wf_lookup_flat,
        ite_eq_left (And.intro hOp.1 hOp.2.1), ite_eq_left (And.intro hFl.1 hFl.2.1),
        hOp.2.2.2.1, hFl.2.2.2.1, AgaveAuto.acctOrEmpty_eq_of_lookup wf_lookup_dex, hDx.2.2.2.2.2.1]
      decide⟩
  have hPB0 : PoolBucketSum 0 wfW.progId wfChain wfW.dexKey :=
    ⟨[wfMktKey], by decide, fun k a hm => (wf_only_mkt hm.1 hm.2.1).1 ▸ List.mem_singleton_self _, by
      simp only [sumListMap, poolCreditAt, accountCreditAt, wf_lookup_mkt,
        ite_eq_left (And.intro hMk.1 hMk.2.1), poolCredit, dexPoolTotal,
        AgaveAuto.acctOrEmpty_eq_of_lookup wf_lookup_dex, hMk.2.2.2.2.2.2.2.2.1,
        hDx.2.2.2.2.2.2.2.1]
      decide⟩
  have hPB1 : PoolBucketSum 1 wfW.progId wfChain wfW.dexKey :=
    ⟨[wfMktKey], by decide, fun k a hm => (wf_only_mkt hm.1 hm.2.1).1 ▸ List.mem_singleton_self _, by
      simp only [sumListMap, poolCreditAt, accountCreditAt, wf_lookup_mkt,
        ite_eq_left (And.intro hMk.1 hMk.2.1), poolCredit, dexPoolTotal,
        AgaveAuto.acctOrEmpty_eq_of_lookup wf_lookup_dex, hMk.2.2.2.2.2.2.2.2.2.1,
        hDx.2.2.2.2.2.2.2.2.1]
      decide⟩
  have hRes : ResidualSum wfW.progId wfChain wfW.dexKey :=
    ⟨[wfMktKey], by decide, fun k a hm => (wf_only_mkt hm.1 hm.2.1).1 ▸ List.mem_singleton_self _, by
      simp only [sumListMap, residualCreditAt, accountCreditAt, wf_lookup_mkt,
        ite_eq_left (And.intro hMk.1 hMk.2.1), residualCredit, hMk.2.2.2.2.2.2.1,
        AgaveAuto.acctOrEmpty_eq_of_lookup wf_lookup_dex, hDx.2.2.2.2.2.2.1]
      decide⟩
  have hBook : MarketLegBookInv wfW.progId wfW.dexKey wfChain := by
    refine ⟨[wfOpenPflKey, wfFlatPflKey], by decide, fun k a hp => by
        rcases wf_only_pfl hp.1 hp.2.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        all_goals simp,
      fun mk1 mk2 m1 m2 h1 h2 _ => by
        rw [(wf_only_mkt h1.1 h1.2.1).1, (wf_only_mkt h2.1 h2.2.1).1],
      fun pk p hp => ?_, fun mk m hm => ?_⟩
    · rcases wf_only_pfl hp.1 hp.2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨fun j hj ha => ?_, fun i j hi hj hai haj _ => ?_, fun j hj ha => ?_⟩
        · by_cases h0 : j = 0
          · subst h0
            exact Or.inl ⟨Or.inl hOp.2.2.2.2.2.2.2.2.1, by
              rw [hOp.2.2.2.2.2.2.2.2.2.1]
              decide⟩
          · exact absurd (wf_slots_empty.1 j hj h0) ha
        · by_cases hi0 : i = 0
          · by_cases hj0 : j = 0
            · exact hi0.trans hj0.symm
            · exact absurd (wf_slots_empty.1 j hj hj0) haj
          · exact absurd (wf_slots_empty.1 i hi hi0) hai
        · by_cases h0 : j = 0
          · subst h0
            rw [hOp.2.2.2.2.2.2.1, hOp.2.2.2.2.2.2.2.1,
              AgaveAuto.acctOrEmpty_eq_of_lookup wf_lookup_dex, hDx.2.2.2.2.2.2.2.2.2]
            exact ⟨by decide, by decide, wfMktAcct, wf_lookup_mkt, hMk.1, hMk.2.1⟩
          · exact absurd (wf_slots_empty.1 j hj h0) ha
      · refine ⟨fun j hj ha => ?_, fun i j hi hj hai haj _ => ?_, fun j hj ha => ?_⟩
        · by_cases h0 : j = 0
          · subst h0
            exact Or.inr ⟨hFl.2.2.2.2.2.2.2.2.1, hFl.2.2.2.2.2.2.2.2.2.1,
              hFl.2.2.2.2.2.2.2.2.2.2.1, by
                rw [hFl.2.2.2.2.2.2.2.2.2.2.2.1]
                decide⟩
          · exact absurd (wf_slots_empty.2 j hj h0) ha
        · by_cases hi0 : i = 0
          · by_cases hj0 : j = 0
            · exact hi0.trans hj0.symm
            · exact absurd (wf_slots_empty.2 j hj hj0) haj
          · exact absurd (wf_slots_empty.2 i hi hi0) hai
        · by_cases h0 : j = 0
          · subst h0
            rw [hFl.2.2.2.2.2.2.1, hFl.2.2.2.2.2.2.2.1,
              AgaveAuto.acctOrEmpty_eq_of_lookup wf_lookup_dex, hDx.2.2.2.2.2.2.2.2.2]
            exact ⟨by decide, by decide, wfMktAcct, wf_lookup_mkt, hMk.1, hMk.2.1⟩
          · exact absurd (wf_slots_empty.2 j hj h0) ha
    · obtain ⟨rfl, rfl⟩ := wf_only_mkt hm.1 hm.2.1
      refine ⟨by
          rw [hMk.2.2.2.2.2.1]
          decide,
        by
          rw [hMk.2.2.2.2.2.1, AgaveAuto.acctOrEmpty_eq_of_lookup wf_lookup_dex, hDx.2.2.2.2.2.2.2.2.2]
          decide,
        fun pk p hp j hj ha => ?_, ?_, ?_, ?_, ?_⟩
      · rcases wf_only_pfl hp.1 hp.2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases h0 : j = 0
          · subst h0
            simp [hOp.2.2.2.2.2.2.1, hOp.2.2.2.2.2.2.2.1, hMk.2.2.2.2.2.1]
          · exact absurd (wf_slots_empty.1 j hj h0) ha
        · by_cases h0 : j = 0
          · subst h0
            simp [hFl.2.2.2.2.2.2.1, hFl.2.2.2.2.2.2.2.1, hMk.2.2.2.2.2.1]
          · exact absurd (wf_slots_empty.2 j hj h0) ha
      · simp only [sumListMap, pflMktLongAt, accountCreditAt, wf_lookup_open, wf_lookup_flat,
          ite_eq_left (And.intro hOp.1 hOp.2.1), ite_eq_left (And.intro hFl.1 hFl.2.1),
          hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hFl.2.2.2.2.2.2.2.2.2.2.2.2.1, hMk.2.2.2.2.2.2.2.2.2.2.1]
        omega
      · simp only [sumListMap, pflMktShortAt, accountCreditAt, wf_lookup_open, wf_lookup_flat,
          ite_eq_left (And.intro hOp.1 hOp.2.1), ite_eq_left (And.intro hFl.1 hFl.2.1),
          hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hFl.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMk.2.2.2.2.2.2.2.2.2.2.2.1]
        decide
      · simp only [sumListMap, pflMktActiveAt, accountCreditAt, wf_lookup_open, wf_lookup_flat,
          ite_eq_left (And.intro hOp.1 hOp.2.1), ite_eq_left (And.intro hFl.1 hFl.2.1),
          hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hFl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMk.2.2.2.2.2.2.2.2.2.2.2.2.1]
        decide
      · simp only [sumListMap, pflMktPosPnlAt, accountCreditAt, wf_lookup_open, wf_lookup_flat,
          ite_eq_left (And.intro hOp.1 hOp.2.1), ite_eq_left (And.intro hFl.1 hFl.2.1),
          hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hFl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hMk.2.2.2.2.2.2.2.1]
        decide
  have hOiAll : AllMarketsOiLeRaw wfW.progId wfW.dexKey wfChain := fun k a hm =>
    (wf_only_mkt hm.1 hm.2.1).2 ▸ hMk.2.2.2.1
  have hResAll : AllMarketsResolvedInv wfW.progId wfW.dexKey wfChain := fun k a hm hst => by
    obtain ⟨_, rfl⟩ := wf_only_mkt hm.1 hm.2.1
    rw [hMk.2.2.2.2.1] at hst
    exact absurd hst (by decide)
  have hMsums : MarketSums wfW.progId wfChain wfW.dexKey :=
    ⟨[wfMktKey], by decide, fun k a hm => (wf_only_mkt hm.1 hm.2.1).1 ▸ List.mem_singleton_self _, by
      simp only [sumListMap, marketCreditAt, accountCreditAt, wf_lookup_mkt,
        ite_eq_left (And.intro hMk.1 hMk.2.1), marketCredit, dexMarketCredit,
        AgaveAuto.acctOrEmpty_eq_of_lookup wf_lookup_dex]
      decide +kernel⟩
  exact ⟨⟨hInv, hPsums, hPB1, hOiAll⟩, hPB0, hMsums,
    (fun k a hm => by
      obtain ⟨_, rfl⟩ := wf_only_mkt hm.1 hm.2.1
      exact Or.inr (Or.inl hMk.2.2.2.2.1)),
    ⟨hRes, hResAll, hBook⟩,
    by
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup wf_lookup_dex, hDx.2.2.2.2.2.2.2.2.2]
      decide⟩

/-- Concrete closed non-vacuity witness for Issue #146: a wind-down market holding BOTH an open leg
    (`posPnl = 50`) and a flat winner (`side = SIDE_FLAT, rawBasis = 0, posPnl = 100`) — where the
    legacy open-only `totalPosPnl = sumPosPnl es` premise is FALSE (`150 ≠ 50`) — drains via Op 13,
    resolves via Op 16, and pays the flat claimant exact positive payout `+100` (`capital = 300`)
    via `Core.dispatch` Op 17, leaving `totalPosPnl = 0`, `realizedPool = 0`, and `GenesisBookInv`. -/
theorem witness_flat_claimant_winddown_resolve_claim :
    wfFlatJ.leg.side = SIDE_FLAT ∧ wfFlatJ.leg.rawBasis = 0 ∧ wfFlatJ.leg.posPnl = 100 ∧
    (mktOf wfMktAcct).totalPosPnl.toNat ≠ sumPosPnl [.notLosing wfOpenJ] ∧
    ∃ (c₂ : AccountDb) (d₂ m₂ : ChainAcct) (c₃ : AccountDb) (unpaid : List Jb)
      (c₄ : AccountDb) (d₄ m₄ fFlat : ChainAcct),
      FullDrainTrace (worldPr wfW) wfW.dexKey wfMktKey [.notLosing wfOpenJ]
        wfChain wfDexAcct wfMktAcct c₂ d₂ m₂ ∧
      c₂.accts wfFlatPflKey = some wfFlatPflAcct ∧
      StpOp (worldPr wfW) IxOp.resolveMarket c₂ c₃ ∧
      wfFlatJ ∈ unpaid ∧
      wfFlatJ.pay (resolvedM (mktOf m₂)) = 100 ∧
      StepsNOp (worldPr wfW) IxOp.claimResolved unpaid.length c₃ c₄ ∧
      c₄.accts wfFlatPflKey = some fFlat ∧
      (pflOf fFlat).capital = 300 ∧
      c₄.accts wfW.dexKey = some d₄ ∧ MarketAt wfW.progId wfW.dexKey c₄ wfMktKey m₄ ∧
      (mktOf m₄).totalPosPnl = 0 ∧ (mktOf m₄).realizedPool = 0 ∧
      GenesisBookInv wfW c₄ := by
  have hDx := wf_dex_facts
  have hMk := wf_mkt_facts
  have hOp := wf_open_facts
  have hFl := wf_flat_facts
  have hOpenLeg : wfOpenJ.leg = legOf wfOpenPflAcct 0 := rfl
  have hFlatLeg : wfFlatJ.leg = legOf wfFlatPflAcct 0 := rfl
  have hEn : WdEnv wfW.progId wfW.dexKey wfMktKey wfChain wfDexAcct wfMktAcct :=
    ⟨wf_cdb, wf_lookup_dex, wf_lookup_mkt, hDx.1.1, hMk.1.1, hDx.1.2.1, hMk.1.2.1,
      hDx.1.2.2, hMk.1.2.2, hMk.2.1, hMk.2.2.2.2.1⟩
  have hBook : GeneralizedWindDownBook wfW wfMktKey wfChain wfDexAcct wfMktAcct
      [.notLosing wfOpenJ] [wfFlatJ] := by
    refine ⟨by decide, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [sumLong, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        OpenEntry.j, hOpenLeg, hOp.2.2.2.2.2.2.2.2.1, ↓reduceIte,
        hOp.2.2.2.2.2.2.2.2.2.1, hMk.2.2.2.2.2.2.2.2.2.2.1, Nat.add_zero]
    · simp only [sumShort, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        OpenEntry.j, hOpenLeg, hOp.2.2.2.2.2.2.2.2.1, hMk.2.2.2.2.2.2.2.2.2.2.2.1]
      decide
    · simp [hMk.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · simp only [sumPosPnl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        OpenEntry.j, hOpenLeg, hOp.2.2.2.2.2.2.2.2.2.2.1, hMk.2.2.2.2.2.2.2.1]
      decide
    · intro e he
      rcases List.mem_singleton.mp he with rfl
      refine ⟨⟨wf_lookup_open, hOp.1, hOp.2.1⟩, by decide, fun i hi => absurd hi (Nat.not_lt_zero i),
        ⟨hOpenLeg.symm ▸ hOp.2.2.2.2.2.1,
          (by dsimp only [OpenEntry.j]
              rw [hOpenLeg, hOp.2.2.2.2.2.2.1, hMk.2.2.2.2.2.1]),
          hOpenLeg.symm ▸ hOp.2.2.2.2.2.2.2.1,
          (by dsimp only [OpenEntry.j]
              rw [hOpenLeg, hOp.2.2.2.2.2.2.2.2.1]
              decide),
          (by dsimp only [OpenEntry.j]
              rw [hOpenLeg, hOp.2.2.2.2.2.2.2.2.2.1]
              decide)⟩,
        hOpenLeg.symm ▸ hOp.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (by dsimp only
            exact hOpenLeg.symm ▸ hOp.2.2.2.2.2.2.2.2.2.2.2.1)⟩
    · intro j hj
      rcases List.mem_singleton.mp hj with rfl
      exact ⟨⟨wf_lookup_flat, hFl.1, hFl.2.1⟩, by decide, fun i hi => absurd hi (Nat.not_lt_zero i),
        hFlatLeg.symm ▸ hFl.2.2.2.2.2.1, by rw [hFlatLeg, hFl.2.2.2.2.2.2.1, hMk.2.2.2.2.2.1],
        hFlatLeg.symm ▸ hFl.2.2.2.2.2.2.2.1, hFlatLeg.symm ▸ hFl.2.2.2.2.2.2.2.2.1,
        hFlatLeg.symm ▸ hFl.2.2.2.2.2.2.2.2.2.1, hFlatLeg.symm ▸ hFl.2.2.2.2.2.2.2.2.2.2.1,
        by
          rw [hFlatLeg, hFl.2.2.2.2.2.2.2.2.2.2.2.1]
          decide⟩
  obtain ⟨c₂, d₂, m₂, c₃, unpaid, c₄, d₄, m₄, dtr, _, _, _, _, _, hFlat₂, res,
    _, _, _, hFlatIn, clms, hPaid, hd₄, hm₄, hTp0, hPool0, gb₄⟩ :=
    winddown_composed_exit_of_generalized_book [.notLosing wfOpenJ] [wfFlatJ]
      wf_genesisBookInv hEn hBook
  have hM₂ : mktOf m₂ = solventM (mktOf wfMktAcct) wfOpenJ.leg := by
    cases dtr with
    | cons stp rest =>
      cases rest with
      | nil =>
        cases stp with
        | notLosing _ _ _ _ _ npost _ => exact npost.2.2.1
  have hK : (mktOf wfMktAcct).kLong = K_SCALE ∧ (legOf wfOpenPflAcct 0).entryK = K_SCALE := by
    decide +kernel
  have hWG : winGain wfOpenJ.leg (mktOf wfMktAcct) = 0 := by
    unfold winGain TypedGeneralLiveness.kSideOf
    rw [hOpenLeg, hOp.2.2.2.2.2.2.2.2.1, hK.1, hK.2]
    decide
  have hRp₂ : (mktOf m₂).realizedPool = 150 := by
    rw [hM₂]
    unfold solventM closeWdM solventPre
    rw [hOpenLeg, hOp.2.2.2.2.2.2.2.2.1]
    simp only [↓reduceIte, hMk.2.2.2.2.2.2.1]
  have hTp₂ : (mktOf m₂).totalPosPnl = 150 := by
    rw [hM₂]
    unfold solventM closeWdM solventPre
    rw [hWG, hOpenLeg, hOp.2.2.2.2.2.2.2.2.1]
    simp only [↓reduceIte, hMk.2.2.2.2.2.2.2.1]
    decide
  have hPay : wfFlatJ.pay (resolvedM (mktOf m₂)) = 100 := by
    unfold Jb.pay resolvedM
    dsimp only
    rw [hFlatLeg, hFl.2.2.2.2.2.2.2.2.2.2.2.1, hRp₂, hTp₂]
    decide
  have hIn : wfFlatJ ∈ unpaid := hFlatIn wfFlatJ (List.mem_singleton_self _)
  obtain ⟨fFlat, hfFlat, hPflFlat⟩ := hPaid wfFlatJ hIn
  have hCapFlat : (pflOf fFlat).capital = 300 := by
    rw [hPflFlat, hPay]
    change (pflOf wfFlatPflAcct).capital + UInt64.ofNat 100 = 300
    rw [hFl.2.2.2.2.1]
    decide
  exact ⟨hFlatLeg.symm ▸ hFl.2.2.2.2.2.2.2.2.1, hFlatLeg.symm ▸ hFl.2.2.2.2.2.2.2.2.2.1,
    hFlatLeg.symm ▸ hFl.2.2.2.2.2.2.2.2.2.2.2.1,
    by
      simp only [sumPosPnl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        OpenEntry.j, hOpenLeg, hOp.2.2.2.2.2.2.2.2.2.2.1, hMk.2.2.2.2.2.2.2.1]
      decide,
    c₂, d₂, m₂, c₃, unpaid, c₄, d₄, m₄, fFlat, dtr, hFlat₂ wfFlatJ (List.mem_singleton_self _),
    res, hIn, hPay, clms, hfFlat, hCapFlat, hd₄, hm₄, hTp0, hPool0, gb₄⟩

end Percolator.Verify.TypedWindDownFlatClaimantWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownFlatClaimantWitness."
