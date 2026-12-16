import Percolator.Verify.AbstractWindDownFlatFixture

/-!
# Concrete Non-Vacuity Witness: Open Leg + Flat `posPnl > 0` Claimant (Issue #146)

Proves `GenesisBookInv wfW wfChain` on the 5-account fixture containing both an open long leg
(`posPnl = 50`) and a flat winner (`posPnl = 100`, so `totalPosPnl = 150 ≠ 50`), and executes
wind-down `ClearDeadLeg` (Op 13) -> `ResolveMarket` (Op 16) -> `ClaimResolved` (Op 17), verifying
exact payout `+100` (`capital = 300`) and `GenesisBookInv` preservation.
-/

namespace Percolator.Verify.AbstractWindDownFlatWitness

open LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator Percolator.Core.Kernels.Specs
  Percolator.Verify.TypedChainComposition Percolator.Verify.TypedChainSums Percolator.Verify.TypedGenesisNonFlatBacking
  Percolator.Verify.AbstractPoolBucketBase Percolator.Verify.AbstractWindDownAndLiveness
  Percolator.Verify.AbstractWindDownTrace Percolator.Verify.TypedOutageExit Percolator.Verify.AbstractWindDownComplete
  Percolator.Verify.AbstractWindDownMulti Percolator.Verify.TypedGeneralLiveness
  Percolator.Verify.AbstractWindDownLosingLeg Percolator.Verify.AbstractWindDownLosingComplete
  Percolator.Verify.AbstractWindDownClearClaim Percolator.Verify.AbstractOiLeRawBase
  Percolator.Verify.AbstractWindDownPlan Percolator.Verify.AbstractWindDownReachableAux
  Percolator.Verify.AbstractWindDownOpenBookBase Percolator.Verify.AbstractWindDownOpenBookEntry
  Percolator.Verify.AbstractWindDownBookBase Percolator.Verify.AbstractWindDownBookTrace
  Percolator.Verify.AbstractWindDownGenesisBookAux Percolator.Verify.AbstractWindDownGenesisBook
  Percolator.Verify.AbstractWindDownFlatFixture

private theorem wf_z0 {f : ChainAcct} (hE : ∀ j, j < 8 → j ≠ 0 → (legOf f j).active = 0) {j : Nat}
    (hj : j < 8) (ha : (legOf f j).active ≠ 0) : j = 0 := by
  by_cases h : j = 0
  · exact h
  · exact absurd (hE j hj h) ha

private theorem wf_sM {f : ChainAcct → Nat} {t : Nat} (h : f wfMktAcct = t) :
    sumListMap (accountCreditAt (fun a => IsMktAcct wfW.progId a ∧ (mktOf a).dex = wfW.dexKey) f wfChain)
      [wfMktKey] = t := by
  simp only [sumListMap, accountCreditAt, wf_lookup_mkt, ite_eq_left (And.intro wf_mkt_facts.1 wf_mkt_facts.2.1),
    h, Nat.add_zero]

private theorem wf_sP {f : ChainAcct → Nat} {t : Nat} (h : f wfOpenPflAcct + f wfFlatPflAcct = t) :
    sumListMap (accountCreditAt (fun a => IsPflAcct wfW.progId a ∧ (pflOf a).dex = wfW.dexKey) f wfChain)
      [wfOpenPflKey, wfFlatPflKey] = t := by
  simp only [sumListMap, accountCreditAt, wf_lookup_open, wf_lookup_flat,
    ite_eq_left (And.intro wf_open_facts.1 wf_open_facts.2.1),
    ite_eq_left (And.intro wf_flat_facts.1 wf_flat_facts.2.1), Nat.add_zero, h]

/-- Concrete `GenesisBookInv` holds on `wfChain` with both an open leg and a flat `posPnl > 0` winner. -/
theorem wf_genesisBookInv : GenesisBookInv wfW wfChain := by
  have hD := AgaveAuto.acctOrEmpty_eq_of_lookup wf_lookup_dex
  have hPM : ∀ k a, PortfolioAt wfW.progId wfW.dexKey wfChain k a → k ∈ [wfOpenPflKey, wfFlatPflKey] :=
    fun _ _ hp => (wf_only_pfl hp.1 hp.2.1).elim (fun h => by simp [h.1]) (fun h => by simp [h.1])
  have hMM : ∀ k a, MarketAt wfW.progId wfW.dexKey wfChain k a → k ∈ [wfMktKey] :=
    fun _ _ hm => (wf_only_mkt hm.1 hm.2.1).1 ▸ List.mem_singleton_self _
  have hOp := wf_open_facts
  have hFl := wf_flat_facts
  have hMk := wf_mkt_facts
  have hDx := wf_dex_facts
  have hBook : MarketLegBookInv wfW.progId wfW.dexKey wfChain := by
    refine ⟨[wfOpenPflKey, wfFlatPflKey], by decide, hPM,
      fun _ _ _ _ h1 h2 _ => (wf_only_mkt h1.1 h1.2.1).1.trans (wf_only_mkt h2.1 h2.2.1).1.symm,
      fun _ _ hp => ?_, fun _ _ hm => ?_⟩
    · rcases wf_only_pfl hp.1 hp.2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨fun j hj ha => ?_, fun i j hi hj hai haj _ => ?_, fun j hj ha => ?_⟩
        · have h0 := wf_z0 wf_slots_empty.1 hj ha
          subst h0
          exact Or.inl ⟨Or.inl hOp.2.2.2.2.2.2.2.2.1, by rw [hOp.2.2.2.2.2.2.2.2.2.1]
                                                         decide⟩
        · exact (wf_z0 wf_slots_empty.1 hi hai).trans (wf_z0 wf_slots_empty.1 hj haj).symm
        · have h0 := wf_z0 wf_slots_empty.1 hj ha
          subst h0
          rw [hOp.2.2.2.2.2.2.1, hOp.2.2.2.2.2.2.2.1, hD, hDx.2.2.2.2.2.2.2.2.2]
          exact ⟨by decide, by decide, wfMktAcct, wf_lookup_mkt, hMk.1, hMk.2.1⟩
      · refine ⟨fun j hj ha => ?_, fun i j hi hj hai haj _ => ?_, fun j hj ha => ?_⟩
        · have h0 := wf_z0 wf_slots_empty.2 hj ha
          subst h0
          exact Or.inr ⟨hFl.2.2.2.2.2.2.2.2.1, hFl.2.2.2.2.2.2.2.2.2.1, hFl.2.2.2.2.2.2.2.2.2.2.1,
            by rw [hFl.2.2.2.2.2.2.2.2.2.2.2.1]
               decide⟩
        · exact (wf_z0 wf_slots_empty.2 hi hai).trans (wf_z0 wf_slots_empty.2 hj haj).symm
        · have h0 := wf_z0 wf_slots_empty.2 hj ha
          subst h0
          rw [hFl.2.2.2.2.2.2.1, hFl.2.2.2.2.2.2.2.1, hD, hDx.2.2.2.2.2.2.2.2.2]
          exact ⟨by decide, by decide, wfMktAcct, wf_lookup_mkt, hMk.1, hMk.2.1⟩
    · obtain ⟨rfl, rfl⟩ := wf_only_mkt hm.1 hm.2.1
      refine ⟨by
            rw [hMk.2.2.2.2.2.1]
            decide,
          by
            rw [hMk.2.2.2.2.2.1, hD, hDx.2.2.2.2.2.2.2.2.2]
            decide,
          fun _ _ hp j hj ha => by
            rcases wf_only_pfl hp.1 hp.2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have h0 := wf_z0 wf_slots_empty.1 hj ha
              subst h0
              simp [hOp.2.2.2.2.2.2.1, hOp.2.2.2.2.2.2.2.1, hMk.2.2.2.2.2.1]
            · have h0 := wf_z0 wf_slots_empty.2 hj ha
              subst h0
              simp [hFl.2.2.2.2.2.2.1, hFl.2.2.2.2.2.2.2.1, hMk.2.2.2.2.2.1],
          wf_sP (by rw [hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hFl.2.2.2.2.2.2.2.2.2.2.2.2.1, hMk.2.2.2.2.2.2.2.2.2.2.1]
                    omega),
          wf_sP (by rw [hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hFl.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMk.2.2.2.2.2.2.2.2.2.2.2.1]
                    decide),
          wf_sP (by rw [hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hFl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hMk.2.2.2.2.2.2.2.2.2.2.2.2.1]
                    decide),
          wf_sP (by rw [hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hFl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hMk.2.2.2.2.2.2.2.1]
                    decide)⟩
  exact ⟨⟨⟨wfDexAcct, wfVaultAcct, wf_lookup_dex, hDx.1, hDx.2.1, hDx.2.2.1, wf_lookup_vault, wf_vault_facts.1,
      wf_vault_facts.2.1.trans hDx.2.2.2.1.symm, wf_vault_facts.2.2.1, wf_vault_facts.2.2.2.1,
      by rw [hDx.2.2.2.2.1, wf_vault_facts.2.2.2.2]
         exact Nat.le_refl _,
      fun _ _ ha hm _ => (wf_only_mkt ha hm).2 ▸ hMk.2.2.1,
      fun _ _ ha hp _ => (wf_only_pfl ha hp).elim (fun h => h.2 ▸ hOp.2.2.1) (fun h => h.2 ▸ hFl.2.2.1)⟩,
    ⟨[wfOpenPflKey, wfFlatPflKey], by decide, hPM, wf_sP (by rw [hOp.2.2.2.1, hFl.2.2.2.1, hD, hDx.2.2.2.2.2.1]
                                                             decide)⟩,
    ⟨[wfMktKey], by decide, hMM, wf_sM (by simp only [poolCredit, dexPoolTotal, hD,
        hMk.2.2.2.2.2.2.2.2.2.1, hDx.2.2.2.2.2.2.2.2.1]
                                           decide)⟩, fun _ _ hm => (wf_only_mkt hm.1 hm.2.1).2 ▸ hMk.2.2.2.1⟩,
    ⟨[wfMktKey], by decide, hMM, wf_sM (by simp only [poolCredit, dexPoolTotal, hD,
        hMk.2.2.2.2.2.2.2.2.1, hDx.2.2.2.2.2.2.2.1]
                                           decide)⟩,
    ⟨[wfMktKey], by decide, hMM, wf_sM (by simp only [marketCredit, dexMarketCredit, hD]
                                           decide +kernel)⟩,
    fun _ _ hm => Or.inr (Or.inl ((wf_only_mkt hm.1 hm.2.1).2 ▸ hMk.2.2.2.2.1)),
    ⟨⟨[wfMktKey], by decide, hMM, wf_sM (by simp only [residualCredit, hD, hMk.2.2.2.2.2.2.1, hDx.2.2.2.2.2.2.1])⟩,
      fun _ _ hm hst => absurd (((wf_only_mkt hm.1 hm.2.1).2 ▸ hMk.2.2.2.2.1).symm.trans hst) (by decide), hBook⟩,
    by rw [hD, hDx.2.2.2.2.2.2.2.2.2]
       decide⟩

/-- Concrete closed non-vacuity witness for Issue #146: open leg + flat winner drains via Op 13 -> Op 16 -> Op 17. -/
theorem witness_flat_claimant_winddown_resolve_claim :
    wfFlatJ.leg.side = SIDE_FLAT ∧ wfFlatJ.leg.rawBasis = 0 ∧ wfFlatJ.leg.posPnl = 100 ∧
    (mktOf wfMktAcct).totalPosPnl.toNat ≠ sumPosPnl [.notLosing wfOpenJ] ∧
    ∃ (c₂ : AccountDb) (d₂ m₂ : ChainAcct) (c₃ : AccountDb) (unpaid : List Jb)
      (c₄ : AccountDb) (d₄ m₄ fFlat : ChainAcct),
      FullDrainTrace (worldPr wfW) wfW.dexKey wfMktKey [.notLosing wfOpenJ] wfChain wfDexAcct wfMktAcct c₂ d₂ m₂ ∧
      c₂.accts wfFlatPflKey = some wfFlatPflAcct ∧ StpOp (worldPr wfW) IxOp.resolveMarket c₂ c₃ ∧
      wfFlatJ ∈ unpaid ∧ wfFlatJ.pay (resolvedM (mktOf m₂)) = 100 ∧
      StepsNOp (worldPr wfW) IxOp.claimResolved unpaid.length c₃ c₄ ∧
      c₄.accts wfFlatPflKey = some fFlat ∧ (pflOf fFlat).capital = 300 ∧
      c₄.accts wfW.dexKey = some d₄ ∧ MarketAt wfW.progId wfW.dexKey c₄ wfMktKey m₄ ∧
      (mktOf m₄).totalPosPnl = 0 ∧ (mktOf m₄).realizedPool = 0 ∧ GenesisBookInv wfW c₄ := by
  have hEn : WdEnv wfW.progId wfW.dexKey wfMktKey wfChain wfDexAcct wfMktAcct :=
    ⟨wf_cdb, wf_lookup_dex, wf_lookup_mkt, wf_dex_facts.1.1, wf_mkt_facts.1.1, wf_dex_facts.1.2.1, wf_mkt_facts.1.2.1,
      wf_dex_facts.1.2.2, wf_mkt_facts.1.2.2, wf_mkt_facts.2.1, wf_mkt_facts.2.2.2.2.1⟩
  have hBook : GeneralizedWindDownBook wfW wfMktKey wfChain wfDexAcct wfMktAcct [.notLosing wfOpenJ] [wfFlatJ] :=
    ⟨by decide, List.pairwise_singleton _ _, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      fun _ he => List.mem_singleton.mp he ▸ ⟨⟨wf_lookup_open, wf_open_facts.1, wf_open_facts.2.1⟩, by decide,
        fun _ hi => absurd hi (Nat.not_lt_zero _),
        ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
        wf_open_facts.2.2.2.2.2.2.2.2.2.2.2.2.1, wf_open_facts.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      fun _ hj => List.mem_singleton.mp hj ▸ ⟨⟨wf_lookup_flat, wf_flat_facts.1, wf_flat_facts.2.1⟩, by decide,
        fun _ hi => absurd hi (Nat.not_lt_zero _), by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
  obtain ⟨c₂, d₂, m₂, c₃, unpaid, c₄, d₄, m₄, dtr, _, _, _, _, _, hFlat₂, res,
    _, _, _, hFlatIn, clms, hPaid, hd₄, hm₄, hTp0, hPool0, gb₄⟩ :=
    winddown_composed_exit_of_generalized_book [.notLosing wfOpenJ] [wfFlatJ] wf_genesisBookInv hEn hBook
  have hM₂ : mktOf m₂ = solventM (mktOf wfMktAcct) wfOpenJ.leg := by
    cases dtr with
    | cons stp rest =>
      cases rest with
      | nil =>
        cases stp with
        | notLosing _ _ _ _ _ np _ => exact np.2.2.1
  have hK : (mktOf wfMktAcct).kLong = K_SCALE ∧ (legOf wfOpenPflAcct 0).entryK = K_SCALE := by decide +kernel
  have hWG : winGain wfOpenJ.leg (mktOf wfMktAcct) = 0 := by
    unfold winGain TypedGeneralLiveness.kSideOf
    rw [show wfOpenJ.leg = legOf wfOpenPflAcct 0 from rfl, wf_open_facts.2.2.2.2.2.2.2.2.1, hK.1, hK.2]
    decide
  have hPay : wfFlatJ.pay (resolvedM (mktOf m₂)) = 100 := by
    have hRp : (mktOf m₂).realizedPool = 150 := by
      rw [hM₂]
      unfold solventM closeWdM solventPre
      rw [show wfOpenJ.leg = legOf wfOpenPflAcct 0 from rfl, wf_open_facts.2.2.2.2.2.2.2.2.1]
      simp only [↓reduceIte, wf_mkt_facts.2.2.2.2.2.2.1]
    have hTp : (mktOf m₂).totalPosPnl = 150 := by
      rw [hM₂]
      unfold solventM closeWdM solventPre
      rw [hWG, show wfOpenJ.leg = legOf wfOpenPflAcct 0 from rfl, wf_open_facts.2.2.2.2.2.2.2.2.1]
      simp only [↓reduceIte, wf_mkt_facts.2.2.2.2.2.2.2.1]
      decide
    unfold Jb.pay resolvedM
    dsimp only
    rw [show wfFlatJ.leg = legOf wfFlatPflAcct 0 from rfl, wf_flat_facts.2.2.2.2.2.2.2.2.2.2.2.1, hRp, hTp]
    decide
  obtain ⟨fFlat, hfFlat, hPflFlat⟩ := hPaid wfFlatJ (hFlatIn wfFlatJ (List.mem_singleton_self _))
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    c₂, d₂, m₂, c₃, unpaid, c₄, d₄, m₄, fFlat, dtr, hFlat₂ wfFlatJ (List.mem_singleton_self _), res,
    hFlatIn wfFlatJ (List.mem_singleton_self _), hPay, clms, hfFlat,
    by rw [hPflFlat, hPay]
       decide +kernel, hd₄, hm₄, hTp0, hPool0, gb₄⟩

end Percolator.Verify.AbstractWindDownFlatWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownFlatWitness."
