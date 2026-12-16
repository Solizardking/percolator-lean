import Percolator.Verify.AbstractResolvedExitFixture
import Percolator.Verify.AbstractResolvedExitGame

/-!
`GenesisBookInv` and `ResolvedInv` proofs on the concrete 5-account resolved two-claimant
fixture `rgChain` (Issue #193).
-/

namespace Percolator.Verify.AbstractResolvedExitFixtureInv

open LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums TypedGenesisNonFlatBacking AbstractPoolBucketBase
open AbstractWindDownComplete TypedOutageExit AbstractOiLeRawBase AbstractWindDownBookBase
open AbstractWindDownBookTrace AbstractResolvedExitStep AbstractResolvedExitGame
open AbstractResolvedExitFixture

private theorem rg_z0 {f : ChainAcct} (hE : ∀ j, j < 8 → j ≠ 0 → (legOf f j).active = 0) {j : Nat}
    (hj : j < 8) (ha : (legOf f j).active ≠ 0) : j = 0 := by
  by_cases h : j = 0
  · exact h
  · exact absurd (hE j hj h) ha

private theorem rg_sM {f : ChainAcct → Nat} {t : Nat} (h : f rgMktAcct = t) :
    sumListMap (accountCreditAt (fun a => IsMktAcct rgW.progId a ∧ (mktOf a).dex = rgW.dexKey) f rgChain)
      [rgMktKey] = t := by
  obtain ⟨hM, hMDex, _⟩ := rg_mkt_facts
  simp only [sumListMap, accountCreditAt, rg_lookup_mkt, ite_eq_left (And.intro hM hMDex), h, Nat.add_zero]

private theorem rg_sP {f : ChainAcct → Nat} {t : Nat} (h : f rgAliceAcct + f rgBobAcct = t) :
    sumListMap (accountCreditAt (fun a => IsPflAcct rgW.progId a ∧ (pflOf a).dex = rgW.dexKey) f rgChain)
      [rgAliceKey, rgBobKey] = t := by
  obtain ⟨hA, hADex, _⟩ := rg_alice_facts
  obtain ⟨hB, hBDex, _⟩ := rg_bob_facts
  simp only [sumListMap, accountCreditAt, rg_lookup_alice, rg_lookup_bob,
    ite_eq_left (And.intro hA hADex), ite_eq_left (And.intro hB hBDex), Nat.add_zero, h]

/-- Concrete `GenesisBookInv` on the resolved two-claimant fixture `rgChain`. -/
theorem rg_genesisBookInv : GenesisBookInv rgW rgChain := by
  have hD := AgaveAuto.acctOrEmpty_eq_of_lookup rg_lookup_dex
  have hPM : ∀ k a, PortfolioAt rgW.progId rgW.dexKey rgChain k a → k ∈ [rgAliceKey, rgBobKey] :=
    fun _ _ hp => (rg_only_pfl hp.1 hp.2.1).elim (fun h => by simp [h.1]) (fun h => by simp [h.1])
  have hMM : ∀ k a, MarketAt rgW.progId rgW.dexKey rgChain k a → k ∈ [rgMktKey] :=
    fun _ _ hm => (rg_only_mkt hm.1 hm.2.1).1 ▸ List.mem_singleton_self _
  obtain ⟨hDxIs, hDxVp, hDxCons, hDxMint, hDxBal, hDxCap, hDxRes, hDxIns, hDxBuf, hDxNext⟩ := rg_dex_facts
  obtain ⟨hVIs, hVMint, hVOwn, hVDel, hVAmt⟩ := rg_vault_facts
  obtain ⟨hMkIs, hMkDex, hMkGl, hMkOi, hMkSt, hMkId, hMkPool, hMkPnl, hMkIns, hMkBuf,
    hMkRbl, hMkRbs, hMkAct, hMkRes⟩ := rg_mkt_facts
  obtain ⟨hAIs, hADex, hAMm, hACr, hACap, hAAct, hAMid, hAMk, hASide, hARb, hALm, hAPnl,
    hAL, hAS, hAA, hAP⟩ := rg_alice_facts
  obtain ⟨hBIs, hBDex, hBMm, hBCr, hBCap, hBAct, hBMid, hBMk, hBSide, hBRb, hBLm, hBPnl,
    hBL, hBS, hBA, hBP⟩ := rg_bob_facts
  have hAPos : 0 < (legOf rgAliceAcct 0).posPnl.toNat := by
    rw [hAPnl]
    decide
  have hBPos : 0 < (legOf rgBobAcct 0).posPnl.toNat := by
    rw [hBPnl]
    decide
  have hBook : MarketLegBookInv rgW.progId rgW.dexKey rgChain := by
    refine ⟨[rgAliceKey, rgBobKey], by decide, hPM,
      fun _ _ _ _ h1 h2 _ => (rg_only_mkt h1.1 h1.2.1).1.trans (rg_only_mkt h2.1 h2.2.1).1.symm,
      fun _ _ hp => ?_, fun _ _ hm => ?_⟩
    · rcases rg_only_pfl hp.1 hp.2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨fun j hj ha => ?_, fun i j hi hj hai haj _ => ?_, fun j hj ha => ?_⟩
        · have h0 := rg_z0 rg_slots_empty.1 hj ha
          subst h0
          exact Or.inr ⟨hASide, hARb, hALm, hAPos⟩
        · exact (rg_z0 rg_slots_empty.1 hi hai).trans (rg_z0 rg_slots_empty.1 hj haj).symm
        · have h0 := rg_z0 rg_slots_empty.1 hj ha
          subst h0
          rw [hAMid, hAMk, hD, hDxNext]
          exact ⟨by decide, by decide, rgMktAcct, rg_lookup_mkt, hMkIs, hMkDex⟩
      · refine ⟨fun j hj ha => ?_, fun i j hi hj hai haj _ => ?_, fun j hj ha => ?_⟩
        · have h0 := rg_z0 rg_slots_empty.2 hj ha
          subst h0
          exact Or.inr ⟨hBSide, hBRb, hBLm, hBPos⟩
        · exact (rg_z0 rg_slots_empty.2 hi hai).trans (rg_z0 rg_slots_empty.2 hj haj).symm
        · have h0 := rg_z0 rg_slots_empty.2 hj ha
          subst h0
          rw [hBMid, hBMk, hD, hDxNext]
          exact ⟨by decide, by decide, rgMktAcct, rg_lookup_mkt, hMkIs, hMkDex⟩
    · obtain ⟨rfl, rfl⟩ := rg_only_mkt hm.1 hm.2.1
      refine ⟨by rw [hMkId]
                 decide,
          by rw [hMkId, hD, hDxNext]
             decide,
          fun _ _ hp j hj ha => by
            rcases rg_only_pfl hp.1 hp.2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have h0 := rg_z0 rg_slots_empty.1 hj ha
              subst h0
              simp [hAMid, hAMk, hMkId]
            · have h0 := rg_z0 rg_slots_empty.2 hj ha
              subst h0
              simp [hBMid, hBMk, hMkId],
          rg_sP (by rw [hAL, hBL, hMkRbl]
                    decide),
          rg_sP (by rw [hAS, hBS, hMkRbs]
                    decide),
          rg_sP (by rw [hAA, hBA, hMkAct]
                    decide),
          rg_sP (by rw [hAP, hBP, hMkPnl]
                    decide)⟩
  have hBalEq : (dexOf rgDexAcct).vaultBalance.toNat ≤ rgVaultAcct.splAmount.toNat := by
    rw [hDxBal, hVAmt]
    exact Nat.le_refl _
  have hCapSum : portfolioCredit rgAliceAcct + portfolioCredit rgBobAcct =
      (dexOf (rgChain.acctOrEmpty rgW.dexKey)).totalCapital.toNat := by
    rw [hACr, hBCr, hD, hDxCap]
    decide
  have hBufSum : poolCredit 1 rgMktAcct = dexPoolTotal 1 (dexOf (rgChain.acctOrEmpty rgW.dexKey)) := by
    simp only [poolCredit, dexPoolTotal, hD, hMkBuf, hDxBuf]
    decide
  have hInsSum : poolCredit 0 rgMktAcct = dexPoolTotal 0 (dexOf (rgChain.acctOrEmpty rgW.dexKey)) := by
    simp only [poolCredit, dexPoolTotal, hD, hMkIns, hDxIns]
    decide
  have hMktCr : marketCredit rgMktAcct = dexMarketCredit (dexOf (rgChain.acctOrEmpty rgW.dexKey)) := by
    simp only [marketCredit, dexMarketCredit, hD]
    decide +kernel
  have hNextGt : 0 < (dexOf (rgChain.acctOrEmpty rgW.dexKey)).nextMarketId.toNat := by
    rw [hD, hDxNext]
    decide
  exact ⟨⟨⟨rgDexAcct, rgVaultAcct, rg_lookup_dex, hDxIs, hDxVp, hDxCons, rg_lookup_vault, hVIs,
      hVMint.trans hDxMint.symm, hVOwn, hVDel, hBalEq,
      fun _ _ ha hm _ => (rg_only_mkt ha hm).2 ▸ hMkGl,
      fun _ _ ha hp _ => (rg_only_pfl ha hp).elim (fun h => h.2 ▸ hAMm) (fun h => h.2 ▸ hBMm)⟩,
    ⟨[rgAliceKey, rgBobKey], by decide, hPM, rg_sP hCapSum⟩,
    ⟨[rgMktKey], by decide, hMM, rg_sM hBufSum⟩, fun _ _ hm => (rg_only_mkt hm.1 hm.2.1).2 ▸ hMkOi⟩,
    ⟨[rgMktKey], by decide, hMM, rg_sM hInsSum⟩,
    ⟨[rgMktKey], by decide, hMM, rg_sM hMktCr⟩,
    fun _ _ hm => Or.inr (Or.inr ((rg_only_mkt hm.1 hm.2.1).2 ▸ hMkSt)),
    ⟨⟨[rgMktKey], by decide, hMM, rg_sM (by simp only [residualCredit, hD, hMkPool, hDxRes])⟩,
      fun _ _ hm => (rg_only_mkt hm.1 hm.2.1).2 ▸ hMkRes, hBook⟩,
    hNextGt⟩

abbrev rgM0 : Market := mktOf rgMktAcct

def rgInitState : ResolvedState rgW rgMktKey rgM0 rgAliceJ where
  c := rgChain
  d := rgDexAcct
  m := rgMktAcct
  unpaid := [rgAliceJ, rgBobJ]
  alicePaid := false

theorem rg_alice_ok : ClaimantOk rgW rgMktKey rgChain rgAliceJ :=
  ⟨⟨rg_lookup_alice, rg_alice_facts.1, rg_alice_facts.2.1⟩, by decide,
    rg_alice_facts.2.2.2.2.2.1, rg_alice_facts.2.2.2.2.2.2.2.1,
    by change 0 < (legOf rgAliceAcct 0).posPnl.toNat
       rw [rg_alice_facts.2.2.2.2.2.2.2.2.2.2.2.1]
       decide⟩

theorem rg_bob_ok : ClaimantOk rgW rgMktKey rgChain rgBobJ :=
  ⟨⟨rg_lookup_bob, rg_bob_facts.1, rg_bob_facts.2.1⟩, by decide,
    rg_bob_facts.2.2.2.2.2.1, rg_bob_facts.2.2.2.2.2.2.2.1,
    by change 0 < (legOf rgBobAcct 0).posPnl.toNat
       rw [rg_bob_facts.2.2.2.2.2.2.2.2.2.2.2.1]
       decide⟩

/-- Concrete `ResolvedInv` holds on the initial two-claimant `resolvedGame` state `rgInitState`. -/
theorem rg_resolvedInv : ResolvedInv rgW rgMktKey rgM0 rgAliceJ rgInitState where
  neDex := by decide
  neMkt := by decide
  gb := rg_genesisBookInv
  cdb := rg_cdb
  hd := rg_lookup_dex
  hm := ⟨rg_lookup_mkt, rg_mkt_facts.1, rg_mkt_facts.2.1⟩
  res := rg_mkt_facts.2.2.2.2.1
  nodup := by decide
  ok := fun j hj => by
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact rg_alice_ok
    · rcases List.mem_cons.mp hj' with rfl | hNil
      · exact rg_bob_ok
      · cases hNil
  sumPnl := by
    have hA : rgAliceJ.leg.posPnl.toNat = 3 := by
      change (legOf rgAliceAcct 0).posPnl.toNat = 3
      rw [rg_alice_facts.2.2.2.2.2.2.2.2.2.2.2.1]
      decide
    have hB : rgBobJ.leg.posPnl.toNat = 5 := by
      change (legOf rgBobAcct 0).posPnl.toNat = 5
      rw [rg_bob_facts.2.2.2.2.2.2.2.2.2.2.2.1]
      decide
    have hM : (mktOf rgMktAcct).totalPosPnl.toNat = 8 := by
      rw [rg_mkt_facts.2.2.2.2.2.2.2.1]
      decide
    simp [rgInitState, hA, hB, hM]
  payEq := fun _ _ => rfl
  unpaid := fun _ => List.mem_cons_self ..
  paid := fun h => by cases h

end Percolator.Verify.AbstractResolvedExitFixtureInv

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolvedExitFixtureInv."
