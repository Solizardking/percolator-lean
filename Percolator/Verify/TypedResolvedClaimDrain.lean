import Percolator.Verify.TypedResolvedClaimInv

/-!
# Sequential Full Drain of RESOLVED-Market Claims from Genesis (Issue #146 Item 3)

Inductively composes `op17_claimResolved_of_genesisBookInv` and
`op17_claimResolved_final_of_genesisBookInv` over the complete extracted claimant list `unpaid`
of any `STATUS_RESOLVED` market reachable from clean `InitDex` genesis, draining all unpaid
claimants via `StepsNOp ... IxOp.claimResolved` with exact payouts and zero assumed pool/residual
or headroom premises.
-/

namespace Percolator.Verify.TypedResolvedClaimDrain

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums TypedWindDownAndLiveness TypedWindDownTrace
open TypedOutageExit TypedWindDownComplete TypedWindDownMulti TypedGeneralLiveness
open TypedWindDownPlan TypedWindDownReachableAux TypedMarketBookBase TypedMarketBookTrace
open TypedMarketBookExtractAux TypedMarketBookExtract TypedResolvedClaimInv

private theorem claimResolved_nonOut :
    IxOp.claimResolved ≠ 7 ∧ IxOp.claimResolved ≠ 9 ∧ IxOp.claimResolved ≠ 12 ∧
    IxOp.claimResolved ≠ 21 ∧ IxOp.claimResolved ≠ 25 := by decide

/-- Sequentially drains a complete `Nodup` list `cs` of unpaid flat claimants on a `STATUS_RESOLVED`
    market using `op17_claimResolved_of_genesisBookInv` and `op17_claimResolved_final_of_genesisBookInv`. -/
theorem resolved_drain_list_of_genesisBookInv {w : TypedWorld} {mk : Pubkey} (cs : List Jb)
    {c : AccountDb} {d m : ChainAcct} (gb : GenesisBookInv w c) (hcdb : ChainDataBounded c)
    (hd : c.accts w.dexKey = some d) (hm : MarketAt w.progId w.dexKey c mk m)
    (hRes : (mktOf m).status = STATUS_RESOLVED)
    (hnd : (w.dexKey :: mk :: cs.map Jb.key).Nodup)
    (hcs : ∀ j ∈ cs, PortfolioAt w.progId w.dexKey c j.key j.acct ∧ j.idx.toNat < 8 ∧
      (legOf j.acct j.idx.toNat).active ≠ 0 ∧ (legOf j.acct j.idx.toNat).market = mk ∧
      0 < j.leg.posPnl.toNat)
    (hSum : (cs.map (·.leg.posPnl.toNat)).sum = (mktOf m).totalPosPnl.toNat)
    (hAuth : cs ≠ [] → (mktOf m).insuranceAuth ≠ Pubkey.zero ∧ (mktOf m).bufferAuth ≠ Pubkey.zero) :
    ∃ c' d' m',
      StepsNOp (worldPr w) IxOp.claimResolved cs.length c c' ∧
      GenesisBookInv w c' ∧ ChainDataBounded c' ∧
      c'.accts w.dexKey = some d' ∧ MarketAt w.progId w.dexKey c' mk m' ∧
      (mktOf m').totalPosPnl = 0 ∧ (cs ≠ [] → (mktOf m').realizedPool = 0) ∧
      (∀ j ∈ cs, ∃ f', c'.accts j.key = some f' ∧
        pflOf f' = { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay (mktOf m)) }) ∧
      ∀ k, k ≠ w.dexKey → k ≠ mk → k ∉ cs.map Jb.key → c'.accts k = c.accts k := by
  induction cs generalizing c d m with
  | nil =>
    have hTp0 : (mktOf m).totalPosPnl = 0 :=
      UInt64.toNat_inj.mp (hSum.symm.trans (by simp))
    exact ⟨c, d, m, rfl, gb, hcdb, hd, hm, hTp0, fun h => (h rfl).elim, (fun _ h => by cases h),
      fun _ _ _ _ => rfl⟩
  | cons j rest ih =>
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hnd3 := List.nodup_cons.mp hnd2.2
    have hjInfo := hcs j (List.mem_cons_self ..)
    have hbd : AgaveTxBounds c (op17Metas w.dexKey mk j.key) [] op17Ix :=
      bounds_of_cdb _ _ _ hcdb (by simp [op17Metas]) (by decide)
    cases rest with
    | nil =>
      have hFin : j.leg.posPnl = (mktOf m).totalPosPnl := by
        apply UInt64.toNat_inj.mp
        simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using hSum
      have ⟨hIA, hBA⟩ := hAuth (by simp)
      obtain ⟨t, _, hStp, gb', ⟨d', m', f', hd', hm', hf', _, om', _, sd', sm', sf', _, rm', rf', _, _⟩, fr⟩ :=
        op17_claimResolved_final_of_genesisBookInv gb hd hm hRes hjInfo.1 hjInfo.2.1 hjInfo.2.2.1
          hjInfo.2.2.2.1 hbd hFin hIA hBA
      have hcdb' : ChainDataBounded (commitTx c (op17Metas w.dexKey mk j.key) [] t) :=
        cdb_update3 hcdb hd hm.1 hjInfo.1.1 hd' hm' hf' sd' sm' sf' fr
      have hm'At : MarketAt w.progId w.dexKey (commitTx c (op17Metas w.dexKey mk j.key) [] t) mk m' :=
        ⟨hm', ⟨om', sm'.trans hm.2.1.2.1, (congrArg Market.magic rm').trans hm.2.1.2.2⟩,
          (congrArg Market.dex rm').trans hm.2.2⟩
      refine ⟨_, d', m', ⟨_, hStp, rfl⟩, gb', hcdb', hd', hm'At,
        congrArg Market.totalPosPnl rm', fun _ => congrArg Market.realizedPool rm', ?_, ?_⟩
      · intro j' hj'
        cases List.mem_singleton.mp hj'
        exact ⟨f', hf', rf'⟩
      · intro k hkD hkM hkNot
        exact fr k hkD hkM fun he => hkNot (he ▸ List.mem_cons_self ..)
    | cons j2 rest2 =>
      have hPos2 : 0 < j2.leg.posPnl.toNat := (hcs j2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2.2.2
      have hRem : j.leg.posPnl.toNat < (mktOf m).totalPosPnl.toNat := by
        simp only [List.map_cons, List.sum_cons] at hSum
        omega
      obtain ⟨t, _, hStp, gb1, ⟨d1, m1, f1, hd1, hm1, hf1, _, om1, _, sd1, sm1, sf1, _, rm1, rf1, _, _⟩, fr1⟩ :=
        op17_claimResolved_of_genesisBookInv gb hd hm hRes hjInfo.1 hjInfo.2.1 hjInfo.2.2.1
          hjInfo.2.2.2.1 hbd hRem
      let c1 := commitTx c (op17Metas w.dexKey mk j.key) [] t
      have hcdb1 : ChainDataBounded c1 := cdb_update3 hcdb hd hm.1 hjInfo.1.1 hd1 hm1 hf1 sd1 sm1 sf1 fr1
      have hm1At : MarketAt w.progId w.dexKey c1 mk m1 :=
        ⟨hm1, ⟨om1, sm1.trans hm.2.1.2.1, (congrArg Market.magic rm1).trans hm.2.1.2.2⟩,
          (congrArg Market.dex rm1).trans hm.2.2⟩
      have hRes1 : (mktOf m1).status = STATUS_RESOLVED := (congrArg Market.status rm1).trans hRes
      have hndRest : (w.dexKey :: mk :: (j2 :: rest2).map Jb.key).Nodup :=
        List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with rfl | h'
          · exact hnd1.1 (List.mem_cons_self ..)
          · exact hnd1.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')),
          List.nodup_cons.mpr ⟨fun h => hnd2.1 (List.mem_cons_of_mem _ h), hnd3.2⟩⟩
      have hcs1 : ∀ j' ∈ (j2 :: rest2), PortfolioAt w.progId w.dexKey c1 j'.key j'.acct ∧ j'.idx.toNat < 8 ∧
          (legOf j'.acct j'.idx.toNat).active ≠ 0 ∧ (legOf j'.acct j'.idx.toNat).market = mk ∧
          0 < j'.leg.posPnl.toNat := by
        intro j' hj'
        have hi' := hcs j' (List.mem_cons_of_mem _ hj')
        have hmem' : j'.key ∈ (j2 :: rest2).map Jb.key := List.mem_map_of_mem hj'
        have hneD : j'.key ≠ w.dexKey := fun he =>
          hnd1.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (he ▸ hmem')))
        have hneM : j'.key ≠ mk := fun he => hnd2.1 (List.mem_cons_of_mem _ (he ▸ hmem'))
        have hneJ : j'.key ≠ j.key := fun he => hnd3.1 (he ▸ hmem')
        exact ⟨⟨(fr1 j'.key hneD hneM hneJ).trans hi'.1.1, hi'.1.2⟩, hi'.2⟩
      have hSum1 : ((j2 :: rest2).map (·.leg.posPnl.toNat)).sum = (mktOf m1).totalPosPnl.toNat := by
        rw [congrArg Market.totalPosPnl rm1]
        dsimp only
        rw [UInt64.toNat_sub_of_le _ (legOf j.acct j.idx.toNat).posPnl
          (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hRem))]
        simp only [List.map_cons, List.sum_cons] at hSum ⊢
        change _ = (mktOf m).totalPosPnl.toNat - j.leg.posPnl.toNat
        omega
      have hAuth1 : j2 :: rest2 ≠ [] →
          (mktOf m1).insuranceAuth ≠ Pubkey.zero ∧ (mktOf m1).bufferAuth ≠ Pubkey.zero := fun _ => by
        have ⟨hIA, hBA⟩ := hAuth (by simp)
        exact ⟨(congrArg Market.insuranceAuth rm1).symm ▸ hIA, (congrArg Market.bufferAuth rm1).symm ▸ hBA⟩
      obtain ⟨c', d', m', hStps, gb', hcdb', hd', hm', hTp0, hPool0, hPaid, hFr'⟩ :=
        ih gb1 hcdb1 hd1 hm1At hRes1 hndRest hcs1 hSum1 hAuth1
      have hPayEq : ∀ j' : Jb, j'.pay (mktOf m1) = j'.pay (mktOf m) := fun j' => by
        unfold Jb.pay
        rw [congrArg Market.resolvedNum rm1, congrArg Market.resolvedDen rm1]
      refine ⟨c', d', m', ⟨c1, hStp, hStps⟩, gb', hcdb', hd', hm', hTp0, fun _ => hPool0 (by simp), ?_, ?_⟩
      · intro j' hj'
        rcases List.mem_cons.mp hj' with heq | hj''
        · subst heq
          have hneD : j'.key ≠ w.dexKey := fun he => hnd1.1 (List.mem_cons_of_mem _ (he ▸ List.mem_cons_self ..))
          have hneM : j'.key ≠ mk := fun he => hnd2.1 (he ▸ List.mem_cons_self ..)
          exact ⟨f1, (hFr' j'.key hneD hneM hnd3.1).trans hf1, rf1⟩
        · obtain ⟨f', hf', hrf'⟩ := hPaid j' hj''
          rw [hPayEq j'] at hrf'
          exact ⟨f', hf', hrf'⟩
      · intro k hkD hkM hkNot
        have hkJ : k ≠ j.key := fun he => hkNot (he ▸ List.mem_cons_self ..)
        have hkRest : k ∉ (j2 :: rest2).map Jb.key := fun h => hkNot (List.mem_cons_of_mem _ h)
        exact (hFr' k hkD hkM hkRest).trans (fr1 k hkD hkM hkJ)

/-- From `GenesisBookInv` on ANY `STATUS_RESOLVED` market, extracts ALL unpaid claimants and drains
    every single one sequentially via `StepsNOp ... IxOp.claimResolved`, preserving `GenesisBookInv`. -/
theorem resolved_drain_all_of_genesisBookInv {w : TypedWorld} {mk : Pubkey}
    {c : AccountDb} {d m : ChainAcct} (gb : GenesisBookInv w c) (hcdb : ChainDataBounded c)
    (hd : c.accts w.dexKey = some d) (hm : MarketAt w.progId w.dexKey c mk m)
    (hRes : (mktOf m).status = STATUS_RESOLVED)
    (hAuth : 0 < (mktOf m).totalPosPnl.toNat →
      (mktOf m).insuranceAuth ≠ Pubkey.zero ∧ (mktOf m).bufferAuth ≠ Pubkey.zero) :
    ∃ unpaid c' d' m',
      (w.dexKey :: mk :: unpaid.map Jb.key).Nodup ∧
      (∀ pk p, PortfolioAt w.progId w.dexKey c pk p → ∀ idx < 8,
        (legOf p idx).active ≠ 0 → (legOf p idx).market = mk →
        (⟨pk, p, UInt64.ofNat idx⟩ : Jb) ∈ unpaid) ∧
      (unpaid.map (·.leg.posPnl.toNat)).sum = (mktOf m).totalPosPnl.toNat ∧
      (unpaid.map (Jb.pay (mktOf m))).sum ≤ (mktOf m).realizedPool.toNat ∧
      (unpaid.map (Jb.pay (mktOf m))).sum ≤ (dexOf d).totalResidual.toNat ∧
      StepsNOp (worldPr w) IxOp.claimResolved unpaid.length c c' ∧
      GenesisBookInv w c' ∧ ChainDataBounded c' ∧
      c'.accts w.dexKey = some d' ∧ MarketAt w.progId w.dexKey c' mk m' ∧
      (mktOf m').totalPosPnl = 0 ∧ (unpaid ≠ [] → (mktOf m').realizedPool = 0) ∧
      (∀ j ∈ unpaid, ∃ f', c'.accts j.key = some f' ∧
        pflOf f' = { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay (mktOf m)) }) ∧
      ∀ k, k ≠ w.dexKey → k ≠ mk → k ∉ unpaid.map Jb.key → c'.accts k = c.accts k := by
  obtain ⟨unpaid, hnd, hcok, hcomp, hSum, hPayPool, hPayRes⟩ :=
    resolved_pool_ge_remaining_of_genesisBookInv gb hd hm hRes
  have hcs : ∀ j ∈ unpaid, PortfolioAt w.progId w.dexKey c j.key j.acct ∧ j.idx.toNat < 8 ∧
      (legOf j.acct j.idx.toNat).active ≠ 0 ∧ (legOf j.acct j.idx.toNat).market = mk ∧
      0 < j.leg.posPnl.toNat := by
    intro j hj
    obtain ⟨hf, hco, _⟩ := hcok j hj
    exact ⟨⟨hf, ⟨hco.own, hco.size, hco.magic⟩, hco.linked⟩, hco.idxLt,
      hco.target.1, hco.target.2.2.1, hco.target.2.2.2.2.2⟩
  have hAuth' : unpaid ≠ [] →
      (mktOf m).insuranceAuth ≠ Pubkey.zero ∧ (mktOf m).bufferAuth ≠ Pubkey.zero := fun hNe => by
    cases unpaid with
    | nil => exact (hNe rfl).elim
    | cons j rest =>
      have hPos := (hcs j (List.mem_cons_self ..)).2.2.2.2
      simp only [List.map_cons, List.sum_cons] at hSum
      exact hAuth (by omega)
  obtain ⟨c', d', m', hStps, gb', hcdb', hd', hm', hTp0, hPool0, hPaid, hFr⟩ :=
    resolved_drain_list_of_genesisBookInv unpaid gb hcdb hd hm hRes hnd hcs hSum hAuth'
  exact ⟨unpaid, c', d', m', hnd, hcomp, hSum, hPayPool, hPayRes, hStps, gb', hcdb', hd', hm',
    hTp0, hPool0, hPaid, hFr⟩

/-- End-to-end genesis theorem for `STATUS_RESOLVED` markets: derives `pool ≥ Σ remaining unpaid claims`
    and drains ALL unpaid claims via `Core.dispatch` Op 17, extending `VaultScopedTrace`. -/
theorem resolved_drain_all_from_genesis (w : TypedWorld) {c0 c1 cN : AccountDb}
    {signers : List Pubkey} {mintKey payer mk : Pubkey} {m : ChainAcct}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (initStep : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace)
    (hcdb : ChainDataBounded cN) (hm : MarketAt w.progId w.dexKey cN mk m)
    (hRes : (mktOf m).status = STATUS_RESOLVED)
    (hAuth : 0 < (mktOf m).totalPosPnl.toNat →
      (mktOf m).insuranceAuth ≠ Pubkey.zero ∧ (mktOf m).bufferAuth ≠ Pubkey.zero) :
    ∃ (d : ChainAcct) (unpaid : List Jb) (c' : AccountDb) (d' m' : ChainAcct),
      cN.accts w.dexKey = some d ∧
      (unpaid.map (·.leg.posPnl.toNat)).sum = (mktOf m).totalPosPnl.toNat ∧
      (unpaid.map (Jb.pay (mktOf m))).sum ≤ (mktOf m).realizedPool.toNat ∧
      (unpaid.map (Jb.pay (mktOf m))).sum ≤ (dexOf d).totalResidual.toNat ∧
      StepsNOp (worldPr w) IxOp.claimResolved unpaid.length cN c' ∧
      c'.accts w.dexKey = some d' ∧ MarketAt w.progId w.dexKey c' mk m' ∧
      (mktOf m').totalPosPnl = 0 ∧ (unpaid ≠ [] → (mktOf m').realizedPool = 0) ∧
      (∀ j ∈ unpaid, ∃ f', c'.accts j.key = some f' ∧
        pflOf f' = { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay (mktOf m)) }) ∧
      ∃ tr' : w.AgaveTrace c1 c', VaultScopedTrace w tr' := by
  have gb := genesisBookInv_from_genesis w genesis initStep scope
  obtain ⟨d, _, hd, _⟩ := gb.gi.inv
  obtain ⟨unpaid, c', d', m', _, _, hSum, hPP, hPR, hStps, _, _, hd', hm', hTp0, hPool0, hPaid, _⟩ :=
    resolved_drain_all_of_genesisBookInv gb hcdb hd hm hRes hAuth
  obtain ⟨tr', sc'⟩ := stepsNOp_extend_vaultScopedTrace w claimResolved_nonOut scope hStps
  exact ⟨d, unpaid, c', d', m', hd, hSum, hPP, hPR, hStps, hd', hm', hTp0, hPool0, hPaid, tr', sc'⟩

#print axioms resolved_drain_list_of_genesisBookInv
#print axioms resolved_drain_all_of_genesisBookInv
#print axioms resolved_drain_all_from_genesis

end Percolator.Verify.TypedResolvedClaimDrain

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolvedClaimDrain."
