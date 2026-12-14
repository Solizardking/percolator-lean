import Percolator.Verify.TypedWindDownMarginFits

/-!
# Dynamic 2-Phase Sibling Prep for Bankrupt `ClearDeadLeg` (Issue #146 P1 #1)

Dynamically prepares all active open sibling legs `i ≠ idx` using live `AccountDb` lookups:
Phase 1 refreshes all solvent open siblings and Phase 2 probes all remaining bankrupt siblings.
-/

namespace Percolator.Verify.TypedWindDownDynPrep

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedChainComposition TypedChainSums
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownPlan TypedWindDownReachableAux TypedMarketBookBase
open TypedMarketBookTrace TypedMarketBookExtractAux TypedMarketBookExtract TypedLiveRefresh
open TypedLiqMultiLegExists TypedLiqMultiLegCover TypedLiqMultiLegFinal TypedWindDownDynActive
open TypedWindDownDynMarked TypedWindDownDynRefresh TypedWindDownDynProbe TypedWindDownMarginFits

theorem trace_trans {w : TypedWorld} {c0 c1 c2 : AccountDb}
    {t1 : w.AgaveTrace c0 c1} {t2 : w.AgaveTrace c1 c2}
    (s1 : VaultScopedTrace w t1) (s2 : VaultScopedTrace w t2) :
    ∃ t3 : w.AgaveTrace c0 c2, VaultScopedTrace w t3 := by
  induction s2 with
  | refl => exact ⟨t1, s1⟩
  | step _ sStep ih =>
    obtain ⟨tm, sm⟩ := ih
    exact ⟨.step tm ‹_›, .step sm sStep⟩

theorem kSide_lt_of_shortfall_pos {H : PortfolioHeader} {L : Leg} {M : Market}
    (hPos : 0 < legShortfallNat H L M) : TypedGeneralLiveness.kSideOf L M < L.entryK :=
  Classical.byContradiction fun hGe => by
    unfold legShortfallNat legLossNat at hPos
    simp only [hGe, ↓reduceIte] at hPos
    omega
theorem legShortfallNat_stamp (H : PortfolioHeader) (L : Leg) (M : Market) (b : UInt8) (sl : UInt64) :
    legShortfallNat H { L with bankruptMark := b, lastRefreshSlot := sl } M = legShortfallNat H L M := rfl
theorem u64_ofNat_toNat_lt8 {i : Nat} (hi : i < 8) : (UInt64.ofNat i).toNat = i :=
  Nat.mod_eq_of_lt (by omega)

private theorem refresh_solvent_siblings_aux {w : TypedWorld} {mk pk : Pubkey} {m : ChainAcct}
    {idx : UInt64} (idxLt : idx.toNat < 8) :
    ∀ (fuel : Nat) (rem : List Nat) (c : AccountDb) (d f : ChainAcct),
      rem.length ≤ fuel → rem.Nodup →
      (∀ i ∈ rem, i < 8 ∧ i ≠ idx.toNat ∧ (legOf f i).active ≠ 0 ∧ (legOf f i).side ≠ SIDE_FLAT) →
      GenesisBookInv w c → ChainDataBounded c → c.accts w.dexKey = some d →
      MarketAt w.progId w.dexKey c mk m → PortfolioAt w.progId w.dexKey c pk f →
      (legOf f idx.toNat).active ≠ 0 → (legOf f idx.toNat).market = mk →
      (legOf f idx.toNat).side ≠ SIDE_FLAT →
      (∀ i < 8, i ≠ idx.toNat → (legOf f i).active ≠ 0 → (legOf f i).side ≠ SIDE_FLAT →
        i ∉ rem → ∃ m_i, MarketAt w.progId w.dexKey c (legOf f i).market m_i ∧
          FreshLegAt c.slot (mktOf m_i) (legOf f i)) →
      BookMarginFits w mk c →
      ∃ (c' : AccountDb) (d' f' : ChainAcct) (rem' : List Nat) (tr : w.AgaveTrace c c'),
        VaultScopedTrace w tr ∧ GenesisBookInv w c' ∧ ChainDataBounded c' ∧ BookMarginFits w mk c' ∧
        c'.slot = c.slot ∧ c'.accts w.dexKey = some d' ∧ MarketAt w.progId w.dexKey c' mk m ∧
        PortfolioAt w.progId w.dexKey c' pk f' ∧ legOf f' idx.toNat = legOf f idx.toNat ∧
        rem'.Nodup ∧
        (∀ i ∈ rem', i < 8 ∧ i ≠ idx.toNat ∧ (legOf f' i).active ≠ 0 ∧ (legOf f' i).side ≠ SIDE_FLAT ∧
          ∀ m_i, MarketAt w.progId w.dexKey c' (legOf f' i).market m_i →
            0 < legShortfallNat (pflOf f') (legOf f' i) (mktOf m_i)) ∧
        (∀ i < 8, i ≠ idx.toNat → (legOf f' i).active ≠ 0 → (legOf f' i).side ≠ SIDE_FLAT →
          i ∉ rem' → ∃ m_i, MarketAt w.progId w.dexKey c' (legOf f' i).market m_i ∧
            FreshLegAt c.slot (mktOf m_i) (legOf f' i)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem c d f hLen hNd _ gb hcdb hd hm hp _ _ _ hDone hMF
    have hNil : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hLen)
    subst hNil
    exact ⟨c, d, f, [], .refl c, .refl c, gb, hcdb, hMF, rfl, hd, hm, hp, rfl, hNd,
      (fun _ h => by cases h), hDone⟩
  | succ n ih =>
    intro rem c d f hLen hNd hRem gb hcdb hd hm hp hActT hMktT hSideT hDone hMF
    by_cases hEx : ∃ i ∈ rem, ∃ m_i, MarketAt w.progId w.dexKey c (legOf f i).market m_i ∧
        legShortfallNat (pflOf f) (legOf f i) (mktOf m_i) = 0
    · obtain ⟨i, hiMem, m_i, hm_i, hSol_i⟩ := hEx
      obtain ⟨hiLt, hiNe, hiAct, hiSide⟩ := hRem i hiMem
      obtain ⟨m_i', hm_i', hSt_i⟩ := sibling_market_live_of_gb gb hp hiLt hiAct hiSide
      cases Option.some.inj (hm_i.1.symm.trans hm_i'.1)
      have hMFi : MarginFits (legOf f i) (mktOf m_i) (pflOf f) :=
        BookMarginFits.marginFits hMF gb hp ⟨idx.toNat, idxLt, hActT, hSideT, hMktT⟩ hiLt hiAct hiSide hm_i
      have hiU := u64_ofNat_toNat_lt8 hiLt
      obtain ⟨c1, d1, m1_i, f1, hStp, gb1, hcdb1, hSl1, hd1, hm1_i, hp1, _, _, hFrsh1,
          hA1, hS1, hM1, _, hDelta1, hSib1, hFr1⟩ :=
        op10_refreshLeg_dyn_of_gb gb hcdb hd hm_i hSt_i hp (hiU.symm ▸ hiLt)
          (hiU.symm ▸ hiAct) (hiU.symm ▸ rfl) (hiU.symm ▸ hiSide) (hiU.symm ▸ hSol_i) (hiU.symm ▸ hMFi)
      rw [hiU] at hFrsh1 hA1 hS1 hM1 hDelta1 hSib1
      obtain ⟨tr1, sc1⟩ := stpOp_extend_vaultScopedTrace w refreshLeg_nonOut' (VaultScopedTrace.refl c) hStp
      have hMkNe : mk ≠ (legOf f i).market := by
        rw [← hMktT]
        exact distinct_slot_markets_of_gb gb hp idxLt hiLt hActT hiAct hiNe.symm
      have ⟨hDxNe, hPkNe⟩ := mkt_ne_dex_and_pfl gb hd hm hp
      have hm1 : MarketAt w.progId w.dexKey c1 mk m := ⟨(hFr1 mk hDxNe hMkNe hPkNe).trans hm.1, hm.2⟩
      have hLegT1 : legOf f1 idx.toNat = legOf f idx.toNat := hSib1 idx.toNat idxLt hiNe.symm
      have hLen' : (rem.erase i).length ≤ n := by
        rw [List.length_erase_of_mem hiMem]
        omega
      have hRem' : ∀ k ∈ rem.erase i, k < 8 ∧ k ≠ idx.toNat ∧
          (legOf f1 k).active ≠ 0 ∧ (legOf f1 k).side ≠ SIDE_FLAT := fun k hk => by
        have hkne : k ≠ i := fun h => (List.Nodup.not_mem_erase hNd) (h ▸ hk)
        obtain ⟨hkLt, hkNe, hkAct, hkSide⟩ := hRem k (List.mem_of_mem_erase hk)
        rw [hSib1 k hkLt hkne]
        exact ⟨hkLt, hkNe, hkAct, hkSide⟩
      have hDone' : ∀ k < 8, k ≠ idx.toNat → (legOf f1 k).active ≠ 0 → (legOf f1 k).side ≠ SIDE_FLAT →
          k ∉ rem.erase i → ∃ m_k, MarketAt w.progId w.dexKey c1 (legOf f1 k).market m_k ∧
            FreshLegAt c1.slot (mktOf m_k) (legOf f1 k) := fun k hkLt hkNe hkAct1 hkSide1 hkNot => by
        by_cases hki : k = i
        · subst hki
          exact ⟨m1_i, hM1.symm ▸ hm1_i, hSl1.symm ▸ hFrsh1⟩
        · have hkNot0 : k ∉ rem := fun hMem => hkNot ((List.mem_erase_of_ne hki).mpr hMem)
          have hEqK : legOf f1 k = legOf f k := hSib1 k hkLt hki
          rw [hEqK] at hkAct1 hkSide1 ⊢
          obtain ⟨m_k, hm_k, hFrshK⟩ := hDone k hkLt hkNe hkAct1 hkSide1 hkNot0
          have hMkKNe : (legOf f k).market ≠ (legOf f i).market :=
            distinct_slot_markets_of_gb gb hp hkLt hiLt hkAct1 hiAct hki
          have ⟨hDxK, hPkK⟩ := mkt_ne_dex_and_pfl gb hd hm_k hp
          exact ⟨m_k, ⟨(hFr1 _ hDxK hMkKNe hPkK).trans hm_k.1, hm_k.2⟩, hSl1.symm ▸ hFrshK⟩
      have hMF1 : BookMarginFits w mk c1 :=
        BookMarginFits.of_refresh hMF gb gb1 hd hd1 hm_i hm1_i hp hp1 (hiU.symm ▸ hiLt) (hiU.symm ▸ hiAct)
          (hiU.symm ▸ hiSide) (hiU.symm ▸ rfl) (hiU.symm ▸ hA1) (hiU.symm ▸ hS1) (hiU.symm ▸ hM1)
          (hiU.symm ▸ hDelta1) (fun j hj hne => hSib1 j hj (hiU ▸ hne)) hFr1
      obtain ⟨c2, d2, f2, rem2, tr2, sc2, gb2, hcdb2, hMF2, hSl2, hd2, hm2, hp2, hLegT2, hNd2, hRem2, hDone2⟩ :=
        ih (rem.erase i) c1 d1 f1 hLen' (hNd.erase i) hRem' gb1 hcdb1 hd1 hm1 hp1
          (hLegT1.symm ▸ hActT) (hLegT1.symm ▸ hMktT) (hLegT1.symm ▸ hSideT) hDone' hMF1
      obtain ⟨trAll, scAll⟩ := trace_trans sc1 sc2
      exact ⟨c2, d2, f2, rem2, trAll, scAll, gb2, hcdb2, hMF2, hSl2.trans hSl1, hd2, hm2, hp2,
        hLegT2.trans hLegT1, hNd2, hRem2, fun k hkLt hkNe hkA hkS hkN => by
          obtain ⟨m_k, hm_k, hFr⟩ := hDone2 k hkLt hkNe hkA hkS hkN
          exact ⟨m_k, hm_k, hSl1 ▸ hFr⟩⟩
    · refine ⟨c, d, f, rem, .refl c, .refl c, gb, hcdb, hMF, rfl, hd, hm, hp, rfl, hNd, ?_, hDone⟩
      intro i hiMem
      obtain ⟨hiLt, hiNe, hiAct, hiSide⟩ := hRem i hiMem
      refine ⟨hiLt, hiNe, hiAct, hiSide, fun m_i hm_i =>
        Classical.byContradiction fun h0 => hEx ⟨i, hiMem, m_i, hm_i, Nat.eq_zero_of_not_pos h0⟩⟩

private theorem probe_bankrupt_siblings_aux {w : TypedWorld} {mk pk : Pubkey} {m : ChainAcct}
    {idx : UInt64} (idxLt : idx.toNat < 8) :
    ∀ (rem : List Nat) (c : AccountDb) (d f : ChainAcct),
      rem.Nodup →
      (∀ i ∈ rem, i < 8 ∧ i ≠ idx.toNat ∧ (legOf f i).active ≠ 0 ∧ (legOf f i).side ≠ SIDE_FLAT ∧
        ∀ m_i, MarketAt w.progId w.dexKey c (legOf f i).market m_i →
          0 < legShortfallNat (pflOf f) (legOf f i) (mktOf m_i)) →
      GenesisBookInv w c → ChainDataBounded c → c.accts w.dexKey = some d →
      MarketAt w.progId w.dexKey c mk m → PortfolioAt w.progId w.dexKey c pk f →
      (legOf f idx.toNat).active ≠ 0 → (legOf f idx.toNat).market = mk →
      (∀ i < 8, i ≠ idx.toNat → (legOf f i).active ≠ 0 → (legOf f i).side ≠ SIDE_FLAT →
        i ∉ rem → ∃ m_i, MarketAt w.progId w.dexKey c (legOf f i).market m_i ∧
          (FreshLegAt c.slot (mktOf m_i) (legOf f i) ∨
            ((legOf f i).bankruptMark ≠ 0 ∧ (legOf f i).lastRefreshSlot = c.slot ∧
              0 < legShortfallNat (pflOf f) (legOf f i) (mktOf m_i)))) →
      BookMarginFits w mk c →
      ∃ (c' : AccountDb) (d' f' : ChainAcct) (tr : w.AgaveTrace c c'),
        VaultScopedTrace w tr ∧ GenesisBookInv w c' ∧ ChainDataBounded c' ∧ BookMarginFits w mk c' ∧
        c'.slot = c.slot ∧ c'.accts w.dexKey = some d' ∧ MarketAt w.progId w.dexKey c' mk m ∧
        PortfolioAt w.progId w.dexKey c' pk f' ∧ pflOf f' = pflOf f ∧
        legOf f' idx.toNat = legOf f idx.toNat ∧
        ∀ i < 8, i ≠ idx.toNat → (legOf f' i).active ≠ 0 → (legOf f' i).side ≠ SIDE_FLAT →
          ∃ m_i, MarketAt w.progId w.dexKey c' (legOf f' i).market m_i ∧
            (FreshLegAt c.slot (mktOf m_i) (legOf f' i) ∨
              ((legOf f' i).bankruptMark ≠ 0 ∧ (legOf f' i).lastRefreshSlot = c.slot ∧
                0 < legShortfallNat (pflOf f') (legOf f' i) (mktOf m_i))) := by
  intro rem
  induction rem with
  | nil =>
    intro c d f _ _ gb hcdb hd hm hp _ _ hDone hMF
    exact ⟨c, d, f, .refl c, .refl c, gb, hcdb, hMF, rfl, hd, hm, hp, rfl, rfl,
      fun i hiLt hiNe hiA hiS => hDone i hiLt hiNe hiA hiS (by simp)⟩
  | cons i rest ih =>
    intro c d f hNd hRem gb hcdb hd hm hp hActT hMktT hDone hMF
    obtain ⟨hiNot, hNdR⟩ := List.nodup_cons.mp hNd
    obtain ⟨hiLt, hiNe, hiAct, hiSide, hiBk⟩ := hRem i (List.mem_cons_self ..)
    obtain ⟨m_i, hm_i, hSt_i⟩ := sibling_market_live_of_gb gb hp hiLt hiAct hiSide
    have hSfPos := hiBk m_i hm_i
    have hiU := u64_ofNat_toNat_lt8 hiLt
    have hBkU : TypedGeneralLiveness.kSideOf (legOf f (UInt64.ofNat i).toNat) (mktOf m_i) <
        (legOf f (UInt64.ofNat i).toNat).entryK ∧
        0 < legShortfallNat (pflOf f) (legOf f (UInt64.ofNat i).toNat) (mktOf m_i) := by
      rw [hiU]
      exact ⟨kSide_lt_of_shortfall_pos hSfPos, hSfPos⟩
    obtain ⟨c1, d1, m1_i, f1, hStp, gb1, hcdb1, hSl1, hd1, hm1_i, hp1, hRm1, hRh1, hRl1, hSib1, hFr1⟩ :=
      op10_probeBankrupt_dyn_of_gb gb hcdb hd hm_i hSt_i hp (hiU.symm ▸ hiLt)
        (hiU.symm ▸ hiAct) (hiU.symm ▸ rfl) (hiU.symm ▸ hiSide) hBkU
    rw [hiU] at hRl1 hSib1
    obtain ⟨tr1, sc1⟩ := stpOp_extend_vaultScopedTrace w refreshLeg_nonOut' (VaultScopedTrace.refl c) hStp
    have hMkNe : mk ≠ (legOf f i).market := by
      rw [← hMktT]
      exact distinct_slot_markets_of_gb gb hp idxLt hiLt hActT hiAct hiNe.symm
    have ⟨hDxNe, hPkNe⟩ := mkt_ne_dex_and_pfl gb hd hm hp
    have hm1 : MarketAt w.progId w.dexKey c1 mk m :=
      ⟨(hFr1 mk hDxNe hMkNe hPkNe).trans hm.1, hm.2⟩
    have hLegT1 : legOf f1 idx.toNat = legOf f idx.toNat := hSib1 idx.toNat idxLt hiNe.symm
    have hRemR : ∀ k ∈ rest, k < 8 ∧ k ≠ idx.toNat ∧ (legOf f1 k).active ≠ 0 ∧
        (legOf f1 k).side ≠ SIDE_FLAT ∧ ∀ m_k, MarketAt w.progId w.dexKey c1 (legOf f1 k).market m_k →
          0 < legShortfallNat (pflOf f1) (legOf f1 k) (mktOf m_k) := by
      intro k hk
      have hkne : k ≠ i := fun h => hiNot (h ▸ hk)
      obtain ⟨hkLt, hkNe, hkAct, hkSide, hkBk⟩ := hRem k (List.mem_cons_of_mem _ hk)
      rw [hSib1 k hkLt hkne, hRh1]
      refine ⟨hkLt, hkNe, hkAct, hkSide, fun m_k hm_k1 => ?_⟩
      obtain ⟨m_k0, hm_k0, _⟩ := sibling_market_live_of_gb gb hp hkLt hkAct hkSide
      have hMkKNe : (legOf f k).market ≠ (legOf f i).market :=
        distinct_slot_markets_of_gb gb hp hkLt hiLt hkAct hiAct hkne
      have ⟨hDxK, hPkK⟩ := mkt_ne_dex_and_pfl gb hd hm_k0 hp
      have hEqMk : c1.accts (legOf f k).market = some m_k0 :=
        (hFr1 _ hDxK hMkKNe hPkK).trans hm_k0.1
      have hMeq : m_k = m_k0 := Option.some.inj (hm_k1.1.symm.trans hEqMk)
      subst hMeq
      exact hkBk m_k hm_k0
    have hDone1 : ∀ k < 8, k ≠ idx.toNat → (legOf f1 k).active ≠ 0 → (legOf f1 k).side ≠ SIDE_FLAT →
        k ∉ rest → ∃ m_k, MarketAt w.progId w.dexKey c1 (legOf f1 k).market m_k ∧
          (FreshLegAt c1.slot (mktOf m_k) (legOf f1 k) ∨
            ((legOf f1 k).bankruptMark ≠ 0 ∧ (legOf f1 k).lastRefreshSlot = c1.slot ∧
              0 < legShortfallNat (pflOf f1) (legOf f1 k) (mktOf m_k))) := by
      intro k hkLt hkNe hkAct1 hkSide1 hkNot
      by_cases hki : k = i
      · subst hki
        refine ⟨m1_i, hRl1.symm ▸ hm1_i, Or.inr ⟨hRl1.symm ▸ (by decide : (1 : UInt8) ≠ 0),
          by rw [hRl1, hSl1], ?_⟩⟩
        rw [hRh1, hRm1, hRl1, legShortfallNat_stamp]
        exact hSfPos
      · have hEqK : legOf f1 k = legOf f k := hSib1 k hkLt hki
        rw [hEqK] at hkAct1 hkSide1 ⊢
        rw [hRh1]
        obtain ⟨m_k, hm_k, hOk⟩ := hDone k hkLt hkNe hkAct1 hkSide1 (fun h => by
          rcases List.mem_cons.mp h with rfl | h'
          · exact hki rfl
          · exact hkNot h')
        have hMkKNe : (legOf f k).market ≠ (legOf f i).market :=
          distinct_slot_markets_of_gb gb hp hkLt hiLt hkAct1 hiAct hki
        have ⟨hDxK, hPkK⟩ := mkt_ne_dex_and_pfl gb hd hm_k hp
        exact ⟨m_k, ⟨(hFr1 _ hDxK hMkKNe hPkK).trans hm_k.1, hm_k.2⟩, hSl1.symm ▸ hOk⟩
    have hMF1 : BookMarginFits w mk c1 :=
      BookMarginFits.of_probe hMF gb gb1 hd hd1 hm_i hm1_i hp hp1 hRm1 hRh1 (hiU.symm ▸ hRl1)
        (fun j hj hne => hSib1 j hj (hiU ▸ hne)) hFr1
    obtain ⟨c2, d2, f2, tr2, sc2, gb2, hcdb2, hMF2, hSl2, hd2, hm2, hp2, hRh2, hLegT2, hAll2⟩ :=
      ih c1 d1 f1 hNdR hRemR gb1 hcdb1 hd1 hm1 hp1 (hLegT1.symm ▸ hActT) (hLegT1.symm ▸ hMktT) hDone1 hMF1
    obtain ⟨trAll, scAll⟩ := trace_trans sc1 sc2
    exact ⟨c2, d2, f2, trAll, scAll, gb2, hcdb2, hMF2, hSl2.trans hSl1, hd2, hm2, hp2,
      hRh2.trans hRh1, hLegT2.trans hLegT1, fun k hkLt hkNe hkA hkS => by
        obtain ⟨m_k, hm_k, hOk⟩ := hAll2 k hkLt hkNe hkA hkS
        exact ⟨m_k, hm_k, hSl1 ▸ hOk⟩⟩

/-- Dynamic 2-phase sibling prep: refreshes all solvent open siblings (Phase 1), then either
    observes the target leg became solvent OR probes all remaining bankrupt siblings (Phase 2). -/
theorem prep_siblings_for_bankrupt_clear {w : TypedWorld} {c : AccountDb} {d m f : ChainAcct}
    {mk pk : Pubkey} {idx : UInt64} (gb : GenesisBookInv w c) (hcdb : ChainDataBounded c)
    (hd : c.accts w.dexKey = some d) (hm : MarketAt w.progId w.dexKey c mk m)
    (hp : PortfolioAt w.progId w.dexKey c pk f) (idxLt : idx.toNat < 8)
    (hAct : (legOf f idx.toNat).active ≠ 0) (hMkt : (legOf f idx.toNat).market = mk)
    (hSide : (legOf f idx.toNat).side ≠ SIDE_FLAT) (hMF : BookMarginFits w mk c) :
    ∃ (c' : AccountDb) (d' f' : ChainAcct) (tr : w.AgaveTrace c c'),
      VaultScopedTrace w tr ∧ GenesisBookInv w c' ∧ ChainDataBounded c' ∧ BookMarginFits w mk c' ∧
      c'.slot = c.slot ∧ c'.accts w.dexKey = some d' ∧ MarketAt w.progId w.dexKey c' mk m ∧
      PortfolioAt w.progId w.dexKey c' pk f' ∧ legOf f' idx.toNat = legOf f idx.toNat ∧
      (legShortfallNat (pflOf f') (legOf f' idx.toNat) (mktOf m) = 0 ∨
        (0 < legShortfallNat (pflOf f') (legOf f' idx.toNat) (mktOf m) ∧
          ∀ i < 8, i ≠ idx.toNat → (legOf f' i).active ≠ 0 → (legOf f' i).side ≠ SIDE_FLAT →
            ∃ m_i, MarketAt w.progId w.dexKey c' (legOf f' i).market m_i ∧
              (FreshLegAt c.slot (mktOf m_i) (legOf f' i) ∨
                ((legOf f' i).bankruptMark ≠ 0 ∧ (legOf f' i).lastRefreshSlot = c.slot ∧
                  0 < legShortfallNat (pflOf f') (legOf f' i) (mktOf m_i))))) := by
  let initRem : List Nat := (List.range 8).filter fun i =>
    decide (i ≠ idx.toNat ∧ (legOf f i).active ≠ 0 ∧ (legOf f i).side ≠ SIDE_FLAT)
  have hLen : initRem.length ≤ 8 := Nat.le_trans (List.length_filter_le ..) (by decide)
  have hNd : initRem.Nodup := (List.nodup_range).filter _
  have hRem : ∀ i ∈ initRem, i < 8 ∧ i ≠ idx.toNat ∧ (legOf f i).active ≠ 0 ∧
      (legOf f i).side ≠ SIDE_FLAT := fun i hi => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hi
    obtain ⟨hne, ha, hs⟩ := of_decide_eq_true h2
    exact ⟨List.mem_range.mp h1, hne, ha, hs⟩
  have hDone0 : ∀ i < 8, i ≠ idx.toNat → (legOf f i).active ≠ 0 → (legOf f i).side ≠ SIDE_FLAT →
      i ∉ initRem → ∃ m_i, MarketAt w.progId w.dexKey c (legOf f i).market m_i ∧
        FreshLegAt c.slot (mktOf m_i) (legOf f i) := fun i hi hne ha hs hnot =>
    absurd (List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true ⟨hne, ha, hs⟩⟩) hnot
  obtain ⟨c1, d1, f1, rem1, tr1, sc1, gb1, hcdb1, hMF1, hSl1, hd1, hm1, hp1, hLegT1, hNd1, hRem1, hDone1⟩ :=
    refresh_solvent_siblings_aux idxLt 8 initRem c d f hLen hNd hRem gb hcdb hd hm hp hAct hMkt hSide hDone0 hMF
  by_cases hSol : legShortfallNat (pflOf f1) (legOf f1 idx.toNat) (mktOf m) = 0
  · exact ⟨c1, d1, f1, tr1, sc1, gb1, hcdb1, hMF1, hSl1, hd1, hm1, hp1, hLegT1, Or.inl hSol⟩
  · obtain ⟨c2, d2, f2, tr2, sc2, gb2, hcdb2, hMF2, hSl2, hd2, hm2, hp2, hRh2, hLegT2, hAll2⟩ :=
      probe_bankrupt_siblings_aux idxLt rem1 c1 d1 f1 hNd1 hRem1 gb1 hcdb1 hd1 hm1 hp1
        (hLegT1.symm ▸ hAct) (hLegT1.symm ▸ hMkt) (fun i hi hne ha hs hnot => by
          obtain ⟨m_i, hm_i, hFr⟩ := hDone1 i hi hne ha hs hnot
          exact ⟨m_i, hm_i, Or.inl (hSl1.symm ▸ hFr)⟩) hMF1
    obtain ⟨trAll, scAll⟩ := trace_trans sc1 sc2
    exact ⟨c2, d2, f2, trAll, scAll, gb2, hcdb2, hMF2, hSl2.trans hSl1, hd2, hm2, hp2,
      hLegT2.trans hLegT1, Or.inr ⟨hRh2.symm ▸ hLegT2.symm ▸ Nat.pos_of_ne_zero hSol,
        fun i hi hne ha hs => by
          obtain ⟨m_i, hm_i, hOk⟩ := hAll2 i hi hne ha hs
          exact ⟨m_i, hm_i, hSl1 ▸ hOk⟩⟩⟩

#print axioms prep_siblings_for_bankrupt_clear
end Percolator.Verify.TypedWindDownDynPrep
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownDynPrep."
