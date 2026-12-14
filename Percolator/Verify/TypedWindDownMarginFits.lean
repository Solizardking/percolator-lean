import Percolator.Verify.TypedWindDownDynProbe

/-!
# Single-State Margin-Budget Preservation Across Wind-Down Drain (Issue #146 P1)

Replaces future-state universal quantification (`∀ c', ... → DynMarginFits w c'`) with a pure
single-state predicate `BookMarginFits w mk c` on portfolios holding an open leg on market `mk`,
and proves it implies `MarginFits` on every open slot and is preserved across `RefreshLeg` and
`probeBankrupt` steps (with `ClearDeadLeg` preservation in `TypedWindDownDynDrain`).
-/

namespace Percolator.Verify.TypedWindDownMarginFits

open LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums TypedWindDownAndLiveness TypedWindDownTrace
open TypedWindDownComplete TypedWindDownMulti TypedGeneralLiveness TypedOiLeRawBase
open TypedWindDownZeroOiMath TypedWindDownReachableAux
open TypedMarketBookBase TypedMarketBookTrace TypedMarketBookExtract
open TypedWindDownDynActive TypedWindDownDynRefresh TypedWindDownDynProbe

private theorem sum_range_congr {f g : Nat → Nat} (h : ∀ i < 8, f i = g i) :
    ((List.range 8).map f).sum = ((List.range 8).map g).sum :=
  congrArg List.sum (List.map_congr_left fun i hi => h i (List.mem_range.mp hi))
private theorem sum_split {l : List Nat} {i : Nat} (hi : i ∈ l) (hnd : l.Nodup) (f : Nat → Nat) :
    (l.map f).sum = f i + ((l.erase i).map f).sum := by
  induction l with
  | nil => cases hi
  | cons a t ih =>
    obtain ⟨_, ht⟩ := List.nodup_cons.mp hnd
    by_cases hia : a = i
    · subst hia
      simp [List.erase_cons_head]
    · have hEr : (a :: t).erase i = a :: t.erase i := by simp [hia]
      rw [hEr, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        ih ((List.mem_cons.mp hi).resolve_left (Ne.symm hia)) ht]
      omega
private theorem sum_le_of_le {l : List Nat} {f g : Nat → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
private theorem budget_lt {i : Nat} (hi : i < 8) (r c : Nat → Nat) (H ci : UInt64)
    (hEq : c i = ci.toNat) (hA : H.toNat + ((List.range 8).map fun j => r j - c j).sum < 2 ^ 64)
    (hB : ((List.range 8).map r).sum < 2 ^ 64) :
    (if H ≥ ci then H - ci else 0).toNat + r i < 2 ^ 64 := by
  have hS1 := sum_split (List.mem_range.mpr hi) List.nodup_range (fun j => r j - c j)
  have hS2 := sum_split (List.mem_range.mpr hi) List.nodup_range r
  split
  · rw [UInt64.toNat_sub_of_le _ _ ‹_›]
    omega
  · have h0 : (0 : UInt64).toNat = 0 := rfl
    omega
private theorem budget_step {i : Nat} (hi : i < 8) (r c c' : Nat → Nat) (H H' : Nat)
    (hH' : H' = (H - c i) + c' i) (hle : c' i ≤ r i) (hEq : ∀ j < 8, j ≠ i → c' j = c j)
    (hA : H + ((List.range 8).map fun j => r j - c j).sum < 2 ^ 64)
    (hB : ((List.range 8).map r).sum < 2 ^ 64) :
    H' + ((List.range 8).map fun j => r j - c' j).sum < 2 ^ 64 := by
  have hM := List.mem_range.mpr hi
  have hS1 := sum_split hM List.nodup_range (fun j => r j - c j)
  have hS2 := sum_split hM List.nodup_range (fun j => r j - c' j)
  have hS3 := sum_split hM List.nodup_range r
  have hCong : ((List.range 8).erase i).map (fun j => r j - c' j) =
      ((List.range 8).erase i).map (fun j => r j - c j) :=
    List.map_congr_left fun j hj => by
      have hne : j ≠ i := fun h => (List.Nodup.not_mem_erase List.nodup_range) (h ▸ hj)
      rw [hEq j (List.mem_range.mp (List.mem_of_mem_erase hj)) hne]
  have hLe : (((List.range 8).erase i).map fun j => r j - c j).sum ≤
      (((List.range 8).erase i).map r).sum := sum_le_of_le fun _ _ => Nat.sub_le ..
  rw [hS2, hCong]
  omega
private theorem pfl_ne_dex_and_mkt {w : TypedWorld} {c : AccountDb} {d m f : ChainAcct}
    {mk pk : Pubkey} (gb : GenesisBookInv w c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) (hp : PortfolioAt w.progId w.dexKey c pk f) :
    pk ≠ w.dexKey ∧ pk ≠ mk := by
  refine ⟨fun h => ?_, fun h => (mkt_ne_dex_and_pfl gb hd hm hp).2 h.symm⟩
  obtain ⟨d0, _, hd0, ⟨_, sd, _⟩, _⟩ := gb.gi.inv
  cases Option.some.inj (hd.symm.trans hd0)
  cases Option.some.inj (hp.1.symm.trans (h ▸ hd))
  exact (by decide : portfolioLayout.totalSize.toNat ≠ Dex.size.toNat) (hp.2.1.2.1.symm.trans sd)

theorem BookMarginFits.marginFits {w : TypedWorld} {mk : Pubkey} {c : AccountDb}
    (hBMF : BookMarginFits w mk c) (gb : GenesisBookInv w c) {pk : Pubkey} {f m_i : ChainAcct} {i : Nat}
    (hp : PortfolioAt w.progId w.dexKey c pk f)
    (hOpen : ∃ j < 8, (legOf f j).active ≠ 0 ∧ (legOf f j).side ≠ SIDE_FLAT ∧ (legOf f j).market = mk)
    (hi : i < 8) (hAct : (legOf f i).active ≠ 0) (hSide : (legOf f i).side ≠ SIDE_FLAT)
    (hm : MarketAt w.progId w.dexKey c (legOf f i).market m_i) :
    MarginFits (legOf f i) (mktOf m_i) (pflOf f) := by
  obtain ⟨hNot, hMmA, hMmB, hImA, hImB⟩ := hBMF pk f hp hOpen
  have hCap (bpsOf : Market → UInt64) :
      slotCap c f bpsOf i = rawMarginCap (legOf f i) (mktOf m_i) (bpsOf (mktOf m_i)) := by
    rw [slotCap, ite_eq_left ⟨hAct, hSide⟩, hm.1]
  exact (RawMarginFits.toMarginFits (oiLeRaw_of_genesisInv gb.gi hm)
    ⟨hNot i hi hAct hSide m_i hm,
     hCap Market.mmBps ▸ budget_lt hi (slotCap c f Market.mmBps) (fun j => (legOf f j).cachedMm.toNat)
       (pflOf f).totalMm (legOf f i).cachedMm rfl hMmA hMmB,
     hCap Market.imBps ▸ budget_lt hi (slotCap c f Market.imBps) (fun j => (legOf f j).cachedIm.toNat)
       (pflOf f).totalIm (legOf f i).cachedIm rfl hImA hImB⟩)

private theorem cap_and_not_of_frame {w : TypedWorld} {mkR pkR pk : Pubkey} {c c' : AccountDb}
    {d m m' f pf0 pf1 : ChainAcct} (gb : GenesisBookInv w c) (hd : c.accts w.dexKey = some d)
    (hmR : MarketAt w.progId w.dexKey c mkR m) (hmR' : MarketAt w.progId w.dexKey c' mkR m')
    (hpR : PortfolioAt w.progId w.dexKey c pkR f) (hpf0 : PortfolioAt w.progId w.dexKey c pk pf0)
    (hStatM : (mktOf m').markPrice = (mktOf m).markPrice ∧ (mktOf m').minMm = (mktOf m).minMm ∧
      (mktOf m').mmBps = (mktOf m).mmBps ∧ (mktOf m').imBps = (mktOf m).imBps)
    (hFr : ∀ k, k ≠ w.dexKey → k ≠ mkR → k ≠ pkR → c'.accts k = c.accts k)
    (hLeg : ∀ i < 8, ((legOf pf1 i).active ≠ 0 ↔ (legOf pf0 i).active ≠ 0) ∧
      ((legOf pf1 i).side ≠ SIDE_FLAT ↔ (legOf pf0 i).side ≠ SIDE_FLAT) ∧
      (legOf pf1 i).market = (legOf pf0 i).market ∧ (legOf pf1 i).rawBasis = (legOf pf0 i).rawBasis) :
    (∀ bpsOf, bpsOf (mktOf m') = bpsOf (mktOf m) → ∀ i < 8,
      slotCap c' pf1 bpsOf i = slotCap c pf0 bpsOf i) ∧
    ((∀ i < 8, (legOf pf0 i).active ≠ 0 → (legOf pf0 i).side ≠ SIDE_FLAT →
        ∀ m_i, MarketAt w.progId w.dexKey c (legOf pf0 i).market m_i →
          ((legOf pf0 i).rawBasis.toNat * (mktOf m_i).markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64) →
      ∀ i < 8, (legOf pf1 i).active ≠ 0 → (legOf pf1 i).side ≠ SIDE_FLAT →
        ∀ m_i, MarketAt w.progId w.dexKey c' (legOf pf1 i).market m_i →
          ((legOf pf1 i).rawBasis.toNat * (mktOf m_i).markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64) := by
  refine ⟨fun bpsOf hBps i hi => ?_, fun hNot0 i hi hAi hSi m_i hm_i => ?_⟩
  · obtain ⟨hA, hS, hM, hR⟩ := hLeg i hi
    unfold slotCap
    by_cases ho : (legOf pf1 i).active ≠ 0 ∧ (legOf pf1 i).side ≠ SIDE_FLAT
    · have hho0 : (legOf pf0 i).active ≠ 0 ∧ (legOf pf0 i).side ≠ SIDE_FLAT := ⟨hA.mp ho.1, hS.mp ho.2⟩
      obtain ⟨m_i0, hm_i0, _⟩ := sibling_market_live_of_gb gb hpf0 hi hho0.1 hho0.2
      rw [ite_eq_left ho, ite_eq_left hho0, hM]
      by_cases hkm : (legOf pf0 i).market = mkR
      · have hm_i0' := hm_i0.1
        rw [hkm] at hm_i0'
        cases Option.some.inj (hm_i0'.symm.trans hmR.1)
        rw [hkm, hmR'.1, hmR.1]
        simp [rawMarginCap, hR, hStatM.1, hStatM.2.1, hBps]
      · have ⟨hDx, hPk⟩ := mkt_ne_dex_and_pfl gb hd hm_i0 hpR
        rw [(hFr _ hDx hkm hPk).trans hm_i0.1, hm_i0.1]
        simp [rawMarginCap, hR]
    · rw [ite_eq_right ho, ite_eq_right fun h => ho ⟨hA.mpr h.1, hS.mpr h.2⟩]
  · obtain ⟨hA, hS, hM, hR⟩ := hLeg i hi
    obtain ⟨m_i0, hm_i0, _⟩ := sibling_market_live_of_gb gb hpf0 hi (hA.mp hAi) (hS.mp hSi)
    by_cases hkm : (legOf pf0 i).market = mkR
    · have hm_i1 := hm_i.1
      rw [hM, hkm] at hm_i1
      cases Option.some.inj (hm_i1.symm.trans hmR'.1)
      rw [hR, hStatM.1]
      exact hNot0 i hi (hA.mp hAi) (hS.mp hSi) m (hkm ▸ hmR)
    · have ⟨hDx, hPk⟩ := mkt_ne_dex_and_pfl gb hd hm_i0 hpR
      have hm_i1 := hm_i.1
      rw [hM] at hm_i1
      cases Option.some.inj (hm_i1.symm.trans ((hFr _ hDx hkm hPk).trans hm_i0.1))
      rw [hR]
      exact hNot0 i hi (hA.mp hAi) (hS.mp hSi) m_i hm_i0

private theorem pfl_congr {w : TypedWorld} {c c' : AccountDb} {f f' : ChainAcct}
    (h0 : PflMarginFits w c f)
    (hNot : ∀ i < 8, (legOf f' i).active ≠ 0 → (legOf f' i).side ≠ SIDE_FLAT →
      ∀ m_i, MarketAt w.progId w.dexKey c' (legOf f' i).market m_i →
        ((legOf f' i).rawBasis.toNat * (mktOf m_i).markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hMm : ∀ i < 8, slotCap c' f' Market.mmBps i = slotCap c f Market.mmBps i)
    (hIm : ∀ i < 8, slotCap c' f' Market.imBps i = slotCap c f Market.imBps i)
    (hCm : ∀ i < 8, (legOf f' i).cachedMm = (legOf f i).cachedMm)
    (hCi : ∀ i < 8, (legOf f' i).cachedIm = (legOf f i).cachedIm)
    (hTm : (pflOf f').totalMm = (pflOf f).totalMm) (hTi : (pflOf f').totalIm = (pflOf f).totalIm) :
    PflMarginFits w c' f' := by
  obtain ⟨_, hMmA, hMmB, hImA, hImB⟩ := h0
  refine ⟨hNot, ?_, ?_, ?_, ?_⟩
  · rw [hTm, sum_range_congr fun i hi => by rw [hMm i hi, hCm i hi]]
    exact hMmA
  · rw [sum_range_congr hMm]
    exact hMmB
  · rw [hTi, sum_range_congr fun i hi => by rw [hIm i hi, hCi i hi]]
    exact hImA
  · rw [sum_range_congr hIm]
    exact hImB

theorem unchanged_pfl_fits {w : TypedWorld} {mkT mkR pkR pk : Pubkey} {c c' : AccountDb}
    {d d' m m' f pf : ChainAcct} (hBMF : BookMarginFits w mkT c)
    (gb : GenesisBookInv w c) (gb' : GenesisBookInv w c')
    (hd : c.accts w.dexKey = some d) (hd' : c'.accts w.dexKey = some d')
    (hmR : MarketAt w.progId w.dexKey c mkR m) (hmR' : MarketAt w.progId w.dexKey c' mkR m')
    (hpR : PortfolioAt w.progId w.dexKey c pkR f) (hp' : PortfolioAt w.progId w.dexKey c' pk pf)
    (hpk : pk ≠ pkR)
    (hOpen' : ∃ j < 8, (legOf pf j).active ≠ 0 ∧ (legOf pf j).side ≠ SIDE_FLAT ∧ (legOf pf j).market = mkT)
    (hStatM : (mktOf m').markPrice = (mktOf m).markPrice ∧ (mktOf m').minMm = (mktOf m).minMm ∧
      (mktOf m').mmBps = (mktOf m).mmBps ∧ (mktOf m').imBps = (mktOf m).imBps)
    (hFr : ∀ k, k ≠ w.dexKey → k ≠ mkR → k ≠ pkR → c'.accts k = c.accts k) :
    PflMarginFits w c' pf := by
  have ⟨hDx, hMk⟩ := pfl_ne_dex_and_mkt gb' hd' hmR' hp'
  have hp0 : PortfolioAt w.progId w.dexKey c pk pf := ⟨(hFr pk hDx hMk hpk).symm.trans hp'.1, hp'.2⟩
  have h0 := hBMF pk pf hp0 hOpen'
  obtain ⟨hCap, hNot⟩ := cap_and_not_of_frame gb hd hmR hmR' hpR hp0 hStatM hFr
    (fun _ _ => ⟨Iff.rfl, Iff.rfl, rfl, rfl⟩)
  exact pfl_congr h0 (hNot h0.1) (hCap Market.mmBps hStatM.2.2.1) (hCap Market.imBps hStatM.2.2.2)
    (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl

theorem BookMarginFits.of_refresh {w : TypedWorld} {mkT mkR pkR : Pubkey} {c c' : AccountDb}
    {d d' m m' f f' : ChainAcct} {idx : UInt64} (hBMF : BookMarginFits w mkT c)
    (gb : GenesisBookInv w c) (gb' : GenesisBookInv w c')
    (hd : c.accts w.dexKey = some d) (hd' : c'.accts w.dexKey = some d')
    (hmR : MarketAt w.progId w.dexKey c mkR m) (hmR' : MarketAt w.progId w.dexKey c' mkR m')
    (hpR : PortfolioAt w.progId w.dexKey c pkR f) (hpR' : PortfolioAt w.progId w.dexKey c' pkR f')
    (idxLt : idx.toNat < 8) (hAct : (legOf f idx.toNat).active ≠ 0)
    (hSide : (legOf f idx.toNat).side ≠ SIDE_FLAT) (hMkt : (legOf f idx.toNat).market = mkR)
    (hAct' : (legOf f' idx.toNat).active ≠ 0) (hSide' : (legOf f' idx.toNat).side ≠ SIDE_FLAT)
    (hMkt' : (legOf f' idx.toNat).market = mkR)
    (hDelta : RefreshMarginDelta (mktOf m) (mktOf m') (pflOf f) (pflOf f')
      (legOf f idx.toNat) (legOf f' idx.toNat))
    (hSib : ∀ j, j < 8 → j ≠ idx.toNat → legOf f' j = legOf f j)
    (hFr : ∀ k, k ≠ w.dexKey → k ≠ mkR → k ≠ pkR → c'.accts k = c.accts k) :
    BookMarginFits w mkT c' := by
  have hStatM := And.intro hDelta.markPrice (And.intro hDelta.minMm (And.intro hDelta.mmBps hDelta.imBps))
  intro pk pf hp' hOpen'
  by_cases hpk : pk = pkR
  · subst hpk
    cases Option.some.inj (hp'.1.symm.trans hpR'.1)
    have hLeg : ∀ i < 8, ((legOf f' i).active ≠ 0 ↔ (legOf f i).active ≠ 0) ∧
        ((legOf f' i).side ≠ SIDE_FLAT ↔ (legOf f i).side ≠ SIDE_FLAT) ∧
        (legOf f' i).market = (legOf f i).market ∧ (legOf f' i).rawBasis = (legOf f i).rawBasis := fun i hi => by
      by_cases hEq : i = idx.toNat
      · subst hEq
        exact ⟨⟨fun _ => hAct, fun _ => hAct'⟩, ⟨fun _ => hSide, fun _ => hSide'⟩,
          hMkt'.trans hMkt.symm, hDelta.rawBasis⟩
      · rw [hSib i hi hEq]
        exact ⟨Iff.rfl, Iff.rfl, rfl, rfl⟩
    obtain ⟨j, hj, hjA, hjS, hjM⟩ := hOpen'
    obtain ⟨hNot0, hMmA, hMmB, hImA, hImB⟩ := hBMF pk f hpR
      ⟨j, hj, (hLeg j hj).1.mp hjA, (hLeg j hj).2.1.mp hjS, (hLeg j hj).2.2.1 ▸ hjM⟩
    obtain ⟨hCap, hNot⟩ := cap_and_not_of_frame gb hd hmR hmR' hpR hpR hStatM hFr hLeg
    have hOi' := oiLeRaw_of_genesisInv gb'.gi hmR'
    have hMmLe : (legOf f' idx.toNat).cachedMm.toNat ≤ slotCap c f Market.mmBps idx.toNat := by
      rw [← hCap Market.mmBps hDelta.mmBps idx.toNat idxLt, hDelta.cachedMm, slotCap,
        ite_eq_left ⟨hAct', hSide'⟩, hMkt', hmR'.1]
      exact newMarginNat_le_rawMarginCap (mktOf m').mmBps hOi'
    have hImLe : (legOf f' idx.toNat).cachedIm.toNat ≤ slotCap c f Market.imBps idx.toNat := by
      rw [← hCap Market.imBps hDelta.imBps idx.toNat idxLt, hDelta.cachedIm, slotCap,
        ite_eq_left ⟨hAct', hSide'⟩, hMkt', hmR'.1]
      exact newMarginNat_le_rawMarginCap (mktOf m').imBps hOi'
    refine ⟨hNot hNot0, ?_, ?_, ?_, ?_⟩
    · rw [sum_range_congr fun i hi => by rw [hCap Market.mmBps hDelta.mmBps i hi]]
      exact budget_step idxLt (slotCap c f Market.mmBps) (fun i => (legOf f i).cachedMm.toNat)
        (fun i => (legOf f' i).cachedMm.toNat) (pflOf f).totalMm.toNat (pflOf f').totalMm.toNat
        hDelta.totalMm hMmLe (fun j hj hne => by rw [hSib j hj hne]) hMmA hMmB
    · rw [sum_range_congr fun i hi => hCap Market.mmBps hDelta.mmBps i hi]
      exact hMmB
    · rw [sum_range_congr fun i hi => by rw [hCap Market.imBps hDelta.imBps i hi]]
      exact budget_step idxLt (slotCap c f Market.imBps) (fun i => (legOf f i).cachedIm.toNat)
        (fun i => (legOf f' i).cachedIm.toNat) (pflOf f).totalIm.toNat (pflOf f').totalIm.toNat
        hDelta.totalIm hImLe (fun j hj hne => by rw [hSib j hj hne]) hImA hImB
    · rw [sum_range_congr fun i hi => hCap Market.imBps hDelta.imBps i hi]
      exact hImB
  · exact unchanged_pfl_fits hBMF gb gb' hd hd' hmR hmR' hpR hp' hpk hOpen' hStatM hFr

theorem BookMarginFits.of_probe {w : TypedWorld} {mkT mkR pkR : Pubkey} {c c' : AccountDb}
    {d d' m m' f f' : ChainAcct} {idx : UInt64} (hBMF : BookMarginFits w mkT c)
    (gb : GenesisBookInv w c) (gb' : GenesisBookInv w c')
    (hd : c.accts w.dexKey = some d) (hd' : c'.accts w.dexKey = some d')
    (hmR : MarketAt w.progId w.dexKey c mkR m) (hmR' : MarketAt w.progId w.dexKey c' mkR m')
    (hpR : PortfolioAt w.progId w.dexKey c pkR f) (hpR' : PortfolioAt w.progId w.dexKey c' pkR f')
    (hRm : mktOf m' = mktOf m) (hRh : pflOf f' = pflOf f)
    (hRl : legOf f' idx.toNat = { legOf f idx.toNat with bankruptMark := 1, lastRefreshSlot := c.slot })
    (hSib : ∀ j, j < 8 → j ≠ idx.toNat → legOf f' j = legOf f j)
    (hFr : ∀ k, k ≠ w.dexKey → k ≠ mkR → k ≠ pkR → c'.accts k = c.accts k) :
    BookMarginFits w mkT c' := by
  have hStatM := And.intro (congrArg Market.markPrice hRm) (And.intro (congrArg Market.minMm hRm)
    (And.intro (congrArg Market.mmBps hRm) (congrArg Market.imBps hRm)))
  intro pk pf hp' hOpen'
  by_cases hpk : pk = pkR
  · subst hpk
    cases Option.some.inj (hp'.1.symm.trans hpR'.1)
    have hLegP : ∀ i < 8, ((legOf f' i).active ≠ 0 ↔ (legOf f i).active ≠ 0) ∧
        ((legOf f' i).side ≠ SIDE_FLAT ↔ (legOf f i).side ≠ SIDE_FLAT) ∧
        (legOf f' i).market = (legOf f i).market ∧ (legOf f' i).rawBasis = (legOf f i).rawBasis ∧
        (legOf f' i).cachedMm = (legOf f i).cachedMm ∧ (legOf f' i).cachedIm = (legOf f i).cachedIm := fun i hi => by
      by_cases hEq : i = idx.toNat
      · subst hEq
        simp [hRl]
      · rw [hSib i hi hEq]
        exact ⟨Iff.rfl, Iff.rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨j, hj, hjA, hjS, hjM⟩ := hOpen'
    have h0 := hBMF pk f hpR ⟨j, hj, (hLegP j hj).1.mp hjA, (hLegP j hj).2.1.mp hjS, (hLegP j hj).2.2.1 ▸ hjM⟩
    obtain ⟨hCap, hNot⟩ := cap_and_not_of_frame gb hd hmR hmR' hpR hpR hStatM hFr
      (fun i hi => ⟨(hLegP i hi).1, (hLegP i hi).2.1, (hLegP i hi).2.2.1, (hLegP i hi).2.2.2.1⟩)
    exact pfl_congr h0 (hNot h0.1) (hCap Market.mmBps hStatM.2.2.1) (hCap Market.imBps hStatM.2.2.2)
      (fun i hi => (hLegP i hi).2.2.2.2.1) (fun i hi => (hLegP i hi).2.2.2.2.2)
      (congrArg PortfolioHeader.totalMm hRh) (congrArg PortfolioHeader.totalIm hRh)
  · exact unchanged_pfl_fits hBMF gb gb' hd hd' hmR hmR' hpR hp' hpk hOpen' hStatM hFr
#print axioms BookMarginFits.marginFits
#print axioms BookMarginFits.of_refresh
#print axioms BookMarginFits.of_probe
end Percolator.Verify.TypedWindDownMarginFits
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownMarginFits."
