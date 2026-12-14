import Percolator.Verify.TypedWindDownDynRefresh

/-!
# Dynamic Bankrupt Probe & Live Sibling Market Lemmas (Issue #146 P1 #1)

Provides:
- `op10_probeBankrupt_dyn_of_gb`: `RefreshLeg(optFlag = 2, probeBankrupt)` from `GenesisBookInv`.
- `sibling_market_live_of_gb`: every active open leg points to a live (`ACTIVE ∨ WINDDOWN`) market.
- `distinct_slot_markets_of_gb`: distinct active slots of a portfolio point to distinct markets.
- `mkt_ne_dex_and_pfl`: any `MarketAt` key is distinct from `dexKey` and any `PortfolioAt` key.
-/

namespace Percolator.Verify.TypedWindDownDynProbe

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ChainLegSum
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums TypedWindDownAndLiveness TypedWindDownTrace
open TypedOutageExit TypedWindDownComplete TypedWindDownMulti TypedGeneralLiveness
open TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownPlan TypedWindDownReachableAux
open TypedMarketBookBase TypedMarketBookTrace TypedMarketBookExtractAux TypedMarketBookExtract
open TypedLiveRefresh TypedLiqMultiLegExists TypedLiqMultiLegCover TypedLiqMultiLegFinal
open TypedWindDownDynActive TypedWindDownDynMarked TypedWindDownDynRefresh

/-- Per-slot state-independent raw margin cap for an open leg in `c` (0 if inactive or flat). -/
def slotCap (c : AccountDb) (f : ChainAcct) (bpsOf : Market → UInt64) (i : Nat) : Nat :=
  let l := legOf f i
  if l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT then
    match c.accts l.market with
    | some m => rawMarginCap l (mktOf m) (bpsOf (mktOf m))
    | none => 0
  else 0

/-- Per-portfolio single-state margin-budget safety in `c`. -/
def PflMarginFits (w : TypedWorld) (c : AccountDb) (f : ChainAcct) : Prop :=
  (∀ i < 8, (legOf f i).active ≠ 0 → (legOf f i).side ≠ SIDE_FLAT →
    ∀ m_i, MarketAt w.progId w.dexKey c (legOf f i).market m_i →
      ((legOf f i).rawBasis.toNat * (mktOf m_i).markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64) ∧
  (pflOf f).totalMm.toNat +
    ((List.range 8).map fun i => slotCap c f Market.mmBps i - (legOf f i).cachedMm.toNat).sum < 2 ^ 64 ∧
  ((List.range 8).map fun i => slotCap c f Market.mmBps i).sum < 2 ^ 64 ∧
  (pflOf f).totalIm.toNat +
    ((List.range 8).map fun i => slotCap c f Market.imBps i - (legOf f i).cachedIm.toNat).sum < 2 ^ 64 ∧
  ((List.range 8).map fun i => slotCap c f Market.imBps i).sum < 2 ^ 64

/-- Single-state margin-budget safety for all portfolios holding an open leg on market `mk` in `c`. -/
def BookMarginFits (w : TypedWorld) (mk : Pubkey) (c : AccountDb) : Prop :=
  ∀ pk f, PortfolioAt w.progId w.dexKey c pk f →
    (∃ j < 8, (legOf f j).active ≠ 0 ∧ (legOf f j).side ≠ SIDE_FLAT ∧ (legOf f j).market = mk) →
    PflMarginFits w c f

theorem refreshLeg_nonOut' :
    IxOp.refreshLeg ≠ 7 ∧ IxOp.refreshLeg ≠ 9 ∧ IxOp.refreshLeg ≠ 12 ∧
    IxOp.refreshLeg ≠ 21 ∧ IxOp.refreshLeg ≠ 25 := by decide

private theorem dist3_of_book' {dx mk pk : Pubkey} {openJb flatJb : List Jb}
    {f : ChainAcct} {idx : UInt64}
    (hnd : (dx :: mk :: (openJb.map Jb.key ++ flatJb.map Jb.key)).Nodup)
    (hIn : (⟨pk, f, idx⟩ : Jb) ∈ openJb) : [dx, mk, pk].Nodup := by
  have hnd1 := List.nodup_cons.mp hnd
  have hnd2 := List.nodup_cons.mp hnd1.2
  have hmem : pk ∈ openJb.map Jb.key ++ flatJb.map Jb.key :=
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨⟨pk, f, idx⟩, hIn, rfl⟩))
  refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_,
    List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩
  · rcases List.mem_cons.mp h with rfl | h'
    · exact hnd1.1 (List.mem_cons_self ..)
    · exact hnd1.1 (List.mem_cons_of_mem _ ((List.mem_singleton.mp h') ▸ hmem))
  · exact hnd2.1 ((List.mem_singleton.mp h) ▸ hmem)

private theorem pk_loss_of_bk (M : Market) (H : PortfolioHeader) (L : Leg)
    (hBk : TypedGeneralLiveness.kSideOf L M < L.entryK ∧ 0 < legShortfallNat H L M) :
    (let l := LegV L
    let k := if l.side == SIDE_LONG then M.kLong else M.kShort
    k < l.entryK ∧ l.posPnl.toNat + H.capital.toNat + l.lockedMm.toNat <
      min (2 ^ 64 - 1) ((l.rawBasis.toNat * (l.entryK - k).toNat + (POS_SCALE * K_SCALE).toNat - 1) /
        (POS_SCALE * K_SCALE).toNat)) := by
  have hSf := hBk.2
  unfold legShortfallNat legLossNat at hSf
  simp only [hBk.1, ↓reduceIte] at hSf
  have hKeq : (if L.side == SIDE_LONG then M.kLong else M.kShort) =
      TypedGeneralLiveness.kSideOf L M := by
    unfold TypedGeneralLiveness.kSideOf
    cases Decidable.em (L.side = SIDE_LONG) with
    | inl hs => simp [hs]
    | inr hs => simp [hs]
  dsimp only [LegV]
  rw [hKeq]
  exact ⟨hBk.1, by omega⟩

/-- Unified `RefreshLeg(optFlag = 2, probeBankrupt)` from `GenesisBookInv` for ANY bankrupt open leg
    on ANY `STATUS_ACTIVE` or `STATUS_WINDDOWN` market. -/
theorem op10_probeBankrupt_dyn_of_gb {w : TypedWorld} {c : AccountDb} {d m f : ChainAcct}
    {mk pk : Pubkey} {idx : UInt64} (gb : GenesisBookInv w c) (hcdb : ChainDataBounded c)
    (hd : c.accts w.dexKey = some d) (hm : MarketAt w.progId w.dexKey c mk m)
    (hSt : (mktOf m).status = STATUS_ACTIVE ∨ (mktOf m).status = STATUS_WINDDOWN)
    (hp : PortfolioAt w.progId w.dexKey c pk f) (idxLt : idx.toNat < 8)
    (hAct : (legOf f idx.toNat).active ≠ 0) (hMkt : (legOf f idx.toNat).market = mk)
    (hSide : (legOf f idx.toNat).side ≠ SIDE_FLAT)
    (hBk : TypedGeneralLiveness.kSideOf (legOf f idx.toNat) (mktOf m) < (legOf f idx.toNat).entryK ∧
      0 < legShortfallNat (pflOf f) (legOf f idx.toNat) (mktOf m)) :
    ∃ c' d' m' f', StpOp (worldPr w) IxOp.refreshLeg c c' ∧
      GenesisBookInv w c' ∧ ChainDataBounded c' ∧ c'.slot = c.slot ∧
      c'.accts w.dexKey = some d' ∧ MarketAt w.progId w.dexKey c' mk m' ∧
      PortfolioAt w.progId w.dexKey c' pk f' ∧
      mktOf m' = mktOf m ∧ pflOf f' = pflOf f ∧
      legOf f' idx.toNat = { legOf f idx.toNat with bankruptMark := 1, lastRefreshSlot := c.slot } ∧
      (∀ j, j < 8 → j ≠ idx.toNat → legOf f' j = legOf f j) ∧
      ∀ k, k ≠ w.dexKey → k ≠ mk → k ≠ pk → c'.accts k = c.accts k := by
  obtain ⟨openJb, flatJb, eb⟩ := extract_book_of_genesisBookInv gb hd hm
  have hIn := eb.complete pk f hp idx.toNat idxLt hAct hMkt
  have hInOpen : (⟨pk, f, idx⟩ : Jb) ∈ openJb := by
    rw [UInt64.ofNat_toNat] at hIn
    rcases hIn with hO | hF
    · exact hO
    · exact absurd (eb.flatOk _ hF).2.2.2.2.2.2.1 hSide
  obtain ⟨_, _, hFirst, _, hMid, _, _, hRawPos⟩ := eb.openOk _ hInOpen
  dsimp only [Jb.leg] at hFirst hMid hRawPos
  obtain ⟨d0, _, hd0, ⟨od, sd, dm⟩, _⟩ := gb.gi.inv
  cases Option.some.inj (hd.symm.trans hd0)
  have hDist := dist3_of_book' eb.distinct hInOpen
  have hAcc : Acc (worldPr w).pid w.dexKey d f :=
    ⟨od, hp.2.1.1, sd, hp.2.1.2.1, dm, hp.2.1.2.2, hp.2.2⟩
  have hMAcc : MAcc (worldPr w).pid w.dexKey m :=
    ⟨hm.2.1.1, hm.2.1.2.1, hm.2.1.2.2, hm.2.2, hSt⟩
  have hPk : Pk mk (Market.readBytes m.data) (PortfolioHeader.readBytes f.data) (VW f) idx := by
    refine ⟨idxLt, fun j hj => by
      dsimp only [VW, LegV]
      exact hFirst j hj, by
      dsimp only [VW, LegV]
      exact ⟨hAct, hMid, hMkt, hSide, UInt64.lt_iff_toNat_lt.mpr hRawPos⟩, ?_⟩
    dsimp only [VW]
    dsimp only [legOf, mktOf, pflOf] at hBk
    exact pk_loss_of_bk (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
      (portfolioLayout.readSlotBytes f.data idx.toNat) hBk
  obtain ⟨c', d', m', f', ⟨hStp, _⟩, hcdb', hd', hm', hf', hAcc', hMAcc', _, hRm, hRh, hRl, hSib, hSlot, hFr⟩ :=
    op10_probeBankrupt_marks_leg (worldPr w) hcdb hDist hd hm.1 hp.1 hAcc hMAcc hPk
  exact ⟨c', d', m', f', hStp, genesisBookInv_stpOp refreshLeg_nonOut' gb hStp, hcdb', hSlot,
    hd', ⟨hm', ⟨hMAcc'.own, hMAcc'.size, hMAcc'.magic⟩, hMAcc'.dex⟩,
    ⟨hf', ⟨hAcc'.fOwn, hAcc'.fSize, hAcc'.fMagic⟩, hAcc'.fDex⟩, hRm, hRh, hRl, hSib, hFr⟩

theorem sibling_market_live_of_gb {w : TypedWorld} {c : AccountDb} {pk : Pubkey} {f : ChainAcct}
    (gb : GenesisBookInv w c) (hp : PortfolioAt w.progId w.dexKey c pk f)
    {j : Nat} (hj : j < 8) (hAct : (legOf f j).active ≠ 0) (hSide : (legOf f j).side ≠ SIDE_FLAT) :
    ∃ m_j, MarketAt w.progId w.dexKey c (legOf f j).market m_j ∧
      ((mktOf m_j).status = STATUS_ACTIVE ∨ (mktOf m_j).status = STATUS_WINDDOWN) := by
  obtain ⟨_, hResInv, pkeys, _, hPin, _, hPfl, hMkt⟩ := gb.book
  obtain ⟨_, _, hMktEx⟩ := hPfl pk f hp
  obtain ⟨_, _, m_j, hm_j⟩ := hMktEx j hj hAct
  have hGlob := gb.validStatus (legOf f j).market m_j hm_j
  refine ⟨m_j, hm_j, ?_⟩
  rcases hGlob with hA | hW | hR
  · exact Or.inl hA
  · exact Or.inr hW
  · exfalso
    have hAl0 : (mktOf m_j).activeLegs = 0 := (hResInv (legOf f j).market m_j hm_j hR).2.2.2.2.1
    have hSum := (hMkt (legOf f j).market m_j hm_j).2.2.2.2.2.1
    have hMem := hPin pk f hp
    have hPos : 1 ≤ pflMktActiveAt w.progId w.dexKey (legOf f j).market c pk := by
      unfold pflMktActiveAt accountCreditAt pflMktActive pflSlotSum
      simp only [hp.1, hp.2.1, hp.2.2, and_self, ↓reduceIte]
      have hMemJ : j ∈ List.range 8 := List.mem_range.mpr hj
      have hSlot1 : slotActive (legOf f j).market (legOf f j) = 1 := by
        simp [slotActive, hAct, hSide]
      have hLe : ∀ l : List Nat, j ∈ l → slotActive (legOf f j).market (legOf f j) ≤
          (l.map fun k => slotActive (legOf f j).market (legOf f k)).sum := by
        intro l hl
        induction l with
        | nil => cases hl
        | cons a xs ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hl with rfl | hm'
          · exact Nat.le_add_right ..
          · exact Nat.le_trans (ih hm') (Nat.le_add_left ..)
      have hLe8 := hLe (List.range 8) hMemJ
      omega
    have hLeSum : ∀ l : List Pubkey, pk ∈ l →
        pflMktActiveAt w.progId w.dexKey (legOf f j).market c pk ≤
        sumListMap (pflMktActiveAt w.progId w.dexKey (legOf f j).market c) l := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons a xs ih =>
        simp only [sumListMap]
        rcases List.mem_cons.mp hl with rfl | hm'
        · exact Nat.le_add_right ..
        · exact Nat.le_trans (ih hm') (Nat.le_add_left ..)
    have hLeSum' := hLeSum pkeys hMem
    rw [hAl0] at hSum
    have h0 : (0 : UInt64).toNat = 0 := rfl
    omega

theorem distinct_slot_markets_of_gb {w : TypedWorld} {c : AccountDb} {pk : Pubkey} {f : ChainAcct}
    (gb : GenesisBookInv w c) (hp : PortfolioAt w.progId w.dexKey c pk f)
    {i j : Nat} (hi : i < 8) (hj : j < 8) (hAi : (legOf f i).active ≠ 0)
    (hAj : (legOf f j).active ≠ 0) (hne : i ≠ j) :
    (legOf f i).market ≠ (legOf f j).market := by
  obtain ⟨_, _, _, _, _, _, hPfl, hMkt⟩ := gb.book
  obtain ⟨_, hDistMid, hEx⟩ := hPfl pk f hp
  obtain ⟨_, _, m_i, hm_i⟩ := hEx i hi hAi
  intro hEq
  have hMidI : (legOf f i).marketId = (mktOf m_i).marketId :=
    ((hMkt _ m_i hm_i).2.2.1 pk f hp i hi hAi).mp rfl
  have hMidJ : (legOf f j).marketId = (mktOf m_i).marketId :=
    ((hMkt _ m_i hm_i).2.2.1 pk f hp j hj hAj).mp hEq.symm
  exact hne (hDistMid i j hi hj hAi hAj (hMidI.trans hMidJ.symm))

theorem mkt_ne_dex_and_pfl {w : TypedWorld} {c : AccountDb} {d m f : ChainAcct} {mk pk : Pubkey}
    (gb : GenesisBookInv w c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) (hp : PortfolioAt w.progId w.dexKey c pk f) :
    mk ≠ w.dexKey ∧ mk ≠ pk := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨d0, _, hd0, ⟨_, sd, _⟩, _⟩ := gb.gi.inv
    cases Option.some.inj (hd.symm.trans hd0)
    cases Option.some.inj (hm.1.symm.trans (h ▸ hd))
    exact (by decide : Dex.size.toNat ≠ Market.size.toNat) (sd.symm.trans hm.2.1.2.1)
  · cases Option.some.inj (hm.1.symm.trans (h ▸ hp.1))
    exact (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat)
      (hm.2.1.2.1.symm.trans hp.2.1.2.1)

#print axioms op10_probeBankrupt_dyn_of_gb
#print axioms sibling_market_live_of_gb

end Percolator.Verify.TypedWindDownDynProbe

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownDynProbe."
