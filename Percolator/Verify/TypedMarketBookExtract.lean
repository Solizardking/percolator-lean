import Percolator.Verify.TypedMarketBookExtractAux

/-!
# Genesis-Derived Open-Leg & Flat-Claimant Book Extraction (Issue #146)

Extracts the complete partition `(openJb, flatJb)` of ALL live legs on any market `mk`
directly from `GenesisBookInv` (via `MarketLegBookInv`), with exact `rawBasisLong`,
`rawBasisShort`, `activeLegs`, and `totalPosPnl` (open + flat) sums.
-/

namespace Percolator.Verify.TypedMarketBookExtract

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedWindDownComplete TypedMarketBookBase TypedMarketBookTrace TypedMarketBookExtractAux Classical

/-- Extracts the complete open-leg + flat-claimant book on ANY live market directly from `GenesisBookInv`. -/
theorem extract_book_of_genesisBookInv {w : TypedWorld} {c : AccountDb} {d m : ChainAcct}
    {mk : Pubkey} (gb : GenesisBookInv w c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) :
    ∃ openJb flatJb : List Jb, ExtractedBook w mk c m openJb flatJb := by
  obtain ⟨pkeys, pnd, pcov, _, hPfl, hMkt⟩ := gb.book.2.2
  obtain ⟨_, _, hbi, hSumL, hSumS, hSumA, hSumP⟩ := hMkt mk m hm
  let allJb := pkeys.filterMap (extractJb w.progId w.dexKey mk c)
  let pOpen : Jb → Bool := fun j => decide (j.leg.side ≠ SIDE_FLAT)
  let openJb := allJb.filter pOpen
  let flatJb := allJb.filter fun j => !pOpen j
  have hExtSome : ∀ pk j, extractJb w.progId w.dexKey mk c pk = some j →
      j.key = pk ∧ PortfolioAt w.progId w.dexKey c j.key j.acct ∧ j.idx.toNat < 8 ∧
      findActiveSlotOnMkt mk j.acct = some j.idx.toNat := by
    intro pk j hEq
    unfold extractJb at hEq
    cases hAcc : c.accts pk with
    | none => simp [hAcc] at hEq
    | some p =>
      simp only [hAcc] at hEq
      by_cases hLive : IsPflAcct w.progId p ∧ (pflOf p).dex = w.dexKey
      · simp [hLive] at hEq
        cases hF : findActiveSlotOnMkt mk p with
        | none => simp [hF] at hEq
        | some idx =>
          simp only [hF] at hEq
          cases Option.some.inj hEq
          have hi : idx < 8 := List.mem_range.mp (List.mem_of_find?_eq_some hF)
          have hTo : (UInt64.ofNat idx).toNat = idx := ofNat_u64_toNat_lt8 hi
          exact ⟨rfl, ⟨hAcc, hLive⟩, by simpa [hTo] using hi, by simpa [hTo] using hF⟩
      · simp only [hLive, ↓reduceIte] at hEq
        cases hEq
  have hAllInfo : ∀ j ∈ allJb,
      PortfolioAt w.progId w.dexKey c j.key j.acct ∧ j.idx.toNat < 8 ∧
      (∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
        (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ (mktOf m).marketId) ∧
      j.leg.active ≠ 0 ∧ j.leg.marketId = (mktOf m).marketId ∧ j.leg.market = mk ∧
      LegWf j.leg := by
    intro j hj
    obtain ⟨pk, _, hEq⟩ := List.mem_filterMap.mp hj
    obtain ⟨_, hp, hilt, hF⟩ := hExtSome pk j hEq
    obtain ⟨hwf, hdm, _⟩ := hPfl j.key j.acct hp
    obtain ⟨_, hact, hmk, hmid, hOth, _⟩ := extract_slot_unique hdm (hbi j.key j.acct hp) hF
    exact ⟨hp, hilt, fun i hi => hOth i (Nat.lt_trans hi hilt) (Nat.ne_of_lt hi), hact, hmid, hmk, hwf _ hilt⟩
  have hAllNd : (allJb.map Jb.key).Nodup :=
    pnd.sublist (filterMap_map_sublist pkeys (extractJb w.progId w.dexKey mk c) Jb.key fun a b h => (hExtSome a b h).1)
  have hPartNd := partition_keys_nodup allJb pOpen Jb.key hAllNd
  have hDexSz : d.data.size = Dex.size.toNat := by
    obtain ⟨d', _, hd', live, _⟩ := gb.gi.inv
    cases Option.some.inj (hd.symm.trans hd')
    exact live.2.1
  have hNeDM : w.dexKey ≠ mk := fun he =>
    (by decide : Dex.size.toNat ≠ Market.size.toNat)
      (hDexSz.symm.trans ((congrArg (·.data.size) (Option.some.inj (hd.symm.trans (he ▸ hm.1)))).trans hm.2.1.2.1))
  have hNeKeys : ∀ j ∈ allJb, j.key ≠ w.dexKey ∧ j.key ≠ mk := fun j hj => by
    have hp := (hAllInfo j hj).1
    refine ⟨fun he => (by decide : portfolioLayout.totalSize.toNat ≠ Dex.size.toNat)
        (hp.2.1.2.1.symm.trans ((congrArg (·.data.size) (Option.some.inj (hp.1.symm.trans (he ▸ hd)))).trans hDexSz)),
      fun he => (by decide : portfolioLayout.totalSize.toNat ≠ Market.size.toNat)
        (hp.2.1.2.1.symm.trans ((congrArg (·.data.size)
          (Option.some.inj (hp.1.symm.trans (he ▸ hm.1)))).trans hm.2.1.2.1))⟩
  have hDist : (w.dexKey :: mk :: (openJb.map Jb.key ++ flatJb.map Jb.key)).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, hPartNd⟩⟩
    · rcases List.mem_cons.mp h with rfl | h'
      · exact hNeDM rfl
      · rcases List.mem_append.mp h' with h1 | h2
        · obtain ⟨j, hj, he⟩ := List.mem_map.mp h1
          exact (hNeKeys j (List.mem_filter.mp hj).1).1 he
        · obtain ⟨j, hj, he⟩ := List.mem_map.mp h2
          exact (hNeKeys j (List.mem_filter.mp hj).1).1 he
    · rcases List.mem_append.mp h with h1 | h2
      · obtain ⟨j, hj, he⟩ := List.mem_map.mp h1
        exact (hNeKeys j (List.mem_filter.mp hj).1).2 he
      · obtain ⟨j, hj, he⟩ := List.mem_map.mp h2
        exact (hNeKeys j (List.mem_filter.mp hj).1).2 he
  have hCreditCollapse (fSlot : Leg → Nat) (fJb : Jb → Nat)
      (hZero : ∀ L, ¬ (L.active ≠ 0 ∧ L.market = mk) → fSlot L = 0)
      (hVal : ∀ j, fSlot j.leg = fJb j) :
      sumListMap (accountCreditAt (fun a => IsPflAcct w.progId a ∧ (pflOf a).dex = w.dexKey)
        (pflSlotSum fSlot) c) pkeys = (allJb.map fJb).sum := by
    refine filterMap_sum_eq pkeys (extractJb w.progId w.dexKey mk c) fJb _ fun pk _ => ?_
    unfold extractJb accountCreditAt
    cases hAcc : c.accts pk with
    | none => rfl
    | some p =>
      by_cases hLive : IsPflAcct w.progId p ∧ (pflOf p).dex = w.dexKey
      · simp [hLive]
        cases hF : findActiveSlotOnMkt mk p with
        | none =>
          have hF' : (List.range 8).find? (slotMatchesMkt mk p) = none := hF
          exact list_sum_zero_all (List.range 8) (fun j => fSlot (legOf p j)) fun j hj =>
            hZero _ fun h => by
              have hFalse := List.find?_eq_none.mp hF' j hj
              exact hFalse (slotMatchesMkt_iff.mpr h)
        | some idx =>
          obtain ⟨_, hdm, _⟩ := hPfl pk p ⟨hAcc, hLive⟩
          obtain ⟨hi, _, _, _, _, hNot⟩ := extract_slot_unique hdm (hbi pk p ⟨hAcc, hLive⟩) hF
          have hTo := ofNat_u64_toNat_lt8 hi
          have hS := list_sum_single (List.range 8) List.nodup_range idx (List.mem_range.mpr hi)
            (fun j => fSlot (legOf p j)) fun j hj hne => hZero _ (hNot j (List.mem_range.mp hj) hne)
          dsimp only [pflSlotSum]
          rw [hS, ← hVal ⟨pk, p, UInt64.ofNat idx⟩]
          dsimp only [Jb.leg, legOf]
          rw [hTo]
      · simp [hLive]
  have hRawL : (mktOf m).rawBasisLong.toNat =
      (openJb.map fun j => if j.leg.side = SIDE_LONG then j.leg.rawBasis.toNat else 0).sum := by
    rw [← hSumL, filter_sum_eq_ite]
    refine Eq.trans (hCreditCollapse (slotLong mk) (fun j => slotLong mk j.leg)
      (fun L h => by
        unfold slotLong
        exact ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩)
      (fun _ => rfl)) ?_
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    obtain ⟨_, _, _, hact, _, hmk, _⟩ := hAllInfo j hj
    unfold slotLong pOpen
    by_cases hs : j.leg.side = SIDE_LONG
    · simp [hact, hmk, hs, (by decide : SIDE_LONG ≠ SIDE_FLAT)]
    · simp [hact, hmk, hs]
  have hRawS : (mktOf m).rawBasisShort.toNat =
      (openJb.map fun j => if j.leg.side = SIDE_LONG then 0 else j.leg.rawBasis.toNat).sum := by
    rw [← hSumS, filter_sum_eq_ite]
    refine Eq.trans (hCreditCollapse (slotShort mk) (fun j => slotShort mk j.leg)
      (fun L h => by
        unfold slotShort
        exact ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩)
      (fun _ => rfl)) ?_
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    obtain ⟨_, _, _, hact, _, hmk, hwf⟩ := hAllInfo j hj
    unfold slotShort pOpen
    rcases hwf hact with ⟨hSide | hSide, _⟩ | ⟨hFlat, _⟩
    · simp [hact, hmk, hSide, (by decide : SIDE_LONG ≠ SIDE_SHORT)]
    · simp [hact, hmk, hSide, (by decide : SIDE_SHORT ≠ SIDE_FLAT), (by decide : SIDE_SHORT ≠ SIDE_LONG)]
    · simp [hFlat, (by decide : SIDE_FLAT ≠ SIDE_SHORT)]
  have hLegs : (mktOf m).activeLegs.toNat = openJb.length := by
    rw [← hSumA, filter_length_eq_sum]
    refine Eq.trans (hCreditCollapse (slotActive mk) (fun j => slotActive mk j.leg)
      (fun L h => by
        unfold slotActive
        exact ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩)
      (fun _ => rfl)) ?_
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    obtain ⟨_, _, _, hact, _, hmk, _⟩ := hAllInfo j hj
    unfold slotActive pOpen
    by_cases hnf : j.leg.side ≠ SIDE_FLAT
    · simp [hact, hmk, hnf]
    · simp [hact, hmk, hnf]
  have hPnl : (openJb.map (·.leg.posPnl.toNat)).sum + (flatJb.map (·.leg.posPnl.toNat)).sum =
      (mktOf m).totalPosPnl.toNat := by
    rw [filter_partition_sum, ← hSumP]
    have hEq := hCreditCollapse (slotPosPnl mk) (fun j => slotPosPnl mk j.leg)
      (fun L h => by
        unfold slotPosPnl
        exact ite_eq_right h)
      (fun _ => rfl)
    refine Eq.trans ?_ hEq.symm
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    obtain ⟨_, _, _, hact, _, hmk, _⟩ := hAllInfo j hj
    simp [slotPosPnl, hact, hmk]
  refine ⟨openJb, flatJb, ⟨hDist, hRawL, hRawS, hLegs, hPnl, ?_, ?_, ?_⟩⟩
  · intro j hj
    obtain ⟨hjA, hnf⟩ := List.mem_filter.mp hj
    have hnf' : j.leg.side ≠ SIDE_FLAT := of_decide_eq_true hnf
    obtain ⟨hp, hilt, hfirst, hact, hmid, hmk, hwf⟩ := hAllInfo j hjA
    rcases hwf hact with ⟨_, hpos⟩ | ⟨hFlat, _⟩
    · exact ⟨hp, hilt, hfirst, hact, hmid, hmk, hnf', hpos⟩
    · exact absurd hFlat hnf'
  · intro j hj
    obtain ⟨hjA, hfl⟩ := List.mem_filter.mp hj
    have hfl' : j.leg.side = SIDE_FLAT := by
      unfold pOpen at hfl
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, not_not] at hfl
      exact hfl
    obtain ⟨hp, hilt, hfirst, hact, hmid, hmk, hwf⟩ := hAllInfo j hjA
    rcases hwf hact with ⟨hL | hS, _⟩ | ⟨_, hraw, hlk, hpos⟩
    · exact absurd (hfl'.symm.trans hL) (by decide)
    · exact absurd (hfl'.symm.trans hS) (by decide)
    · exact ⟨hp, hilt, hfirst, hact, hmid, hmk, hfl', hraw, hlk, hpos⟩
  · intro pk p hp idx hi hact hmk
    obtain ⟨_, hdm, _⟩ := hPfl pk p hp
    have hFound : findActiveSlotOnMkt mk p = some idx := by
      cases hF : findActiveSlotOnMkt mk p with
      | none =>
        have hF' : (List.range 8).find? (slotMatchesMkt mk p) = none := hF
        exact absurd (slotMatchesMkt_iff.mpr ⟨hact, hmk⟩) (List.find?_eq_none.mp hF' idx (List.mem_range.mpr hi))
      | some idx' =>
        obtain ⟨hi', hact', hmk', _, _, _⟩ := extract_slot_unique hdm (hbi pk p hp) hF
        have heq : idx' = idx :=
          hdm idx' idx hi' hi hact' hact (((hbi pk p hp idx' hi' hact').mp hmk').trans
            ((hbi pk p hp idx hi hact).mp hmk).symm)
        exact heq ▸ rfl
    have hInAll : (⟨pk, p, UInt64.ofNat idx⟩ : Jb) ∈ allJb :=
      List.mem_filterMap.mpr ⟨pk, pcov pk p hp, by simp [extractJb, hp.1, hp.2, hFound]⟩
    by_cases hnf : pOpen ⟨pk, p, UInt64.ofNat idx⟩ = true
    · exact Or.inl (List.mem_filter.mpr ⟨hInAll, hnf⟩)
    · exact Or.inr (List.mem_filter.mpr ⟨hInAll, by simp [hnf]⟩)

#print axioms extract_book_of_genesisBookInv

end Percolator.Verify.TypedMarketBookExtract

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookExtract."
