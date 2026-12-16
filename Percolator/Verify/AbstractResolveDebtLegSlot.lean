import Percolator.Verify.AbstractExactCoreSpecLegSlot
import Percolator.Verify.AbstractResolveDebtLegOps
import LeanSVM.Verify.Hygiene
/-!
# Leg-slot allocation and release in the debt ledger (Issues #158, #171)

`findOrAllocLegSlot` and `freeLegIfEmpty` only ever add or drop a flat slot, so every per-market
`sideRaw` and unrealized sum is unchanged. Everything here is derived from the exact Core specs in
`AbstractExactCoreSpecLegSlot` plus list algebra over the eight slots, with no kernel stepping.
-/
namespace Percolator.Verify.AbstractResolveDebtLegSlot
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt AbstractResolveDebtBase
open AbstractResolveDebtLegOps AbstractExactCoreSpecLegSlot

/-- A slot that is inactive or flat contributes nothing to `sideRaw` or `sideUnreal`. -/
theorem optSlot_flat (mk : Pubkey) {l : Leg} (hl : l.active = 0 ∨ l.side = SIDE_FLAT) (ls : List Leg)
    (sd : UInt8) (k : Nat) (hsd : sd = SIDE_LONG ∨ sd = SIDE_SHORT) :
    sideRaw sd (optSlotLeg mk l ++ ls) = sideRaw sd ls ∧
    sideUnreal sd k (optSlotLeg mk l ++ ls) = sideUnreal sd k ls := by
  unfold optSlotLeg
  split
  · rename_i hC
    have hAct : l.active ≠ 0 := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hC
      exact hC.1
    have hF : l.side = SIDE_FLAT := hl.resolve_left hAct
    simp only [List.singleton_append]
    exact ⟨sideRaw_cons_zero sd _ _ (Or.inl hF) hsd, sideUnreal_cons_zero sd k _ _ (Or.inl hF) hsd⟩
  · exact ⟨rfl, rfl⟩

/-- Rewriting one slot between inactive-or-flat records keeps all four per-market leg sums. -/
theorem slot_sums_of_flat {p : Ptr} {i : UInt64} (hi : i.toNat < 8) {s t : SvmState}
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j))
    (hS : (Leg.read s (legPtrAt p i)).active = 0 ∨ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT)
    (hT : (Leg.read t (legPtrAt p i)).active = 0 ∨ (Leg.read t (legPtrAt p i)).side = SIDE_FLAT)
    (mk : Pubkey) (M : Market) :
    sideRaw SIDE_LONG (svmPflLegs mk t p) = sideRaw SIDE_LONG (svmPflLegs mk s p) ∧
    sideRaw SIDE_SHORT (svmPflLegs mk t p) = sideRaw SIDE_SHORT (svmPflLegs mk s p) ∧
    unrealLong M (svmPflLegs mk t p) = unrealLong M (svmPflLegs mk s p) ∧
    unrealShort M (svmPflLegs mk t p) = unrealShort M (svmPflLegs mk s p) := by
  have hOf : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
  have hP1 := svmPflLegs_perm_split (mk := mk) (s := s) (p := p) hi
  have hP2 := svmPflLegs_perm_split (mk := mk) (s := t) (p := p) hi
  rw [hOf] at hP1 hP2
  rw [svmOtherLegs_eq hi hOth] at hP2
  have eS := optSlot_flat mk hS (svmOtherLegs mk s p i.toNat)
  have eT := optSlot_flat mk hT (svmOtherLegs mk s p i.toNat)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sideRaw_perm hP2, sideRaw_perm hP1, (eT SIDE_LONG 0 (Or.inl rfl)).1, (eS SIDE_LONG 0 (Or.inl rfl)).1]
  · rw [sideRaw_perm hP2, sideRaw_perm hP1, (eT SIDE_SHORT 0 (Or.inr rfl)).1,
      (eS SIDE_SHORT 0 (Or.inr rfl)).1]
  · unfold unrealLong
    rw [sideUnreal_perm hP2, sideUnreal_perm hP1, (eT SIDE_LONG _ (Or.inl rfl)).2,
      (eS SIDE_LONG _ (Or.inl rfl)).2]
  · unfold unrealShort
    rw [sideUnreal_perm hP2, sideUnreal_perm hP1, (eT SIDE_SHORT _ (Or.inr rfl)).2,
      (eS SIDE_SHORT _ (Or.inr rfl)).2]

/-- The first-match scan result is exactly `findLegIdx` on the account bytes. -/
theorem findLegIdx_of_first {p : Ptr} {mid idx : UInt64} {s : SvmState} {pA : ChainAcct}
    (hFirst : FirstRes (LegMatch s p mid) 0 idx) (hi : idx.toNat < 8)
    (hRead : ∀ j < 8, Leg.read s (legPtrAt p (UInt64.ofNat j)) = legOf pA j) :
    findLegIdx pA mid = some idx.toNat := by
  rcases hFirst with ⟨_, _, hHit, hPrev⟩ | ⟨hMax, _⟩
  · unfold findLegIdx
    rw [List.find?_eq_some_iff_append]
    refine ⟨?_, List.range idx.toNat, (List.range (8 - idx.toNat - 1)).map (idx.toNat + 1 + ·), ?_, ?_⟩
    · have hE := hRead idx.toNat hi
      have hOf : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
      rw [hOf] at hE
      rw [← hE]
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact hHit
    · have h8 : MAX_LEGS.toNat = 8 := rfl
      rw [h8]
      apply List.ext_getElem
      · simp
        omega
      · intro n h1 h2
        simp only [List.getElem_range]
        by_cases hlt : n < idx.toNat
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_range]
        · have hge : (List.range idx.toNat).length ≤ n := by
            simp
            omega
          rw [List.getElem_append_right hge]
          simp only [List.length_range]
          by_cases heq : n = idx.toNat
          · simp [heq]
          · obtain ⟨k, hk⟩ : ∃ k, n - idx.toNat = k + 1 := ⟨n - idx.toNat - 1, by omega⟩
            simp only [hk, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
            omega
    · intro j hj
      have hjLt : j < idx.toNat := List.mem_range.mp hj
      have hj8 : j < 8 := Nat.lt_trans hjLt hi
      have hJNat : (UInt64.ofNat j).toNat = j := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hNo := hPrev (UInt64.ofNat j) (by simp) (by omega)
      rw [← hRead j hj8, Bool.not_eq_true', Bool.eq_false_iff]
      intro hT
      have hM : (Leg.read s (legPtrAt p (UInt64.ofNat j))).active ≠ 0 ∧
          (Leg.read s (legPtrAt p (UInt64.ofNat j))).marketId = mid := by
        simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using hT
      exact hNo hM
  · subst hMax
    exact absurd hi (by decide)

/-- With no matching slot, `findLegIdx` on the account bytes is `none`. -/
theorem findLegIdx_of_none {p : Ptr} {mid : UInt64} {s : SvmState} {pA : ChainAcct}
    (hMiss : ∀ j : UInt64, j.toNat < 8 → ¬ LegMatch s p mid j)
    (hRead : ∀ j < 8, Leg.read s (legPtrAt p (UInt64.ofNat j)) = legOf pA j) :
    findLegIdx pA mid = none := by
  unfold findLegIdx
  apply List.find?_eq_none.mpr
  intro j hj
  have hj8 : j < 8 := List.mem_range.mp hj
  have hT : (UInt64.ofNat j).toNat = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hM := hMiss (UInt64.ofNat j) (hT.symm ▸ hj8)
  rw [← hRead j hj8]
  intro hBoth
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hBoth
  exact hM ⟨hBoth.1, hBoth.2⟩

/-- `refreshSatExcess` reads only the two side indices of the market. -/
theorem refreshSatExcess_of_k_eq {M1 M2 : Market} {L : Leg}
    (hL : M1.kLong = M2.kLong) (hS : M1.kShort = M2.kShort) :
    refreshSatExcess M1 L = refreshSatExcess M2 L := by
  unfold refreshSatExcess TypedChainComposition.kSideOf
  rw [hL, hS]

/-- A flat leg has no saturation excess. -/
theorem refreshSatExcess_of_flat {M : Market} {L : Leg} (hF : L.side = SIDE_FLAT) :
    refreshSatExcess M L = 0 := by
  unfold refreshSatExcess
  simp [hF]

/-- `findOrAllocLegSlot` either reuses an existing slot (unchanged) or allocates a flat zero-raw leg. -/
theorem findOrAllocLegSlot_debt {d m p mktKey : Ptr} (pf : PFrame d m p)
    (hK : spansDisjoint mktKey 32 p PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64)
    {mid idx : UInt64} {s t : SvmState} (h : findOrAllocLegSlot p mktKey mid s = .ok idx t) :
    idx.toNat < 8 ∧ Market.read t m = Market.read s m ∧
    (Leg.read t (legPtrAt p idx)).active ≠ 0 ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ idx → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    (t = s ∨ ((Leg.read s (legPtrAt p idx)).active = 0 ∧
      (Leg.read t (legPtrAt p idx)).active = 1 ∧
      (Leg.read t (legPtrAt p idx)).market = readPubkey s mktKey ∧
      (Leg.read t (legPtrAt p idx)).marketId = mid ∧
      (Leg.read t (legPtrAt p idx)).side = SIDE_FLAT ∧
      (Leg.read t (legPtrAt p idx)).rawBasis = 0)) ∧
    ∀ mk M,
      sideRaw SIDE_LONG (svmPflLegs mk t p) = sideRaw SIDE_LONG (svmPflLegs mk s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk t p) = sideRaw SIDE_SHORT (svmPflLegs mk s p) ∧
      unrealLong M (svmPflLegs mk t p) = unrealLong M (svmPflLegs mk s p) ∧
      unrealShort M (svmPflLegs mk t p) = unrealShort M (svmPflLegs mk s p) := by
  obtain ⟨hi, hCase, hOth, _, _, hMkt, _⟩ := findOrAllocLegSlot_exact pf hK hKnw h
  rcases hCase with ⟨rfl, hFirst, _⟩ | ⟨_, hEmpty, hRd⟩
  · rcases hFirst with ⟨_, _, hHit, _⟩ | ⟨hMax, _⟩
    · exact ⟨hi, rfl, hHit.1, fun _ _ _ => rfl, Or.inl rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact absurd (hMax ▸ hi) (by decide)
  · have hOld : (Leg.read s (legPtrAt p idx)).active = 0 := by
      rcases hEmpty with ⟨_, _, hE, _⟩ | ⟨hMax, _⟩
      · exact hE
      · exact absurd (hMax ▸ hi) (by decide)
    have hSide : (Leg.read t (legPtrAt p idx)).side = SIDE_FLAT := congrArg Leg.side hRd
    have hAct : (Leg.read t (legPtrAt p idx)).active = 1 := congrArg Leg.active hRd
    exact ⟨hi, hMkt, hAct ▸ (by decide), hOth,
      Or.inr ⟨hOld, hAct, congrArg Leg.market hRd, congrArg Leg.marketId hRd, hSide,
        congrArg Leg.rawBasis hRd⟩,
      slot_sums_of_flat hi hOth (Or.inl hOld) (Or.inr hSide)⟩

/-- `findOrAllocLegSlot` always returns a slot on `readPubkey s mktKey` whose `refreshSatExcess`
    matches the deterministic pre-tx `slotSatExcess`. -/
theorem findOrAllocLegSlot_satExcess {d m p mktKey : Ptr} (pf : PFrame d m p)
    (hK : spansDisjoint mktKey 32 p PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64)
    {mid idx : UInt64} {s t : SvmState} {mA pA : ChainAcct} {M : Market}
    (hLegs : ∀ j < 8, Leg.read s (legPtrAt p (UInt64.ofNat j)) = legOf pA j)
    (hMid : mid = (mktOf mA).marketId)
    (hKL : M.kLong = (mktOf mA).kLong) (hKS : M.kShort = (mktOf mA).kShort)
    (h : findOrAllocLegSlot p mktKey mid s = .ok idx t) :
    (Leg.read t (legPtrAt p idx)).market = readPubkey s mktKey ∧
    refreshSatExcess M (Leg.read t (legPtrAt p idx)) =
      slotSatExcess (readPubkey s mktKey) mA pA := by
  obtain ⟨hi, hCase, _⟩ := findOrAllocLegSlot_exact pf hK hKnw h
  unfold slotSatExcess
  rcases hCase with ⟨rfl, hFirst, hMk⟩ | ⟨hMiss, _, hRd⟩
  · have hLegEq : Leg.read t (legPtrAt p idx) = legOf pA idx.toNat := by
      simpa only [UInt64.ofNat_toNat] using hLegs idx.toNat hi
    rw [← hMid, findLegIdx_of_first hFirst hi hLegs]
    dsimp only
    rw [← hLegEq, hMk]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨trivial, refreshSatExcess_of_k_eq hKL hKS⟩
  · rw [← hMid, findLegIdx_of_none hMiss hLegs]
    exact ⟨congrArg Leg.market hRd, refreshSatExcess_of_flat (congrArg Leg.side hRd)⟩

/-- `freeLegIfEmpty` leaves market, other legs, `sideRaw`, and `unreal` invariant for every market
    (the `freeLegIfEmpty_debt` statement, derived from `freeLegIfEmpty_exact`). -/
theorem freeLegIfEmpty_debt_exact {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s t : SvmState} (h : freeLegIfEmpty p i s = .ok () t) :
    Market.read t m = Market.read s m ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    (Leg.read t (legPtrAt p i) = Leg.read s (legPtrAt p i) ∨
      (Leg.read t (legPtrAt p i) = zeroLeg ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
        (Leg.read s (legPtrAt p i)).rawBasis = 0)) ∧
    ∀ mk M,
      sideRaw SIDE_LONG (svmPflLegs mk t p) = sideRaw SIDE_LONG (svmPflLegs mk s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk t p) = sideRaw SIDE_SHORT (svmPflLegs mk s p) ∧
      unrealLong M (svmPflLegs mk t p) = unrealLong M (svmPflLegs mk s p) ∧
      unrealShort M (svmPflLegs mk t p) = unrealShort M (svmPflLegs mk s p) := by
  obtain ⟨hRd, hKeep, hOth, _, _, hMkt, _⟩ := freeLegIfEmpty_exact pf hi h
  by_cases hC : releasable (Leg.read s (legPtrAt p i))
  · have hZ : Leg.read t (legPtrAt p i) = zeroLeg := hRd.trans (ite_eq_left hC)
    exact ⟨hMkt, hOth, Or.inr ⟨hZ, hC.2.1, hC.2.2.1⟩,
      slot_sums_of_flat hi hOth (Or.inr hC.2.1) (Or.inl (congrArg Leg.active hZ))⟩
  · have hEq := hKeep hC
    subst hEq
    exact ⟨rfl, fun _ _ _ => rfl, Or.inl rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

end Percolator.Verify.AbstractResolveDebtLegSlot

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtLegSlot."
