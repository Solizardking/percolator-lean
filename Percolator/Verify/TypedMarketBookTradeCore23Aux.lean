import Percolator.Verify.TypedMarketBookTradeCore23H

/-! Arithmetic delta helpers for `tradeCore` Modes 2 & 3 (`m23_book`). -/

namespace Percolator.Verify.TypedMarketBookTradeCore23Aux

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open TypedMarketBookBase TypedMarketBookTwoPfl TypedMarketBookTradeCore23H

theorem m23_deltaA {s s1 s1a s4a s5 s6 s' : SvmState} {m pL pS iL iS : Ptr} {mk : Pubkey}
    {rawXfer : UInt64} {targetSide : UInt8}
    (hL : svmPflActive s' pL mk + slotActive mk (Leg.read s1 (legPtrAt pL iL)) =
      svmPflActive s pL mk + slotActive mk (Leg.read s5 (legPtrAt pL iL)))
    (hS : svmPflActive s' pS mk + slotActive mk (Leg.read s1a (legPtrAt pS iS)) =
      svmPflActive s pS mk + slotActive mk (Leg.read s6 (legPtrAt pS iS)))
    (hM : (Market.read s' m).activeLegs.toNat +
      (if (Leg.read s4a (legPtrAt pL iL)).rawBasis = rawXfer then 1 else 0) =
      (Market.read s m).activeLegs.toNat +
      (if (Leg.read s1a (legPtrAt pS iS)).side = SIDE_FLAT then 1 else 0))
    (hTarget : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT)
    (hL5Act : (Leg.read s5 (legPtrAt pL iL)).active = (Leg.read s1 (legPtrAt pL iL)).active)
    (hL5Mkt : (Leg.read s5 (legPtrAt pL iL)).market = mk)
    (hActL1 : (Leg.read s1 (legPtrAt pL iL)).active ≠ 0) (hMktL1 : (Leg.read s1 (legPtrAt pL iL)).market = mk)
    (hSideL : (Leg.read s1 (legPtrAt pL iL)).side = targetSide)
    (hS6Act : (Leg.read s6 (legPtrAt pS iS)).active = (Leg.read s1a (legPtrAt pS iS)).active)
    (hS6Mkt : (Leg.read s6 (legPtrAt pS iS)).market = mk)
    (hS6Side : (Leg.read s6 (legPtrAt pS iS)).side = targetSide)
    (hAact : (Leg.read s1a (legPtrAt pS iS)).active ≠ 0) (hAmkt : (Leg.read s1a (legPtrAt pS iS)).market = mk)
    (hSideS : (Leg.read s1a (legPtrAt pS iS)).side = SIDE_FLAT ∨
      (Leg.read s1a (legPtrAt pS iS)).side = targetSide)
    (hDLside : (Leg.read s5 (legPtrAt pL iL)).side =
      if (Leg.read s4a (legPtrAt pL iL)).rawBasis = rawXfer then SIDE_FLAT else targetSide) :
    (Market.read s' m).activeLegs.toNat + svmPflActive s pL mk + svmPflActive s pS mk =
      (Market.read s m).activeLegs.toNat + svmPflActive s' pL mk + svmPflActive s' pS mk := by
  have hTneF : targetSide ≠ SIDE_FLAT := by
    rcases hTarget with h | h
    all_goals rw [h]
    all_goals decide
  simp only [slotActive, hL5Act, hL5Mkt, hActL1, hMktL1, hSideL, hS6Act, hS6Mkt, hS6Side, hAact, hAmkt,
    hDLside, hTneF, ne_eq, not_false_eq_true, and_self, true_and, ↓reduceIte] at hL hS
  by_cases heL : (Leg.read s4a (legPtrAt pL iL)).rawBasis = rawXfer
  · rcases hSideS with hsF | hsT
    · simp only [heL, hsF, not_true_eq_false, ↓reduceIte, Nat.add_zero] at hL hS hM
      omega
    · simp only [heL, hsT, hTneF, not_true_eq_false, not_false_eq_true, ↓reduceIte, Nat.add_zero] at hL hS hM
      omega
  · rcases hSideS with hsF | hsT
    · simp only [heL, hsF, hTneF, not_true_eq_false, not_false_eq_true, ↓reduceIte, Nat.add_zero] at hL hS hM
      omega
    · simp only [heL, hsT, hTneF, not_false_eq_true, ↓reduceIte, Nat.add_zero] at hL hS hM
      omega

theorem m23_deltaP {s s1 s1a s3 s4a s5 s5c s6 s' : SvmState} {m pL pS iL iS : Ptr} {mk : Pubkey}
    (hL : svmPflPosPnl s' pL mk + slotPosPnl mk (Leg.read s1 (legPtrAt pL iL)) =
      svmPflPosPnl s pL mk + slotPosPnl mk (Leg.read s5 (legPtrAt pL iL)))
    (hS : svmPflPosPnl s' pS mk + slotPosPnl mk (Leg.read s1a (legPtrAt pS iS)) =
      svmPflPosPnl s pS mk + slotPosPnl mk (Leg.read s6 (legPtrAt pS iS)))
    (hM : (Market.read s' m).totalPosPnl = (Market.read s3 m).totalPosPnl)
    (hPnlL : (Market.read s3 m).totalPosPnl.toNat + (Leg.read s1 (legPtrAt pL iL)).posPnl.toNat +
      (Leg.read s1a (legPtrAt pS iS)).posPnl.toNat =
      (Market.read s m).totalPosPnl.toNat + (Leg.read s4a (legPtrAt pL iL)).posPnl.toNat +
      (Leg.read s5c (legPtrAt pS iS)).posPnl.toNat)
    (hL5Act : (Leg.read s5 (legPtrAt pL iL)).active = (Leg.read s1 (legPtrAt pL iL)).active)
    (hL5Mkt : (Leg.read s5 (legPtrAt pL iL)).market = mk)
    (hActL1 : (Leg.read s1 (legPtrAt pL iL)).active ≠ 0) (hMktL1 : (Leg.read s1 (legPtrAt pL iL)).market = mk)
    (hS6Act : (Leg.read s6 (legPtrAt pS iS)).active = (Leg.read s1a (legPtrAt pS iS)).active)
    (hS6Mkt : (Leg.read s6 (legPtrAt pS iS)).market = mk)
    (hAact : (Leg.read s1a (legPtrAt pS iS)).active ≠ 0) (hAmkt : (Leg.read s1a (legPtrAt pS iS)).market = mk)
    (hDLpnl : (Leg.read s5 (legPtrAt pL iL)).posPnl = (Leg.read s4a (legPtrAt pL iL)).posPnl)
    (hCSpnl : (Leg.read s6 (legPtrAt pS iS)).posPnl = (Leg.read s5c (legPtrAt pS iS)).posPnl) :
    (Market.read s' m).totalPosPnl.toNat + svmPflPosPnl s pL mk + svmPflPosPnl s pS mk =
      (Market.read s m).totalPosPnl.toNat + svmPflPosPnl s' pL mk + svmPflPosPnl s' pS mk := by
  rw [hM]
  simp only [slotPosPnl, hL5Act, hL5Mkt, hActL1, hMktL1, hS6Act, hS6Mkt, hAact, hAmkt,
    hDLpnl, hCSpnl, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hL hS
  omega

theorem m23_sell_wf {s s1 s4a s5 s7 s' : SvmState} {pL iL : Ptr} {rawXfer mid : UInt64} {targetSide : UInt8}
    (hiL : iL.toNat < 8) (wp : SvmPflWf s pL)
    (hOthL : ∀ j : UInt64, j.toNat < 8 → j ≠ iL → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j))
    (hL0 : Leg.read s1 (legPtrAt pL iL) = Leg.read s (legPtrAt pL iL))
    (hL7 : Leg.read s7 (legPtrAt pL iL) = Leg.read s5 (legPtrAt pL iL))
    (hActL1 : (Leg.read s1 (legPtrAt pL iL)).active ≠ 0)
    (hMidL1 : (Leg.read s1 (legPtrAt pL iL)).marketId = mid)
    (hL5Mid : (Leg.read s5 (legPtrAt pL iL)).marketId = mid)
    (hTarget : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT)
    (hL4Side : (Leg.read s4a (legPtrAt pL iL)).side = targetSide)
    (hDLside : (Leg.read s5 (legPtrAt pL iL)).side =
      if (Leg.read s4a (legPtrAt pL iL)).rawBasis = rawXfer then SIDE_FLAT
      else (Leg.read s4a (legPtrAt pL iL)).side)
    (hDLraw : (Leg.read s5 (legPtrAt pL iL)).rawBasis.toNat + rawXfer.toNat =
      (Leg.read s4a (legPtrAt pL iL)).rawBasis.toNat)
    (hDLlock : (Leg.read s4a (legPtrAt pL iL)).rawBasis = rawXfer →
      (Leg.read s5 (legPtrAt pL iL)).lockedMm = 0)
    (hFLc : Leg.read s' (legPtrAt pL iL) = Leg.read s7 (legPtrAt pL iL) ∨
      Leg.read s' (legPtrAt pL iL) = TypedSimpleSpecs.zeroLeg ∧
        (Leg.read s7 (legPtrAt pL iL)).side = SIDE_FLAT ∧
        (Leg.read s7 (legPtrAt pL iL)).rawBasis = 0 ∧ (Leg.read s7 (legPtrAt pL iL)).posPnl = 0 ∧
        (Leg.read s7 (legPtrAt pL iL)).lockedMm = 0)
    (hFLwf : HalfLegWf (Leg.read s7 (legPtrAt pL iL)) → LegWf (Leg.read s' (legPtrAt pL iL))) :
    SvmPflWf s' pL := by
  have hHalfL : HalfLegWf (Leg.read s7 (legPtrAt pL iL)) := fun _ => by
    rw [hL7]
    by_cases he : (Leg.read s4a (legPtrAt pL iL)).rawBasis = rawXfer
    · exact Or.inr ⟨by rw [hDLside, ite_eq_left he], UInt64.toNat_inj.mp (by
        rw [he] at hDLraw
        have h0 : (0 : UInt64).toNat = 0 := rfl
        omega), hDLlock he⟩
    · exact Or.inl ⟨(by rw [hDLside, ite_eq_right he, hL4Side] :
          (Leg.read s5 (legPtrAt pL iL)).side = targetSide) ▸ hTarget, by
        have hne : (Leg.read s4a (legPtrAt pL iL)).rawBasis.toNat ≠ rawXfer.toNat := fun hn =>
          he (UInt64.toNat_inj.mp hn)
        omega⟩
  refine svmPflWf_single_slot hiL wp hOthL (hFLwf hHalfL) ?_
  rcases hFLc with heq | ⟨hz, _⟩
  · exact Or.inr (Or.inl ⟨hL0 ▸ hActL1, by rw [heq, hL7, hL5Mid, ← hL0, hMidL1]⟩)
  · exact Or.inl (by
      rw [hz]
      rfl)

theorem m23_buy_wf {s1a s5c s6 s' : SvmState} {pS iS : Ptr} {rawXfer mid : UInt64} {targetSide : UInt8}
    (hOthS1a : ∀ j : UInt64, j.toNat < 8 → j ≠ iS → Leg.read s' (legPtrAt pS j) = Leg.read s1a (legPtrAt pS j))
    (hS' : Leg.read s' (legPtrAt pS iS) = Leg.read s6 (legPtrAt pS iS))
    (hAact : (Leg.read s1a (legPtrAt pS iS)).active ≠ 0)
    (hAmid : (Leg.read s1a (legPtrAt pS iS)).marketId = mid)
    (hS6Mid : (Leg.read s6 (legPtrAt pS iS)).marketId = mid)
    (hS6Side : (Leg.read s6 (legPtrAt pS iS)).side = targetSide)
    (hTarget : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT)
    (hXferPos : 0 < rawXfer.toNat)
    (hCSraw : (Leg.read s6 (legPtrAt pS iS)).rawBasis.toNat =
      (Leg.read s5c (legPtrAt pS iS)).rawBasis.toNat + rawXfer.toNat)
    (hWfOth : ∀ j : UInt64, j.toNat < 8 → j ≠ iS → LegWf (Leg.read s1a (legPtrAt pS j)))
    (hWfDist : ∀ a b : UInt64, a.toNat < 8 → b.toNat < 8 →
      (Leg.read s1a (legPtrAt pS a)).active ≠ 0 → (Leg.read s1a (legPtrAt pS b)).active ≠ 0 →
      (Leg.read s1a (legPtrAt pS a)).marketId = (Leg.read s1a (legPtrAt pS b)).marketId → a = b) :
    SvmPflWf s' pS := by
  refine ⟨fun j hj => ?_, fun a b ha hb hAa hAb hMeq => ?_⟩
  · by_cases he : j = iS
    · subst j
      intro _
      rw [hS']
      exact Or.inl ⟨hS6Side ▸ hTarget, by
        rw [hCSraw]
        omega⟩
    · rw [hOthS1a j hj he]
      exact hWfOth j hj he
  · have hA (k : UInt64) (hk : k.toNat < 8) (hAk : (Leg.read s' (legPtrAt pS k)).active ≠ 0) :
        (Leg.read s1a (legPtrAt pS k)).active ≠ 0 ∧
        (Leg.read s1a (legPtrAt pS k)).marketId = (Leg.read s' (legPtrAt pS k)).marketId := by
      by_cases he : k = iS
      · subst k
        exact ⟨hAact, by rw [hS', hS6Mid, hAmid]⟩
      · rw [hOthS1a k hk he] at hAk ⊢
        exact ⟨hAk, rfl⟩
    have h1 := hA a ha hAa
    have h2 := hA b hb hAb
    exact hWfDist a b ha hb h1.1 h2.1 (h1.2.trans (hMeq.trans h2.2.symm))

theorem m23_other_mkts {s s1 s5 s7 s' : SvmState} {pL iL : Ptr} {mk mk' : Pubkey}
    (hiL : iL.toNat < 8) (hne : mk' ≠ mk)
    (hOthL : ∀ j : UInt64, j.toNat < 8 → j ≠ iL → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j))
    (hL0 : Leg.read s1 (legPtrAt pL iL) = Leg.read s (legPtrAt pL iL))
    (hL7 : Leg.read s7 (legPtrAt pL iL) = Leg.read s5 (legPtrAt pL iL))
    (hL5Mkt : (Leg.read s5 (legPtrAt pL iL)).market = mk)
    (hMktL1 : (Leg.read s1 (legPtrAt pL iL)).market = mk)
    (hFLc : Leg.read s' (legPtrAt pL iL) = Leg.read s7 (legPtrAt pL iL) ∨
      Leg.read s' (legPtrAt pL iL) = TypedSimpleSpecs.zeroLeg ∧
        (Leg.read s7 (legPtrAt pL iL)).side = SIDE_FLAT ∧
        (Leg.read s7 (legPtrAt pL iL)).rawBasis = 0 ∧ (Leg.read s7 (legPtrAt pL iL)).posPnl = 0 ∧
        (Leg.read s7 (legPtrAt pL iL)).lockedMm = 0) :
    svmPflLong s' pL mk' = svmPflLong s pL mk' ∧ svmPflShort s' pL mk' = svmPflShort s pL mk' ∧
    svmPflActive s' pL mk' = svmPflActive s pL mk' ∧ svmPflPosPnl s' pL mk' = svmPflPosPnl s pL mk' := by
  have h1 := svmPfl_single_slot (mk := mk') hiL hOthL
  have hF' := TypedMarketBookKernels3.slot_contributions_free (mk := mk') hFLc
  rw [hF'.1, hF'.2.1, hF'.2.2.1, hF'.2.2.2, hL7, ← hL0] at h1
  simp only [slotLong, slotShort, slotActive, slotPosPnl, hL5Mkt, hMktL1, Ne.symm hne,
    and_false, false_and, ↓reduceIte, Nat.add_zero] at h1
  exact h1

theorem m23_other_buy {s s1a s6 s' : SvmState} {pS iS : Ptr} {mk mk' : Pubkey}
    (hiS : iS.toNat < 8) (hne : mk' ≠ mk)
    (hOthS1a : ∀ j : UInt64, j.toNat < 8 → j ≠ iS → Leg.read s' (legPtrAt pS j) = Leg.read s1a (legPtrAt pS j))
    (hS' : Leg.read s' (legPtrAt pS iS) = Leg.read s6 (legPtrAt pS iS))
    (hS1a0 : svmPflLong s1a pS mk' = svmPflLong s pS mk' ∧ svmPflShort s1a pS mk' = svmPflShort s pS mk' ∧
      svmPflActive s1a pS mk' = svmPflActive s pS mk' ∧ svmPflPosPnl s1a pS mk' = svmPflPosPnl s pS mk')
    (hS6Mkt : (Leg.read s6 (legPtrAt pS iS)).market = mk)
    (hAmkt : (Leg.read s1a (legPtrAt pS iS)).market = mk) :
    svmPflLong s' pS mk' = svmPflLong s pS mk' ∧ svmPflShort s' pS mk' = svmPflShort s pS mk' ∧
    svmPflActive s' pS mk' = svmPflActive s pS mk' ∧ svmPflPosPnl s' pS mk' = svmPflPosPnl s pS mk' := by
  have h1 := svmPfl_single_slot (mk := mk') hiS hOthS1a
  rw [hS', hS1a0.1, hS1a0.2.1, hS1a0.2.2.1, hS1a0.2.2.2] at h1
  simp only [slotLong, slotShort, slotActive, slotPosPnl, hS6Mkt, hAmkt, Ne.symm hne,
    and_false, false_and, ↓reduceIte, Nat.add_zero] at h1
  exact h1

theorem m23_mode_flags {m : UInt8} (hm : m = 2 ∨ m = 3) :
    (m == 0) = false ∧ (m == 1) = false ∧ ((m == 2) || (m == 3)) = true := by
  rcases hm with rfl | rfl
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem m23_status_ne_res {st : UInt8} (hStOk : ((st == STATUS_ACTIVE) || (st == STATUS_WINDDOWN)) = true) :
    st ≠ STATUS_RESOLVED := by
  have hOr : st = STATUS_ACTIVE ∨ st = STATUS_WINDDOWN := by
    simpa only [Bool.or_eq_true, beq_iff_eq] using hStOk
  rcases hOr with rfl | rfl
  · decide
  · decide

theorem m23_side_buy_or {sBuy targetSide : UInt8}
    (hSBuyOk : ((sBuy == SIDE_FLAT) || (sBuy == targetSide)) = true) :
    sBuy = SIDE_FLAT ∨ sBuy = targetSide := by
  simpa only [Bool.or_eq_true, beq_iff_eq] using hSBuyOk

theorem m23_s1a0 {s s1 s1a : SvmState} {pS : Ptr} {mk' : Pubkey}
    (hAsum : svmPflLong s1a pS mk' = svmPflLong s1 pS mk' ∧ svmPflShort s1a pS mk' = svmPflShort s1 pS mk' ∧
      svmPflActive s1a pS mk' = svmPflActive s1 pS mk' ∧ svmPflPosPnl s1a pS mk' = svmPflPosPnl s1 pS mk')
    (hLegs : ∀ j : UInt64, j.toNat < 8 → Leg.read s1 (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) :
    svmPflLong s1a pS mk' = svmPflLong s pS mk' ∧ svmPflShort s1a pS mk' = svmPflShort s pS mk' ∧
    svmPflActive s1a pS mk' = svmPflActive s pS mk' ∧ svmPflPosPnl s1a pS mk' = svmPflPosPnl s pS mk' := by
  have hc (f : Leg → Nat) : svmSlotSum f s1 pS = svmSlotSum f s pS := by
    unfold svmSlotSum
    rw [hLegs 0 (by decide), hLegs 1 (by decide), hLegs 2 (by decide), hLegs 3 (by decide),
      hLegs 4 (by decide), hLegs 5 (by decide), hLegs 6 (by decide), hLegs 7 (by decide)]
  exact ⟨hAsum.1.trans (hc _), hAsum.2.1.trans (hc _), hAsum.2.2.1.trans (hc _), hAsum.2.2.2.trans (hc _)⟩

end Percolator.Verify.TypedMarketBookTradeCore23Aux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTradeCore23Aux."
