import Percolator.Verify.TypedMarketBookTradeCoreOpen

/-! Arithmetic delta helpers for `tradeCore` Mode 0 (`open_book`). -/

namespace Percolator.Verify.TypedMarketBookTradeCore0Aux

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open TypedMarketBookBase TypedMarketBookTwoPfl

theorem open_deltaL {s s2 s3 s5 s7 s' : SvmState} {m pL pS iL iS : Ptr} {mk : Pubkey}
    {sL sS rawL : UInt64} {sL8 sS8 : UInt8}
    (hL : svmPflLong s' pL mk + slotLong mk (Leg.read s2 (legPtrAt pL iL)) =
      svmPflLong s2 pL mk + slotLong mk (Leg.read s' (legPtrAt pL iL)))
    (hS : svmPflLong s' pS mk + slotLong mk (Leg.read s3 (legPtrAt pS iS)) =
      svmPflLong s3 pS mk + slotLong mk (Leg.read s' (legPtrAt pS iS)))
    (hL00 : svmPflLong s2 pL mk = svmPflLong s pL mk)
    (hS00 : svmPflLong s3 pS mk = svmPflLong s pS mk)
    (hM : (Market.read s' m).rawBasisLong.toNat = (Market.read s m).rawBasisLong.toNat + rawL.toNat)
    (hR0 : (Leg.read s2 (legPtrAt pL iL)).side = SIDE_FLAT → (Leg.read s2 (legPtrAt pL iL)).rawBasis = 0)
    (hLAct' : (Leg.read s' (legPtrAt pL iL)).active ≠ 0) (hLMkt : (Leg.read s' (legPtrAt pL iL)).market = mk)
    (hLSide : (Leg.read s' (legPtrAt pL iL)).side = SIDE_LONG)
    (hLRaw : (Leg.read s' (legPtrAt pL iL)).rawBasis.toNat =
      (Leg.read s7 (legPtrAt pL iL)).rawBasis.toNat + rawL.toNat)
    (hSL_s' : Leg.read s7 (legPtrAt pL iL) = Leg.read s5 (legPtrAt pL iL))
    (hRawL2 : (Leg.read s5 (legPtrAt pL iL)).rawBasis = (Leg.read s2 (legPtrAt pL iL)).rawBasis)
    (hActL2 : (Leg.read s2 (legPtrAt pL iL)).active ≠ 0) (hMktL2 : (Leg.read s2 (legPtrAt pL iL)).market = mk)
    (hSideL2 : (Leg.read s2 (legPtrAt pL iL)).side = sL8)
    (hSAct' : (Leg.read s' (legPtrAt pS iS)).active ≠ 0) (hSMkt : (Leg.read s' (legPtrAt pS iS)).market = mk)
    (hSSide : (Leg.read s' (legPtrAt pS iS)).side = SIDE_SHORT)
    (hActS3 : (Leg.read s3 (legPtrAt pS iS)).active ≠ 0) (hMktS3 : (Leg.read s3 (legPtrAt pS iS)).market = mk)
    (hSideS3 : (Leg.read s3 (legPtrAt pS iS)).side = sS8)
    (hSideLOr : sL8 = SIDE_FLAT ∨ sL8 = SIDE_LONG) (hSideSOr : sS8 = SIDE_FLAT ∨ sS8 = SIDE_SHORT) :
    (Market.read s' m).rawBasisLong.toNat + svmPflLong s pL mk + svmPflLong s pS mk =
      (Market.read s m).rawBasisLong.toNat + svmPflLong s' pL mk + svmPflLong s' pS mk := by
  have _ := sL
  have _ := sS
  have hneFL : SIDE_FLAT ≠ SIDE_LONG := by decide
  have hneSL : SIDE_SHORT ≠ SIDE_LONG := by decide
  rw [hM, ← hL00, ← hS00]
  simp only [slotLong, hLAct', hLMkt, hLSide, hLRaw, hSL_s', hRawL2, hActL2, hMktL2, hSideL2,
    hSAct', hSMkt, hSSide, hActS3, hMktS3, hSideS3, hneSL,
    ne_eq, not_false_eq_true, and_self, true_and, and_false, ↓reduceIte, Nat.add_zero] at hL hS
  rcases hSideLOr with hFL | hLL
  · have h0 := hR0 (hSideL2.trans hFL)
    simp only [hFL, hneFL, h0, UInt64.toNat_zero, ↓reduceIte, Nat.add_zero, Nat.zero_add] at hL
    rcases hSideSOr with hFS | hSS
    · simp only [hFS, hneFL, ↓reduceIte, Nat.add_zero] at hS
      omega
    · simp only [hSS, hneSL, ↓reduceIte, Nat.add_zero] at hS
      omega
  · simp only [hLL, ↓reduceIte] at hL
    rcases hSideSOr with hFS | hSS
    · simp only [hFS, hneFL, ↓reduceIte, Nat.add_zero] at hS
      omega
    · simp only [hSS, hneSL, ↓reduceIte, Nat.add_zero] at hS
      omega

theorem open_deltaS {s s2 s3 s5 s7 s' : SvmState} {m pL pS iL iS : Ptr} {mk : Pubkey}
    {rawS : UInt64} {sL8 sS8 : UInt8}
    (hL : svmPflShort s' pL mk + slotShort mk (Leg.read s2 (legPtrAt pL iL)) =
      svmPflShort s2 pL mk + slotShort mk (Leg.read s' (legPtrAt pL iL)))
    (hS : svmPflShort s' pS mk + slotShort mk (Leg.read s3 (legPtrAt pS iS)) =
      svmPflShort s3 pS mk + slotShort mk (Leg.read s' (legPtrAt pS iS)))
    (hL00 : svmPflShort s2 pL mk = svmPflShort s pL mk)
    (hS00 : svmPflShort s3 pS mk = svmPflShort s pS mk)
    (hM : (Market.read s' m).rawBasisShort.toNat = (Market.read s m).rawBasisShort.toNat + rawS.toNat)
    (hR0 : (Leg.read s3 (legPtrAt pS iS)).side = SIDE_FLAT → (Leg.read s3 (legPtrAt pS iS)).rawBasis = 0)
    (hLAct' : (Leg.read s' (legPtrAt pL iL)).active ≠ 0) (hLMkt : (Leg.read s' (legPtrAt pL iL)).market = mk)
    (hLSide : (Leg.read s' (legPtrAt pL iL)).side = SIDE_LONG)
    (hActL2 : (Leg.read s2 (legPtrAt pL iL)).active ≠ 0) (hMktL2 : (Leg.read s2 (legPtrAt pL iL)).market = mk)
    (hSideL2 : (Leg.read s2 (legPtrAt pL iL)).side = sL8)
    (hSAct' : (Leg.read s' (legPtrAt pS iS)).active ≠ 0) (hSMkt : (Leg.read s' (legPtrAt pS iS)).market = mk)
    (hSSide : (Leg.read s' (legPtrAt pS iS)).side = SIDE_SHORT)
    (hSRaw : (Leg.read s' (legPtrAt pS iS)).rawBasis.toNat =
      (Leg.read s7 (legPtrAt pS iS)).rawBasis.toNat + rawS.toNat)
    (hSS_s' : Leg.read s7 (legPtrAt pS iS) = Leg.read s5 (legPtrAt pS iS))
    (hRawS3 : (Leg.read s5 (legPtrAt pS iS)).rawBasis = (Leg.read s3 (legPtrAt pS iS)).rawBasis)
    (hActS3 : (Leg.read s3 (legPtrAt pS iS)).active ≠ 0) (hMktS3 : (Leg.read s3 (legPtrAt pS iS)).market = mk)
    (hSideS3 : (Leg.read s3 (legPtrAt pS iS)).side = sS8)
    (hSideLOr : sL8 = SIDE_FLAT ∨ sL8 = SIDE_LONG) (hSideSOr : sS8 = SIDE_FLAT ∨ sS8 = SIDE_SHORT) :
    (Market.read s' m).rawBasisShort.toNat + svmPflShort s pL mk + svmPflShort s pS mk =
      (Market.read s m).rawBasisShort.toNat + svmPflShort s' pL mk + svmPflShort s' pS mk := by
  have hneFS : SIDE_FLAT ≠ SIDE_SHORT := by decide
  have hneLS : SIDE_LONG ≠ SIDE_SHORT := by decide
  rw [hM, ← hL00, ← hS00]
  simp only [slotShort, hLAct', hLMkt, hLSide, hActL2, hMktL2, hSideL2,
    hSAct', hSMkt, hSSide, hSRaw, hSS_s', hRawS3, hActS3, hMktS3, hSideS3, hneLS,
    ne_eq, not_false_eq_true, and_self, true_and, and_false, ↓reduceIte, Nat.add_zero] at hL hS
  rcases hSideSOr with hFS | hSS
  · have h0 := hR0 (hSideS3.trans hFS)
    simp only [hFS, hneFS, h0, UInt64.toNat_zero, ↓reduceIte, Nat.add_zero, Nat.zero_add] at hS
    rcases hSideLOr with hFL | hLL
    · simp only [hFL, hneFS, ↓reduceIte, Nat.add_zero] at hL
      omega
    · simp only [hLL, hneLS, ↓reduceIte, Nat.add_zero] at hL
      omega
  · simp only [hSS, ↓reduceIte] at hS
    rcases hSideLOr with hFL | hLL
    · simp only [hFL, hneFS, ↓reduceIte, Nat.add_zero] at hL
      omega
    · simp only [hLL, hneLS, ↓reduceIte, Nat.add_zero] at hL
      omega

theorem open_deltaA {s s2 s3 s' : SvmState} {m pL pS iL iS : Ptr} {mk : Pubkey} {sL8 sS8 : UInt8}
    (hL : svmPflActive s' pL mk + slotActive mk (Leg.read s2 (legPtrAt pL iL)) =
      svmPflActive s2 pL mk + slotActive mk (Leg.read s' (legPtrAt pL iL)))
    (hS : svmPflActive s' pS mk + slotActive mk (Leg.read s3 (legPtrAt pS iS)) =
      svmPflActive s3 pS mk + slotActive mk (Leg.read s' (legPtrAt pS iS)))
    (hL00 : svmPflActive s2 pL mk = svmPflActive s pL mk)
    (hS00 : svmPflActive s3 pS mk = svmPflActive s pS mk)
    (hM : (Market.read s' m).activeLegs.toNat = (Market.read s m).activeLegs.toNat +
      (if sL8 = SIDE_FLAT then 1 else 0) + (if sS8 = SIDE_FLAT then 1 else 0))
    (hLAct' : (Leg.read s' (legPtrAt pL iL)).active ≠ 0) (hLMkt : (Leg.read s' (legPtrAt pL iL)).market = mk)
    (hLSide : (Leg.read s' (legPtrAt pL iL)).side = SIDE_LONG)
    (hActL2 : (Leg.read s2 (legPtrAt pL iL)).active ≠ 0) (hMktL2 : (Leg.read s2 (legPtrAt pL iL)).market = mk)
    (hSideL2 : (Leg.read s2 (legPtrAt pL iL)).side = sL8)
    (hSAct' : (Leg.read s' (legPtrAt pS iS)).active ≠ 0) (hSMkt : (Leg.read s' (legPtrAt pS iS)).market = mk)
    (hSSide : (Leg.read s' (legPtrAt pS iS)).side = SIDE_SHORT)
    (hActS3 : (Leg.read s3 (legPtrAt pS iS)).active ≠ 0) (hMktS3 : (Leg.read s3 (legPtrAt pS iS)).market = mk)
    (hSideS3 : (Leg.read s3 (legPtrAt pS iS)).side = sS8)
    (hSideLOr : sL8 = SIDE_FLAT ∨ sL8 = SIDE_LONG) (hSideSOr : sS8 = SIDE_FLAT ∨ sS8 = SIDE_SHORT) :
    (Market.read s' m).activeLegs.toNat + svmPflActive s pL mk + svmPflActive s pS mk =
      (Market.read s m).activeLegs.toNat + svmPflActive s' pL mk + svmPflActive s' pS mk := by
  have hneLF : SIDE_LONG ≠ SIDE_FLAT := by decide
  have hneSF : SIDE_SHORT ≠ SIDE_FLAT := by decide
  rw [hM, ← hL00, ← hS00]
  simp only [slotActive, hLAct', hLMkt, hLSide, hActL2, hMktL2, hSideL2,
    hSAct', hSMkt, hSSide, hActS3, hMktS3, hSideS3, hneLF, hneSF,
    ne_eq, not_false_eq_true, and_self, true_and, ↓reduceIte] at hL hS
  rcases hSideLOr with hSL | hSL
  all_goals rcases hSideSOr with hSS | hSS
  all_goals simp only [hSL, hSS, hneLF, hneSF, not_true_eq_false, not_false_eq_true,
    ↓reduceIte, Nat.add_zero] at hL hS ⊢
  all_goals omega

theorem open_wf_slot {s2 s' : SvmState} {p i : Ptr} {mid : UInt64}
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s2 (legPtrAt p j))
    (hAct2 : (Leg.read s2 (legPtrAt p i)).active ≠ 0)
    (hMidEq : (Leg.read s2 (legPtrAt p i)).marketId = mid)
    (hMid' : (Leg.read s' (legPtrAt p i)).marketId = mid)
    (hWfI : LegWf (Leg.read s' (legPtrAt p i)))
    (hOthWf : ∀ j : UInt64, j.toNat < 8 → j ≠ i → LegWf (Leg.read s2 (legPtrAt p j)))
    (hDist : ∀ a b : UInt64, a.toNat < 8 → b.toNat < 8 →
      (Leg.read s2 (legPtrAt p a)).active ≠ 0 → (Leg.read s2 (legPtrAt p b)).active ≠ 0 →
      (Leg.read s2 (legPtrAt p a)).marketId = (Leg.read s2 (legPtrAt p b)).marketId → a = b) :
    SvmPflWf s' p := by
  refine ⟨fun j hj => if he : j = i then he ▸ hWfI else (hOth j hj he).symm ▸ hOthWf j hj he,
    fun a b ha hb ha1 hb1 heq => ?_⟩
  have hAux (k : UInt64) (hk : k.toNat < 8) (hAk : (Leg.read s' (legPtrAt p k)).active ≠ 0) :
      (Leg.read s2 (legPtrAt p k)).active ≠ 0 ∧
      (Leg.read s2 (legPtrAt p k)).marketId = (Leg.read s' (legPtrAt p k)).marketId := by
    by_cases ek : k = i
    · subst k
      exact ⟨hAct2, hMidEq.trans hMid'.symm⟩
    · rw [hOth k hk ek] at hAk ⊢
      exact ⟨hAk, rfl⟩
  have hA := hAux a ha ha1
  have hB := hAux b hb hb1
  exact hDist a b ha hb hA.1 hB.1 (hA.2.trans (heq.trans hB.2.symm))

theorem open_deltaP {s s2 s3 s4 s5 s' : SvmState} {m pL pS iL iS : Ptr} {mk : Pubkey}
    (hL : svmPflPosPnl s' pL mk + slotPosPnl mk (Leg.read s2 (legPtrAt pL iL)) =
      svmPflPosPnl s2 pL mk + slotPosPnl mk (Leg.read s' (legPtrAt pL iL)))
    (hS : svmPflPosPnl s' pS mk + slotPosPnl mk (Leg.read s3 (legPtrAt pS iS)) =
      svmPflPosPnl s3 pS mk + slotPosPnl mk (Leg.read s' (legPtrAt pS iS)))
    (hL00 : svmPflPosPnl s2 pL mk = svmPflPosPnl s pL mk)
    (hS00 : svmPflPosPnl s3 pS mk = svmPflPosPnl s pS mk)
    (hM : (Market.read s' m).totalPosPnl = (Market.read s5 m).totalPosPnl)
    (hPnlL : (Market.read s4 m).totalPosPnl.toNat + (Leg.read s2 (legPtrAt pL iL)).posPnl.toNat =
      (Market.read s m).totalPosPnl.toNat + (Leg.read s4 (legPtrAt pL iL)).posPnl.toNat)
    (hPnlS : (Market.read s5 m).totalPosPnl.toNat + (Leg.read s3 (legPtrAt pS iS)).posPnl.toNat =
      (Market.read s4 m).totalPosPnl.toNat + (Leg.read s5 (legPtrAt pS iS)).posPnl.toNat)
    (hLAct' : (Leg.read s' (legPtrAt pL iL)).active ≠ 0) (hLMkt : (Leg.read s' (legPtrAt pL iL)).market = mk)
    (hLPnl : (Leg.read s' (legPtrAt pL iL)).posPnl = (Leg.read s4 (legPtrAt pL iL)).posPnl)
    (hActL2 : (Leg.read s2 (legPtrAt pL iL)).active ≠ 0) (hMktL2 : (Leg.read s2 (legPtrAt pL iL)).market = mk)
    (hSAct' : (Leg.read s' (legPtrAt pS iS)).active ≠ 0) (hSMkt : (Leg.read s' (legPtrAt pS iS)).market = mk)
    (hSPnl : (Leg.read s' (legPtrAt pS iS)).posPnl = (Leg.read s5 (legPtrAt pS iS)).posPnl)
    (hActS3 : (Leg.read s3 (legPtrAt pS iS)).active ≠ 0) (hMktS3 : (Leg.read s3 (legPtrAt pS iS)).market = mk) :
    (Market.read s' m).totalPosPnl.toNat + svmPflPosPnl s pL mk + svmPflPosPnl s pS mk =
      (Market.read s m).totalPosPnl.toNat + svmPflPosPnl s' pL mk + svmPflPosPnl s' pS mk := by
  rw [hM, ← hL00, ← hS00]
  simp only [slotPosPnl, hLAct', hLMkt, hLPnl, hActL2, hMktL2, hSAct', hSMkt, hSPnl, hActS3, hMktS3,
    ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hL hS
  omega

end Percolator.Verify.TypedMarketBookTradeCore0Aux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTradeCore0Aux."
