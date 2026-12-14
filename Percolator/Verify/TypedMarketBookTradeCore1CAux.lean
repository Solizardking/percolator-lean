import Percolator.Verify.TypedMarketBookTradeCore1M

/-! Arithmetic delta helpers for `tradeCore` Mode 1 (`close_book`). -/

namespace Percolator.Verify.TypedMarketBookTradeCore1CAux

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open TypedMarketBookBase TypedMarketBookTwoPfl

theorem close_deltaL {s s1 s4 s5 s' : SvmState} {m pL pS iL iS : Ptr} {mk : Pubkey} {redL : UInt64}
    (hL : svmPflLong s' pL mk + slotLong mk (Leg.read s1 (legPtrAt pL iL)) =
      svmPflLong s pL mk + slotLong mk (Leg.read s5 (legPtrAt pL iL)))
    (hS : svmPflLong s' pS mk + slotLong mk (Leg.read s1 (legPtrAt pS iS)) =
      svmPflLong s pS mk + slotLong mk (Leg.read s5 (legPtrAt pS iS)))
    (hM : (Market.read s' m).rawBasisLong.toNat + redL.toNat = (Market.read s m).rawBasisLong.toNat)
    (hL5Act : (Leg.read s5 (legPtrAt pL iL)).active = (Leg.read s1 (legPtrAt pL iL)).active)
    (hL5Mkt : (Leg.read s5 (legPtrAt pL iL)).market = mk)
    (hActL1 : (Leg.read s1 (legPtrAt pL iL)).active ≠ 0) (hMktL1 : (Leg.read s1 (legPtrAt pL iL)).market = mk)
    (hSideL1 : (Leg.read s1 (legPtrAt pL iL)).side = SIDE_LONG)
    (hS5Act : (Leg.read s5 (legPtrAt pS iS)).active = (Leg.read s1 (legPtrAt pS iS)).active)
    (hS5Mkt : (Leg.read s5 (legPtrAt pS iS)).market = mk)
    (hActS1 : (Leg.read s1 (legPtrAt pS iS)).active ≠ 0) (hMktS1 : (Leg.read s1 (legPtrAt pS iS)).market = mk)
    (hSideS1 : (Leg.read s1 (legPtrAt pS iS)).side = SIDE_SHORT)
    (hBLSide : (Leg.read s5 (legPtrAt pL iL)).side =
      if (Leg.read s4 (legPtrAt pL iL)).rawBasis = redL then SIDE_FLAT else (Leg.read s4 (legPtrAt pL iL)).side)
    (hBLRaw : (Leg.read s5 (legPtrAt pL iL)).rawBasis.toNat + redL.toNat =
      (Leg.read s4 (legPtrAt pL iL)).rawBasis.toNat)
    (hL4Side : (Leg.read s4 (legPtrAt pL iL)).side = SIDE_LONG)
    (hL4Raw : (Leg.read s4 (legPtrAt pL iL)).rawBasis = (Leg.read s1 (legPtrAt pL iL)).rawBasis)
    (hBSSide : (Leg.read s5 (legPtrAt pS iS)).side ≠ SIDE_LONG) :
    (Market.read s' m).rawBasisLong.toNat + svmPflLong s pL mk + svmPflLong s pS mk =
      (Market.read s m).rawBasisLong.toNat + svmPflLong s' pL mk + svmPflLong s' pS mk := by
  have hneFL : SIDE_FLAT ≠ SIDE_LONG := by decide
  have hneSL : SIDE_SHORT ≠ SIDE_LONG := by decide
  simp only [slotLong, hL5Act, hL5Mkt, hActL1, hMktL1, hSideL1, hS5Act, hS5Mkt, hActS1, hMktS1, hSideS1,
    hneSL, hBSSide, ne_eq, not_false_eq_true, and_self, true_and, and_false, ↓reduceIte, Nat.add_zero] at hL hS
  have hL4RawN := congrArg UInt64.toNat hL4Raw
  by_cases he : (Leg.read s4 (legPtrAt pL iL)).rawBasis = redL
  · rw [hBLSide, ite_eq_left he] at hL
    simp only [hneFL, ↓reduceIte, Nat.add_zero] at hL
    have heN := congrArg UInt64.toNat he
    omega
  · rw [hBLSide, ite_eq_right he, hL4Side] at hL
    simp only [↓reduceIte] at hL
    omega

theorem close_deltaS {s s1 s4 s5 s' : SvmState} {m pL pS iL iS : Ptr} {mk : Pubkey} {redS : UInt64}
    (hL : svmPflShort s' pL mk + slotShort mk (Leg.read s1 (legPtrAt pL iL)) =
      svmPflShort s pL mk + slotShort mk (Leg.read s5 (legPtrAt pL iL)))
    (hS : svmPflShort s' pS mk + slotShort mk (Leg.read s1 (legPtrAt pS iS)) =
      svmPflShort s pS mk + slotShort mk (Leg.read s5 (legPtrAt pS iS)))
    (hM : (Market.read s' m).rawBasisShort.toNat + redS.toNat = (Market.read s m).rawBasisShort.toNat)
    (hL5Act : (Leg.read s5 (legPtrAt pL iL)).active = (Leg.read s1 (legPtrAt pL iL)).active)
    (hL5Mkt : (Leg.read s5 (legPtrAt pL iL)).market = mk)
    (hActL1 : (Leg.read s1 (legPtrAt pL iL)).active ≠ 0) (hMktL1 : (Leg.read s1 (legPtrAt pL iL)).market = mk)
    (hSideL1 : (Leg.read s1 (legPtrAt pL iL)).side = SIDE_LONG)
    (hS5Act : (Leg.read s5 (legPtrAt pS iS)).active = (Leg.read s1 (legPtrAt pS iS)).active)
    (hS5Mkt : (Leg.read s5 (legPtrAt pS iS)).market = mk)
    (hActS1 : (Leg.read s1 (legPtrAt pS iS)).active ≠ 0) (hMktS1 : (Leg.read s1 (legPtrAt pS iS)).market = mk)
    (hSideS1 : (Leg.read s1 (legPtrAt pS iS)).side = SIDE_SHORT)
    (hBSSide : (Leg.read s5 (legPtrAt pS iS)).side =
      if (Leg.read s4 (legPtrAt pS iS)).rawBasis = redS then SIDE_FLAT else (Leg.read s4 (legPtrAt pS iS)).side)
    (hBSRaw : (Leg.read s5 (legPtrAt pS iS)).rawBasis.toNat + redS.toNat =
      (Leg.read s4 (legPtrAt pS iS)).rawBasis.toNat)
    (hS4Side : (Leg.read s4 (legPtrAt pS iS)).side = SIDE_SHORT)
    (hS4Raw : (Leg.read s4 (legPtrAt pS iS)).rawBasis = (Leg.read s1 (legPtrAt pS iS)).rawBasis)
    (hBLSide : (Leg.read s5 (legPtrAt pL iL)).side ≠ SIDE_SHORT) :
    (Market.read s' m).rawBasisShort.toNat + svmPflShort s pL mk + svmPflShort s pS mk =
      (Market.read s m).rawBasisShort.toNat + svmPflShort s' pL mk + svmPflShort s' pS mk := by
  have hneFS : SIDE_FLAT ≠ SIDE_SHORT := by decide
  have hneLS : SIDE_LONG ≠ SIDE_SHORT := by decide
  simp only [slotShort, hL5Act, hL5Mkt, hActL1, hMktL1, hSideL1, hS5Act, hS5Mkt, hActS1, hMktS1, hSideS1,
    hneLS, hBLSide, ne_eq, not_false_eq_true, and_self, true_and, and_false, ↓reduceIte, Nat.add_zero] at hL hS
  have hS4RawN := congrArg UInt64.toNat hS4Raw
  by_cases he : (Leg.read s4 (legPtrAt pS iS)).rawBasis = redS
  · rw [hBSSide, ite_eq_left he] at hS
    simp only [hneFS, ↓reduceIte, Nat.add_zero] at hS
    have heN := congrArg UInt64.toNat he
    omega
  · rw [hBSSide, ite_eq_right he, hS4Side] at hS
    simp only [↓reduceIte] at hS
    omega

theorem close_deltaA {s s1 s4 s5 s' : SvmState} {m pL pS iL iS : Ptr} {mk : Pubkey} {redL redS : UInt64}
    (hL : svmPflActive s' pL mk + slotActive mk (Leg.read s1 (legPtrAt pL iL)) =
      svmPflActive s pL mk + slotActive mk (Leg.read s5 (legPtrAt pL iL)))
    (hS : svmPflActive s' pS mk + slotActive mk (Leg.read s1 (legPtrAt pS iS)) =
      svmPflActive s pS mk + slotActive mk (Leg.read s5 (legPtrAt pS iS)))
    (hM : (Market.read s' m).activeLegs.toNat +
      (if (Leg.read s4 (legPtrAt pL iL)).rawBasis = redL then 1 else 0) +
      (if (Leg.read s4 (legPtrAt pS iS)).rawBasis = redS then 1 else 0) =
      (Market.read s m).activeLegs.toNat)
    (hL5Act : (Leg.read s5 (legPtrAt pL iL)).active = (Leg.read s1 (legPtrAt pL iL)).active)
    (hL5Mkt : (Leg.read s5 (legPtrAt pL iL)).market = mk)
    (hActL1 : (Leg.read s1 (legPtrAt pL iL)).active ≠ 0) (hMktL1 : (Leg.read s1 (legPtrAt pL iL)).market = mk)
    (hSideL1 : (Leg.read s1 (legPtrAt pL iL)).side = SIDE_LONG)
    (hS5Act : (Leg.read s5 (legPtrAt pS iS)).active = (Leg.read s1 (legPtrAt pS iS)).active)
    (hS5Mkt : (Leg.read s5 (legPtrAt pS iS)).market = mk)
    (hActS1 : (Leg.read s1 (legPtrAt pS iS)).active ≠ 0) (hMktS1 : (Leg.read s1 (legPtrAt pS iS)).market = mk)
    (hSideS1 : (Leg.read s1 (legPtrAt pS iS)).side = SIDE_SHORT)
    (hBLSide : (Leg.read s5 (legPtrAt pL iL)).side =
      if (Leg.read s4 (legPtrAt pL iL)).rawBasis = redL then SIDE_FLAT else SIDE_LONG)
    (hBSSide : (Leg.read s5 (legPtrAt pS iS)).side =
      if (Leg.read s4 (legPtrAt pS iS)).rawBasis = redS then SIDE_FLAT else SIDE_SHORT) :
    (Market.read s' m).activeLegs.toNat + svmPflActive s pL mk + svmPflActive s pS mk =
      (Market.read s m).activeLegs.toNat + svmPflActive s' pL mk + svmPflActive s' pS mk := by
  have hneLF : SIDE_LONG ≠ SIDE_FLAT := by decide
  have hneSF : SIDE_SHORT ≠ SIDE_FLAT := by decide
  simp only [slotActive, hL5Act, hL5Mkt, hActL1, hMktL1, hSideL1, hS5Act, hS5Mkt, hActS1, hMktS1, hSideS1,
    hBLSide, hBSSide, hneLF, hneSF, ne_eq, not_false_eq_true, and_self, true_and, ↓reduceIte] at hL hS
  by_cases heL : (Leg.read s4 (legPtrAt pL iL)).rawBasis = redL
  all_goals by_cases heS : (Leg.read s4 (legPtrAt pS iS)).rawBasis = redS
  all_goals simp only [heL, heS, hneLF, hneSF, not_true_eq_false, not_false_eq_true, ↓reduceIte, Nat.add_zero]
    at hL hS hM
  all_goals omega

theorem close_halfLegWf {L4 L5 : Leg} {red : UInt64} {side : UInt8}
    (hSide : side = SIDE_LONG ∨ side = SIDE_SHORT) (h4Side : L4.side = side)
    (h5Side : L5.side = if L4.rawBasis = red then SIDE_FLAT else L4.side)
    (h5Raw : L5.rawBasis.toNat + red.toNat = L4.rawBasis.toNat)
    (h5Lock : L4.rawBasis = red → L5.lockedMm = 0) : HalfLegWf L5 := fun _ => by
  by_cases he : L4.rawBasis = red
  · exact Or.inr ⟨by rw [h5Side, ite_eq_left he], UInt64.toNat_inj.mp (by
      rw [he] at h5Raw
      have h0 : (0 : UInt64).toNat = 0 := rfl
      omega), h5Lock he⟩
  · exact Or.inl ⟨(by rw [h5Side, ite_eq_right he, h4Side] : L5.side = side) ▸ hSide, by
      have hne : L4.rawBasis.toNat ≠ red.toNat := fun hn => he (UInt64.toNat_inj.mp hn)
      omega⟩

end Percolator.Verify.TypedMarketBookTradeCore1CAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTradeCore1CAux."
