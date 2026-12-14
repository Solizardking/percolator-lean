import Percolator.Verify.TypedMarketBookTradeCore1M

/-! Continuation and raw-side helpers for `tradeCore` modes 2 and 3. -/

namespace Percolator.Verify.TypedMarketBookTradeCore23H

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.Verify.MathSpecs TypedTradeWire3 TypedPoolBucketTradeRules
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs
open TypedMarketBookBase TypedMarketBookKernels1 TypedMarketBookKernels2 TypedMarketBookKernels3
open TypedMarketBookTwoPfl TypedMarketBookTradeRules TypedMarketBookTradeCore1
open TypedMarketBookTradeCoreOpen TypedMarketBookTradeCore1M

theorem optOracle_pure {m cur : Ptr} {st : UInt8} {s t : SvmState} {k : SolanaM Unit}
    (h : (if st == STATUS_ACTIVE then checkOracleFresh m cur >>= fun _ => k else k) s = .ok () t) :
    k s = .ok () t := by
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h1⟩ | ⟨_, h1⟩
  · obtain ⟨_, s1, hO, hk⟩ := (bind_ok_iff ..).mp h1
    have hEq := PureM.eq_state (checkOracleFresh_pure m cur) hO
    exact hEq ▸ hk
  · exact h1

theorem m23_spread_cont {d m pL pS : Ptr} {s s' : SvmState} {mode : UInt8}
    {qty execP : UInt64} {k : SolanaM Unit}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 16)
    (h : (if mode == 2 then applyExecSpread m pS pL qty execP >>= fun _ => k
      else applyExecSpread m pL pS qty execP >>= fun _ => k) s = .ok () s') :
    ∃ u, StackStep s u 16 ∧ BookReadPres d m pL pS s u ∧ k u = .ok () s' := by
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h1⟩ | ⟨_, h1⟩
  · obtain ⟨_, u, hSp, hk⟩ := (bind_ok_iff ..).mp h1
    obtain ⟨st, b⟩ := BookReadPres.of_spread qf.swap room hSp
    exact ⟨u, st, b.swap, hk⟩
  · obtain ⟨_, u, hSp, hk⟩ := (bind_ok_iff ..).mp h1
    obtain ⟨st, b⟩ := BookReadPres.of_spread qf room hSp
    exact ⟨u, st, b, hk⟩

theorem m23_fee_cont {d m pL pS : Ptr} {s s' : SvmState} {qty execP mp oiS fee : UInt64}
    {k : SolanaM Unit} (qf : QuadFrame d m pL pS) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (if fee > 0 then do
        let cBuy ← PortfolioHeader.get_capital pS
        SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        PortfolioHeader.set_capital pS (cBuy - fee)
        creditTradeFee d m fee
        updatePremiumEwma m qty execP mp oiS
        k
      else k) s = .ok () s') :
    ∃ u, StackStep s u 0 ∧ BookReadPres d m pL pS s u ∧ k u = .ok () s' := by
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, hBr⟩ | ⟨_, hBr⟩
  · obtain ⟨cBuy, _, hBr⟩ := SvmPeel.bind_pureM_ok hBr
    obtain ⟨_, hBr⟩ := SvmPeel.bind_require_ok hBr
    obtain ⟨_, s1, hCap, hBr⟩ := (bind_ok_iff ..).mp hBr
    obtain ⟨stCap, bCap⟩ := BookReadPres.of_setCap qf.swap hHi hCap
    have hHi1 : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stCap.2 hHi
    obtain ⟨_, s2, hCr, hBr⟩ := (bind_ok_iff ..).mp hBr
    obtain ⟨stCr, bCr⟩ := BookReadPres.of_creditFee qf hHi1 hCr
    have hHi2 : s2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stCr.2 hHi1
    obtain ⟨_, s3, hEw, hk⟩ := (bind_ok_iff ..).mp hBr
    obtain ⟨stEw, bEw⟩ := BookReadPres.of_premium qf hHi2 hEw
    exact ⟨s3, ((stCap.trans stCr).trans stEw).mono (by decide), (bCap.swap.trans bCr).trans bEw, hk⟩
  · exact ⟨s, StackStep.refl _ _, BookReadPres.refl d m pL pS s, hBr⟩

theorem m23_im_cont {d m pL pS freshCtx : Ptr} {s s' : SvmState} {mode : UInt8}
    {execP mp cur : UInt64} {k : SolanaM Unit} (qf : QuadFrame d m pL pS) (room : StackRoom s 640)
    (h : (do
      requirePortfolioIm pS freshCtx cur
      if execP != 0 && execP != mp then
        let sellerPaid := (mode == 2 && execP < mp) || (mode == 3 && execP > mp)
        if sellerPaid then do
          requirePortfolioIm pL freshCtx cur
          k
        else k
      else k) s = .ok () s') :
    ∃ u, StackStep s u 640 ∧ BookReadPres d m pL pS s u ∧ k u = .ok () s' := by
  obtain ⟨_, s1, hImS, h⟩ := (bind_ok_iff ..).mp h
  have hr0 := room.1
  obtain ⟨fS, stS⟩ := requireIm_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := false) qf (by omega) room.2 hImS
  have bS := BookReadPres.of_stack qf (fS.to_memStackOr room.2)
  have r1 := stS.room_after (need := 320) room
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h1⟩ | ⟨_, h1⟩
  · rcases TypedTradeAndLiqSpecs.ifRun h1 with ⟨_, h2⟩ | ⟨_, h2⟩
    · obtain ⟨_, s2, hImL, hk⟩ := (bind_ok_iff ..).mp h2
      have hr1 := r1.1
      obtain ⟨fL, stL⟩ := requireIm_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true) qf (by omega) r1.2 hImL
      exact ⟨s2, (stS.trans stL).mono (by decide), bS.trans (BookReadPres.of_stack qf (fL.to_memStackOr r1.2)), hk⟩
    · exact ⟨s1, stS.mono (by decide), bS, h2⟩
  · exact ⟨s1, stS.mono (by decide), bS, h1⟩

theorem m23_raw_sides {mk : Pubkey} {pL pS : Ptr} {iL iS : UInt64} {s0 s1 s5 s6 s' : SvmState}
    {targetSide : UInt8} {rawXfer : UInt64}
    (hActL : (Leg.read s1 (legPtrAt pL iL)).active ≠ 0) (hMktL : (Leg.read s1 (legPtrAt pL iL)).market = mk)
    (hSideL : (Leg.read s1 (legPtrAt pL iL)).side = targetSide)
    (hActS : (Leg.read s1 (legPtrAt pS iS)).active ≠ 0) (hMktS : (Leg.read s1 (legPtrAt pS iS)).market = mk)
    (hSideS : (Leg.read s1 (legPtrAt pS iS)).side = SIDE_FLAT ∨ (Leg.read s1 (legPtrAt pS iS)).side = targetSide)
    (hFlatS : (Leg.read s1 (legPtrAt pS iS)).side = SIDE_FLAT → (Leg.read s1 (legPtrAt pS iS)).rawBasis = 0)
    (hL5Act : (Leg.read s5 (legPtrAt pL iL)).active = (Leg.read s1 (legPtrAt pL iL)).active)
    (hL5Mkt : (Leg.read s5 (legPtrAt pL iL)).market = mk)
    (hL5Side : (Leg.read s5 (legPtrAt pL iL)).side =
      if (Leg.read s1 (legPtrAt pL iL)).rawBasis = rawXfer then SIDE_FLAT else targetSide)
    (hL5Raw : (Leg.read s5 (legPtrAt pL iL)).rawBasis.toNat =
      (Leg.read s1 (legPtrAt pL iL)).rawBasis.toNat - rawXfer.toNat)
    (hXferLe : rawXfer.toNat ≤ (Leg.read s1 (legPtrAt pL iL)).rawBasis.toNat)
    (hS6Act : (Leg.read s6 (legPtrAt pS iS)).active = (Leg.read s1 (legPtrAt pS iS)).active)
    (hS6Mkt : (Leg.read s6 (legPtrAt pS iS)).market = mk)
    (hS6Side : (Leg.read s6 (legPtrAt pS iS)).side = targetSide)
    (hS6Raw : (Leg.read s6 (legPtrAt pS iS)).rawBasis.toNat =
      (Leg.read s1 (legPtrAt pS iS)).rawBasis.toNat + rawXfer.toNat)
    (hTarget : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT)
    (hL1 : svmPflLong s' pL mk + slotLong mk (Leg.read s0 (legPtrAt pL iL)) =
        svmPflLong s0 pL mk + slotLong mk (Leg.read s5 (legPtrAt pL iL)) ∧
      svmPflShort s' pL mk + slotShort mk (Leg.read s0 (legPtrAt pL iL)) =
        svmPflShort s0 pL mk + slotShort mk (Leg.read s5 (legPtrAt pL iL)))
    (hS1 : svmPflLong s' pS mk + slotLong mk (Leg.read s1 (legPtrAt pS iS)) =
        svmPflLong s0 pS mk + slotLong mk (Leg.read s6 (legPtrAt pS iS)) ∧
      svmPflShort s' pS mk + slotShort mk (Leg.read s1 (legPtrAt pS iS)) =
        svmPflShort s0 pS mk + slotShort mk (Leg.read s6 (legPtrAt pS iS)))
    (hL0 : Leg.read s1 (legPtrAt pL iL) = Leg.read s0 (legPtrAt pL iL)) :
    svmPflLong s' pL mk + svmPflLong s' pS mk = svmPflLong s0 pL mk + svmPflLong s0 pS mk ∧
    svmPflShort s' pL mk + svmPflShort s' pS mk = svmPflShort s0 pL mk + svmPflShort s0 pS mk := by
  have hneFL : SIDE_FLAT ≠ SIDE_LONG := by decide
  have hneFS : SIDE_FLAT ≠ SIDE_SHORT := by decide
  have hneLS : SIDE_LONG ≠ SIDE_SHORT := by decide
  have hneSL : SIDE_SHORT ≠ SIDE_LONG := by decide
  have ⟨hLL, hLS⟩ := hL1
  have ⟨hSL, hSS⟩ := hS1
  rw [← hL0] at hLL hLS
  rcases hTarget with rfl | rfl
  · constructor
    · simp only [slotLong, hL5Act, hL5Mkt, hActL, hMktL, hSideL, hS6Act, hS6Mkt, hS6Side, hActS, hMktS,
        ne_eq, not_false_eq_true, and_self, true_and, ↓reduceIte] at hLL hSL
      by_cases he : (Leg.read s1 (legPtrAt pL iL)).rawBasis = rawXfer
      · have heN := congrArg UInt64.toNat he
        rcases hSideS with hsF | hsT
        · have hf0 := congrArg UInt64.toNat (hFlatS hsF)
          simp only [UInt64.toNat_zero] at hf0
          simp only [hL5Side, he, hsF, hneFL, ↓reduceIte, Nat.add_zero] at hLL hSL
          omega
        · simp only [hL5Side, he, hsT, hneFL, ↓reduceIte, Nat.add_zero] at hLL hSL
          omega
      · rcases hSideS with hsF | hsT
        · have hf0 := congrArg UInt64.toNat (hFlatS hsF)
          simp only [UInt64.toNat_zero] at hf0
          simp only [hL5Side, he, hsF, hneFL, ↓reduceIte, Nat.add_zero] at hLL hSL
          omega
        · simp only [hL5Side, he, hsT, ↓reduceIte] at hLL hSL
          omega
    · simp only [slotShort, hL5Act, hL5Mkt, hActL, hMktL, hSideL, hS6Act, hS6Mkt, hS6Side, hActS, hMktS,
        hneLS, ne_eq, not_false_eq_true, true_and, and_false, ↓reduceIte, Nat.add_zero] at hLS hSS
      have hL5nS : (Leg.read s5 (legPtrAt pL iL)).side ≠ SIDE_SHORT := by
        rw [hL5Side]
        split
        · exact hneFS
        · exact hneLS
      have hS1nS : (Leg.read s1 (legPtrAt pS iS)).side ≠ SIDE_SHORT := by
        rcases hSideS with h | h
        · exact h ▸ hneFS
        · exact h ▸ hneLS
      simp only [hL5nS, hS1nS, ↓reduceIte, Nat.add_zero] at hLS hSS
      omega
  · constructor
    · simp only [slotLong, hL5Act, hL5Mkt, hActL, hMktL, hSideL, hS6Act, hS6Mkt, hS6Side, hActS, hMktS,
        hneSL, ne_eq, not_false_eq_true, true_and, and_false, ↓reduceIte, Nat.add_zero] at hLL hSL
      have hL5nL : (Leg.read s5 (legPtrAt pL iL)).side ≠ SIDE_LONG := by
        rw [hL5Side]
        split
        · exact hneFL
        · exact hneSL
      have hS1nL : (Leg.read s1 (legPtrAt pS iS)).side ≠ SIDE_LONG := by
        rcases hSideS with h | h
        · exact h ▸ hneFL
        · exact h ▸ hneSL
      simp only [hL5nL, hS1nL, ↓reduceIte, Nat.add_zero] at hLL hSL
      omega
    · simp only [slotShort, hL5Act, hL5Mkt, hActL, hMktL, hSideL, hS6Act, hS6Mkt, hS6Side, hActS, hMktS,
        ne_eq, not_false_eq_true, and_self, true_and, ↓reduceIte] at hLS hSS
      by_cases he : (Leg.read s1 (legPtrAt pL iL)).rawBasis = rawXfer
      · have heN := congrArg UInt64.toNat he
        rcases hSideS with hsF | hsT
        · have hf0 := congrArg UInt64.toNat (hFlatS hsF)
          simp only [UInt64.toNat_zero] at hf0
          simp only [hL5Side, he, hsF, hneFS, ↓reduceIte, Nat.add_zero] at hLS hSS
          omega
        · simp only [hL5Side, he, hsT, hneFS, ↓reduceIte, Nat.add_zero] at hLS hSS
          omega
      · rcases hSideS with hsF | hsT
        · have hf0 := congrArg UInt64.toNat (hFlatS hsF)
          simp only [UInt64.toNat_zero] at hf0
          simp only [hL5Side, he, hsF, hneFS, ↓reduceIte, Nat.add_zero] at hLS hSS
          omega
        · simp only [hL5Side, he, hsT, ↓reduceIte] at hLS hSS
          omega

#print axioms m23_raw_sides

end Percolator.Verify.TypedMarketBookTradeCore23H

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTradeCore23H."
