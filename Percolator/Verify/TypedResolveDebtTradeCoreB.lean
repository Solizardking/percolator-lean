import Percolator.Verify.TypedResolveDebtTradeCoreB1
import Percolator.Verify.TypedResolveDebtTradeCoreB0
import Percolator.Verify.TypedResolveDebtTradeCoreA
/-! Main module `TypedResolveDebtTradeCoreB` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtTradeCoreB
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs TypedTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open TypedPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open TypedResolveFrontedDebt TypedPnlSolvent
open TypedResolveDebtBase TypedResolveDebtKernelsA TypedResolveDebtKernels
open TypedResolveDebtLegOps TypedResolveDebtLegKernels TypedResolveDebtDmp
open TypedResolveDebtRawDeltaA TypedResolveDebtRawDelta
open TypedResolveDebtTradeRules TypedResolveDebtTradeRulesB
open TypedResolveDebtTradeRulesC TypedResolveDebtTradeRulesD
open TypedResolveDebtTradeRulesE TypedResolveDebtTradeRulesF
open TypedResolveDebtTradeCoreA
open Percolator.Verify.TypedResolveDebtTradeCoreB0
open Percolator.Verify.TypedResolveDebtTradeCoreB1
export Percolator.Verify.TypedResolveDebtTradeCoreB0 (stackStep_le_trans tradeDebtState_swap tradeDebtStep_chain)
export Percolator.Verify.TypedResolveDebtTradeCoreB1 (mode0_tail_step)
theorem mode0_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS args mktKey : Ptr}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (ctx : MktKeyCtx pid c mk d m pL pS mktKey)
    (room : StackRoom s 1056) (hm : s.readU8 (args + TradeArgs.modeOff) = 0)
    (hKeyPtr : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (h : tradeCore d m pL pS args s = .ok () t) :
    StackStep s t 1056 ∧ TradeDebtStep pid c mk m pL pS s t := by
  have hHi := room.2
  have hLo := room.1
  unfold tradeCore at h
  svm_symexec h 13 using [step_clock, oracle_rule]
  rw [hKeyPtr] at h
  obtain ⟨slotL, sA1, hAlL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨slotS, sA2, hAlS, h⟩ := (bind_ok_iff ..).mp h
  have hQ : 0 < (s.readU64 (args + TradeArgs.qtyOff)).toNat := UInt64.lt_iff_toNat_lt.mp hreq
  have hSt0 : (Market.read s m).status = STATUS_ACTIVE := hreq_1
  have memOr := hframe.to_memStackOr hHi
  have hHi1 : s₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hstack.2 hHi
  have hKeyS1 : readPubkey s₁ mktKey = mk :=
    (ctx.read_pres (memOr.weaken fun _ hf => hf.elim)).trans hKeyRd
  have hKeyA1 : readPubkey sA1 mktKey = mk := (readPubkey_after_alloc qf ctx hHi1 hAlL).trans hKeyS1
  have dOr : TradeDebtStep pid c mk m pL pS s s₁ := stack_debt_step qf hHi hframe
  obtain ⟨stA1, dA1, hiL, hActL1, hMkL1⟩ := alloc_debt_step qf hHi1 ctx.disjL ctx.nw hKeyS1 ctx.live hAlL
  obtain ⟨stA2, dA2', hiS, hActS2, hMkS2⟩ :=
    alloc_debt_step qf.swap (Nat.le_trans stA1.2 hHi1) ctx.disjS ctx.nw hKeyA1 ctx.live hAlS
  have dA2 := dA2'.swap
  have hL_A2 : Leg.read sA2 (legPtrAt pL slotL) = Leg.read sA1 (legPtrAt pL slotL) :=
    legs_eq_of_memStackOr_avoid qf.pfL
      ((findOrAllocLegSlot_pres qf.pfS mktKey _ hAlS).2.2.2.2.2.1.to_memStackOr (Nat.le_trans stA1.2 hHi1))
      (fun x hs hl => not_inSpan_of_spansDisjoint qf.disjLS hs hl) slotL hiL
  have hM_A2 : Market.read sA2 m = Market.read s m :=
    (((findOrAllocLegSlot_debt qf.pfS ctx.disjS ctx.nw hAlS).2.1).trans
      (findOrAllocLegSlot_debt qf.pfL ctx.disjL ctx.nw hAlL).2.1).trans
      (mkt_eq_of_memStackOr_avoid qf.pfL memOr fun _ hf => hf.elim)
  svm_symexec h 4
  obtain ⟨rL0, sS1, hSetL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rS0, sS2, hSetS, h⟩ := (bind_ok_iff ..).mp h
  have hHiA2 : sA2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stA2.2 (Nat.le_trans stA1.2 hHi1)
  have hLoA2 : 56 ≤ sA2.stackSp.toNat := by
    have := hstack.1
    have := stA1.1
    have := stA2.1
    omega
  obtain ⟨stS1, dS1, hLP1, hS_S1⟩ :=
    settle_debt_step (pid := pid) (c := c) (mk := mk) qf hiL ⟨hLoA2, hHiA2⟩ (hL_A2 ▸ hActL1) (hL_A2 ▸ hMkL1) hSetL
  have hHiS1 : sS1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stS1.2 hHiA2
  have hLoS1 : 56 ≤ sS1.stackSp.toNat := by
    have := hstack.1
    have := stA1.1
    have := stA2.1
    have := stS1.1
    omega
  obtain ⟨stS2, dS2', hLP2, hL_S2⟩ :=
    settle_debt_step (pid := pid) (c := c) (mk := mk) qf.swap hiS ⟨hLoS1, hHiS1⟩
      (hS_S1 slotS hiS ▸ hActS2) (hS_S1 slotS hiS ▸ hMkS2) hSetS
  have dS2 := dS2'.swap
  have hSideL_h := settle_step_side_helper qf hiL ⟨hLoA2, hHiA2⟩ (hL_A2 ▸ hActL1) hSetL
  have hSideS_h := settle_step_side_helper qf.swap hiS ⟨hLoS1, hHiS1⟩ (hS_S1 slotS hiS ▸ hActS2) hSetS
  have hStS2 : (Market.read sS2 m).status = STATUS_ACTIVE :=
    hSideS_h.1.trans (hSideL_h.1.trans (hM_A2 ▸ hSt0))
  have hHiS2 : sS2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stS2.2 hHiS1
  have hLoS2 : 816 ≤ sS2.stackSp.toNat := by
    have := hstack.1
    have := stA1.1
    have := stA2.1
    have := stS1.1
    have := stS2.1
    omega
  obtain ⟨⟨⟩, sSp, hSpr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stSpr, hPresSpr⟩ := mktLegsPres_of_spread qf ⟨by omega, hHiS2⟩ hSpr
  have hHiSp : sSp.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stSpr.2 hHiS2
  have dPre : TradeDebtStep pid c mk m pL pS s sSp :=
    ((dOr.trans (dA1.trans dA2)).trans (dS1.trans dS2)).trans
      (TradeDebtStep.of_pres hPresSpr.1 hPresSpr.2.1 hPresSpr.2.2 stSpr.2)
  have hRoomSp : StackRoom sSp 800 := ⟨by
      have := stSpr.1
      omega, hHiSp⟩
  have hStSp_t : StackStep sSp t 800 :=
    mode0_tail_stack (pid := pid) (c := c) (mk := mk) qf hiL hiS hRoomSp
      ((hPresSpr.2.1 slotL hiL).trans (hL_S2 slotL hiL) ▸ hSideL_h.2)
      (hPresSpr.2.2 slotS hiS ▸ hSideS_h.2) h
  refine ⟨stackStep_le_trans (((hstack.trans (stA1.trans stA2)).trans (stS1.trans stS2)).trans stSpr)
      hStSp_t (by omega),
    tradeDebtStep_chain dPre hStSp_t.2 fun ext u0 hStInit => ?_⟩
  have rOr := dOr.step ext u0 hStInit
  have rA1 := dA1.step ext _ rOr.2.2.2.1
  have rA2 := dA2.step ext _ rA1.2.2.2.1
  have rLP1 := hLP1 ext _ rA2.2.2.2.1
  have rS1 := dS1.step ext _ rA2.2.2.2.1
  have rLP2 := hLP2 ext _ (tradeDebtState_swap rS1.2.2.2.1)
  have rS2 := dS2.step ext _ rS1.2.2.2.1
  have hSideReq : (Leg.read sA2 (legPtrAt pL slotL)).side = SIDE_FLAT ∨
      (Leg.read sA2 (legPtrAt pL slotL)).side = SIDE_LONG := hreq_2
  have hSideSReq : (Leg.read sA2 (legPtrAt pS slotS)).side = SIDE_FLAT ∨
      (Leg.read sA2 (legPtrAt pS slotS)).side = SIDE_SHORT := hreq_3
  have hLSp : Leg.read sSp (legPtrAt pL slotL) = Leg.read sS1 (legPtrAt pL slotL) :=
    (hPresSpr.2.1 slotL hiL).trans (hL_S2 slotL hiL)
  have hSSp : Leg.read sSp (legPtrAt pS slotS) = Leg.read sS2 (legPtrAt pS slotS) :=
    hPresSpr.2.2 slotS hiS
  have hActL_Sp : (Leg.read sSp (legPtrAt pL slotL)).active ≠ 0 := by
    rw [hLSp, rLP1.1.1, hL_A2]
    exact hActL1
  have hMkL_Sp : (Leg.read sSp (legPtrAt pL slotL)).market = mk := by
    rw [hLSp, rLP1.1.2.1, hL_A2]
    exact hMkL1
  have hSideL_Sp : (Leg.read sSp (legPtrAt pL slotL)).side = SIDE_FLAT ∨
      (Leg.read sSp (legPtrAt pL slotL)).side = SIDE_LONG := by
    rw [hLSp, rLP1.1.2.2.2.1]
    exact hSideReq
  have hActS_Sp : (Leg.read sSp (legPtrAt pS slotS)).active ≠ 0 := by
    rw [hSSp, rLP2.1.1, hS_S1 slotS hiS]
    exact hActS2
  have hMkS_Sp : (Leg.read sSp (legPtrAt pS slotS)).market = mk := by
    rw [hSSp, rLP2.1.2.1, hS_S1 slotS hiS]
    exact hMkS2
  have hSideS_Sp : (Leg.read sSp (legPtrAt pS slotS)).side = SIDE_FLAT ∨
      (Leg.read sSp (legPtrAt pS slotS)).side = SIDE_SHORT := by
    rw [hSSp, rLP2.1.2.2.2.1, hS_S1 slotS hiS]
    exact hSideSReq
  have hSetSp : ∀ ext' u', TradeDebtState pid c mk m pL pS ext' u' sSp →
      ((Leg.read sSp (legPtrAt pL slotL)).side = SIDE_LONG →
        (Leg.read sSp (legPtrAt pL slotL)).entryK =
          Percolator.Core.Kernels.Specs.kSideOf (Market.read sSp m) SIDE_LONG) ∧
      ((Leg.read sSp (legPtrAt pS slotS)).side = SIDE_SHORT →
        (Leg.read sSp (legPtrAt pS slotS)).entryK =
          Percolator.Core.Kernels.Specs.kSideOf (Market.read sSp m) SIDE_SHORT) := by
    intro ext' u' hStSp
    constructor
    · intro hSL
      have hne : (Leg.read sS1 (legPtrAt pL slotL)).side ≠ SIDE_FLAT := by
        rw [← hLSp, hSL]
        decide
      have hpos : 0 < (Leg.read sS1 (legPtrAt pL slotL)).rawBasis.toNat := by
        have w := hStSp.2.1 slotL hiL
        have hrb : (Leg.read sSp (legPtrAt pL slotL)).rawBasis ≠ 0 := fun e => by
          have := w.2.1.mpr e
          rw [hSL] at this
          cases this
        rw [hLSp] at hrb
        exact Nat.pos_of_ne_zero fun e => hrb (UInt64.toNat_inj.mp e)
      have hK := rLP1.2 hne hpos
      rw [← hLSp, hSL] at hK
      have hKL : (Market.read sSp m).kLong = (Market.read sS1 m).kLong :=
        hPresSpr.1.1.2.2.2.1.trans rS2.1
      simpa only [Percolator.Core.Kernels.Specs.kSideOf, beq_self_eq_true, ↓reduceIte, hKL] using hK
    · intro hSS
      have hne : (Leg.read sS2 (legPtrAt pS slotS)).side ≠ SIDE_FLAT := by
        rw [← hSSp, hSS]
        decide
      have hpos : 0 < (Leg.read sS2 (legPtrAt pS slotS)).rawBasis.toNat := by
        have w := hStSp.2.2 slotS hiS
        have hrb : (Leg.read sSp (legPtrAt pS slotS)).rawBasis ≠ 0 := fun e => by
          have := w.2.1.mpr e
          rw [hSS] at this
          cases this
        rw [hSSp] at hrb
        exact Nat.pos_of_ne_zero fun e => hrb (UInt64.toNat_inj.mp e)
      have hK := rLP2.2 hne hpos
      rw [← hSSp, hSS] at hK
      have hKS : (Market.read sSp m).kShort = (Market.read sS2 m).kShort :=
        hPresSpr.1.1.2.2.2.2.1
      simpa only [Percolator.Core.Kernels.Specs.kSideOf, show (SIDE_SHORT == SIDE_LONG) = false by decide,
        Bool.false_eq_true, ↓reduceIte, hKS] using hK
  exact (mode0_tail_step (pid := pid) (c := c) (mk := mk) qf hiL hiS hRoomSp hQ
    (hPresSpr.1.2.2.2.2.1.trans hStS2)
    hActL_Sp hMkL_Sp hSideL_Sp hActS_Sp hMkS_Sp hSideS_Sp hSetSp h).2
#print axioms mode0_debt
end Percolator.Verify.TypedResolveDebtTradeCoreB
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtTradeCoreB."
