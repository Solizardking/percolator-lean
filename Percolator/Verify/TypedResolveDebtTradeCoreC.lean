import Percolator.Verify.TypedResolveDebtTradeCoreC0
import Percolator.Verify.TypedResolveDebtTradeCoreB
/-! Main module `TypedResolveDebtTradeCoreC` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtTradeCoreC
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
open TypedResolveDebtTradeCoreA TypedResolveDebtTradeCoreB
open Percolator.Verify.TypedResolveDebtTradeCoreC0
export Percolator.Verify.TypedResolveDebtTradeCoreC0 (bilat_mk_pres mode1_im_jp mode1_suffix_stack
  mode1_suffix_debt)
theorem mode1_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS args mktKey : Ptr}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (ctx : MktKeyCtx pid c mk d m pL pS mktKey)
    (room : StackRoom s 1056) (hm : s.readU8 (args + TradeArgs.modeOff) = 1)
    (hKeyPtr : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (h : tradeCore d m pL pS args s = .ok () t) :
    StackStep s t 1056 ∧ TradeDebtStep pid c mk m pL pS s t := by
  have hHi := room.2
  have hLo := room.1
  unfold tradeCore at h
  svm_symexec h 13 using [step_clock]
  have memClk := hframe.to_memStackOr hHi
  have hStClk := hstack
  have hHi1 : s₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hStClk.2 hHi
  have hKeyS1 : readPubkey s₁ mktKey = mk :=
    (ctx.read_pres (memClk.weaken fun _ hf => hf.elim)).trans hKeyRd
  have dClk : TradeDebtStep pid c mk m pL pS s s₁ := stack_debt_step qf hHi hframe
  have hNotRes : (Market.read s₁ m).status ≠ STATUS_RESOLVED := by
    rw [mkt_eq_of_memStackOr_avoid qf.pfL memClk fun _ hf => hf.elim]
    rcases hreq_1 with h1 | h2
    · change s.readU8 (m + Market.statusOff) ≠ STATUS_RESOLVED
      rw [h1]
      decide
    · change s.readU8 (m + Market.statusOff) ≠ STATUS_RESOLVED
      rw [h2]
      decide
  clear hF₁ hframe hstack
  obtain ⟨slotL, sF1, hFindL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hEqF1, hFirstL⟩ := findLegLoop_spec pL _ 0 slotL s₁ sF1 hFindL
  subst sF1
  obtain ⟨slotS, sF2, hFindS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hEqF2, hFirstS⟩ := findLegLoop_spec pS _ 0 slotS s₁ sF2 hFindS
  subst sF2
  svm_symexec h 1
  have hiL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_2.1
  have hiS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_2.2
  have hActL0 : (Leg.read s₁ (legPtrAt pL slotL)).active ≠ 0 :=
    hFirstL.elim (·.2.2.1.1) fun bad => absurd (bad.1 ▸ hreq_2.1) (by decide)
  have hActS0 : (Leg.read s₁ (legPtrAt pS slotS)).active ≠ 0 :=
    hFirstS.elim (·.2.2.1.1) fun bad => absurd (bad.1 ▸ hreq_2.2) (by decide)
  rw [hKeyPtr] at h
  obtain ⟨⟨⟩, sRm1, hRmL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hMkL0, hEqRm1⟩ := (Leg.require_market_ok_iff ..).mp hRmL
  subst sRm1
  obtain ⟨⟨⟩, sRm2, hRmS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hMkS0, hEqRm2⟩ := (Leg.require_market_ok_iff ..).mp hRmS
  subst sRm2
  have hMkL : (Leg.read s₁ (legPtrAt pL slotL)).market = mk := hMkL0.trans hKeyS1
  have hMkS : (Leg.read s₁ (legPtrAt pS slotS)).market = mk := hMkS0.trans hKeyS1
  svm_symexec h
  have hSideL0 : (Leg.read s₁ (legPtrAt pL slotL)).side = SIDE_LONG := hreq_3.1
  have hSideS0 : (Leg.read s₁ (legPtrAt pS slotS)).side = SIDE_SHORT := hreq_3.2
  obtain ⟨_, sS1, hSetL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sS2, hSetS, h⟩ := (bind_ok_iff ..).mp h
  have hLo1 : 56 ≤ s₁.stackSp.toNat := by
    have := hStClk.1
    omega
  obtain ⟨stS1, dS1, hLP1, hS_S1⟩ :=
    settle_debt_step (pid := pid) (c := c) (mk := mk) qf hiL ⟨hLo1, hHi1⟩ hActL0 hMkL hSetL
  have hHiS1 : sS1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stS1.2 hHi1
  have hLoS1 : 56 ≤ sS1.stackSp.toNat := by
    have := hStClk.1
    have := stS1.1
    omega
  obtain ⟨stS2, dS2', hLP2, hL_S2⟩ :=
    settle_debt_step (pid := pid) (c := c) (mk := mk) qf.swap hiS ⟨hLoS1, hHiS1⟩
      (hS_S1 slotS hiS ▸ hActS0) (hS_S1 slotS hiS ▸ hMkS) hSetS
  have dS2 := dS2'.swap
  have hNotRes2 : (Market.read sS2 m).status ≠ STATUS_RESOLVED := by
    have h1 := (settle_step_side_helper qf hiL ⟨hLo1, hHi1⟩ hActL0 hSetL).1
    have h2 := (settle_step_side_helper qf.swap hiS ⟨hLoS1, hHiS1⟩ (hS_S1 slotS hiS ▸ hActS0) hSetS).1
    rw [h2, h1]
    exact hNotRes
  have hHiS2 : sS2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stS2.2 hHiS1
  have hLoS2 : 480 ≤ sS2.stackSp.toNat := by
    have := hStClk.1
    have := stS1.1
    have := stS2.1
    omega
  svm_symexec h 8 using [sideCap_rule]
  have memC := hframe.to_memStackOr hHiS2
  have hMC : Market.read sS2₂ m = Market.read sS2 m := mkt_eq_of_memStackOr_avoid qf.pfL memC fun _ hf => hf.elim
  have hLC := legs_eq_of_memStackOr_avoid qf.pfL memC fun _ hf => hf.elim
  have hSC := legs_eq_of_memStackOr_avoid qf.pfS memC fun _ hf => hf.elim
  have dCap : TradeDebtStep pid c mk m pL pS sS2 sS2₂ := stack_debt_step qf hHiS2 hframe
  obtain ⟨⟨⟩, sB, hBilat, h⟩ := (bind_ok_iff ..).mp h
  have hRoomC : StackRoom sS2₂ 112 := ⟨by
      have := hstack.1
      omega,
    Nat.le_trans hstack.2 hHiS2⟩
  have hBndL := sideCapAndRedU64_bounds ⟨by omega, hHiS2⟩ hsideCapAndRedU64
  have hBndS := sideCapAndRedU64_bounds ⟨by
      have := hF₂.spLe
      have := hstack.1
      omega,
    Nat.le_trans hF₁.spLe hHiS2⟩ hsideCapAndRedU64_1
  have hActL_S2 : (Leg.read sS2 (legPtrAt pL slotL)).active ≠ 0 :=
    hL_S2 slotL hiL ▸ (settle_step_side_helper qf hiL ⟨hLo1, hHi1⟩ hActL0 hSetL).2
  have hActS_S2 : (Leg.read sS2 (legPtrAt pS slotS)).active ≠ 0 :=
    (settle_step_side_helper qf.swap hiS ⟨hLoS1, hHiS1⟩ (hS_S1 slotS hiS ▸ hActS0) hSetS).2
  obtain ⟨stB, hMkL_B0, hMkS_B0⟩ := bilat_mk_pres qf hiL hiS hRoomC
    (hLC slotL hiL ▸ hActL_S2) (hSC slotS hiS ▸ hActS_S2)
    (by
      rw [hLC slotL hiL]
      exact hBndL.2.1)
    (by
      rw [hSC slotS hiS]
      exact hBndS.2.1) hBilat
  have hRoomB : StackRoom sB 336 := ⟨by
      have := hstack.1
      have := stB.1
      omega,
    Nat.le_trans stB.2 hRoomC.2⟩
  have stSuf : StackStep sB t 336 := mode1_suffix_stack (pid := pid) (c := c) (mk := mk) qf hiL hiS hRoomB h
  have dPre : TradeDebtStep pid c mk m pL pS s sS2₂ := ((dClk.trans dS1).trans dS2).trans dCap
  refine ⟨KernelSpecs.stackStep_mono (((((hStClk.trans stS1).trans stS2).trans hstack).trans stB).trans stSuf)
      (by decide),
    tradeDebtStep_chain dPre (stB.trans stSuf).2 fun ext u0 hStInit => ?_⟩
  have rClk := dClk.step ext u0 hStInit
  have rLP1 := hLP1 ext _ rClk.2.2.2.1
  have rS1 := dS1.step ext _ rClk.2.2.2.1
  have rLP2 := hLP2 ext _ (tradeDebtState_swap rS1.2.2.2.1)
  have rS2 := dS2.step ext _ rS1.2.2.2.1
  have hMkL_S2 : (Leg.read sS2 (legPtrAt pL slotL)).market = mk := by
    rw [hL_S2 slotL hiL, rLP1.1.2.1]
    exact hMkL
  have hMkS_S2 : (Leg.read sS2 (legPtrAt pS slotS)).market = mk := by
    rw [rLP2.1.2.1, hS_S1 slotS hiS]
    exact hMkS
  have hSideL_C : (Leg.read sS2₂ (legPtrAt pL slotL)).side = SIDE_LONG := by
    rw [hLC slotL hiL, hL_S2 slotL hiL, rLP1.1.2.2.2.1]
    exact hSideL0
  have hSideS_C : (Leg.read sS2₂ (legPtrAt pS slotS)).side = SIDE_SHORT := by
    rw [hSC slotS hiS, rLP2.1.2.2.2.1, hS_S1 slotS hiS]
    exact hSideS0
  have hSetL_C : (Leg.read sS2₂ (legPtrAt pL slotL)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read sS2₂ m) SIDE_LONG := by
    have hne : (Leg.read sS1 (legPtrAt pL slotL)).side ≠ SIDE_FLAT := by
      rw [rLP1.1.2.2.2.1, hSideL0]
      decide
    have hpos : 0 < (Leg.read sS1 (legPtrAt pL slotL)).rawBasis.toNat := by
      have w := rS1.2.2.2.1.2.1 slotL hiL
      have hrb : (Leg.read sS1 (legPtrAt pL slotL)).rawBasis ≠ 0 := fun e => hne (w.2.1.mpr e)
      exact Nat.pos_of_ne_zero fun e => hrb (UInt64.toNat_inj.mp e)
    have hK := rLP1.2 hne hpos
    rw [rLP1.1.2.2.2.1, hSideL0] at hK
    rw [hLC slotL hiL, hL_S2 slotL hiL, hMC]
    simpa only [Percolator.Core.Kernels.Specs.kSideOf, beq_self_eq_true, ↓reduceIte, rS2.1] using hK
  have hSetS_C : (Leg.read sS2₂ (legPtrAt pS slotS)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read sS2₂ m) SIDE_SHORT := by
    have hne : (Leg.read sS2 (legPtrAt pS slotS)).side ≠ SIDE_FLAT := by
      rw [rLP2.1.2.2.2.1, hS_S1 slotS hiS, hSideS0]
      decide
    have hpos : 0 < (Leg.read sS2 (legPtrAt pS slotS)).rawBasis.toNat := by
      have w := rS2.2.2.2.1.2.2 slotS hiS
      have hrb : (Leg.read sS2 (legPtrAt pS slotS)).rawBasis ≠ 0 := fun e => hne (w.2.1.mpr e)
      exact Nat.pos_of_ne_zero fun e => hrb (UInt64.toNat_inj.mp e)
    have hK := rLP2.2 hne hpos
    rw [rLP2.1.2.2.2.1, hS_S1 slotS hiS, hSideS0] at hK
    rw [hSC slotS hiS, hMC]
    exact hK
  have dBil := (bilat_debt_step (pid := pid) (c := c) (mk := mk) qf hiL hiS hRoomC
    (by
      rw [hLC slotL hiL, hL_S2 slotL hiL, rLP1.1.1]
      exact hActL0)
    (by
      rw [hLC slotL hiL]
      exact hMkL_S2)
    hSideL_C hSetL_C
    (by
      rw [hSC slotS hiS, rLP2.1.1, hS_S1 slotS hiS]
      exact hActS0)
    (by
      rw [hSC slotS hiS]
      exact hMkS_S2)
    hSideS_C hSetS_C (hMC ▸ hNotRes2) hBilat).2
  have dSuf := (mode1_suffix_debt (pid := pid) (c := c) (mk := mk) qf hiL hiS hRoomB
    (hMkL_B0.trans ((hLC slotL hiL).symm ▸ hMkL_S2))
    (hMkS_B0.trans ((hSC slotS hiS).symm ▸ hMkS_S2)) h).2
  exact dBil.trans dSuf

#print axioms mode1_debt

end Percolator.Verify.TypedResolveDebtTradeCoreC

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtTradeCoreC."
