import Percolator.Verify.TypedResolveDebtTradeCoreD0
import Percolator.Verify.TypedResolveDebtTradeCoreC
/-! Main module `TypedResolveDebtTradeCoreD` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtTradeCoreD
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
open TypedResolveDebtTradeCoreA TypedResolveDebtTradeCoreB TypedResolveDebtTradeCoreC
open Percolator.Verify.TypedResolveDebtTradeCoreD0
export Percolator.Verify.TypedResolveDebtTradeCoreD0 (mode23_oracle_jp mode23_dust_jp mode23_fee_jp
  mode23_spread_jp mode23_seller_im_jp mode23_tail_stack mode23_tail_debt)
theorem mode23_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS args mktKey : Ptr}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (ctx : MktKeyCtx pid c mk d m pL pS mktKey)
    (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (hKeyPtr : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (h : tradeCore d m pL pS args s = .ok () t) :
    StackStep s t 1056 ∧ TradeDebtStep pid c mk m pL pS s t := by
  have hHi := room.2
  have hLo := room.1
  have hm0 : (s.readU8 (args + TradeArgs.modeOff) == 0) = false := by
    rcases hm with h2 | h3
    · rw [h2]
      decide
    · rw [h3]
      decide
  have hm1 : (s.readU8 (args + TradeArgs.modeOff) == 1) = false := by
    rcases hm with h2 | h3
    · rw [h2]
      decide
    · rw [h3]
      decide
  have hm23 : (s.readU8 (args + TradeArgs.modeOff) == 2 ||
      s.readU8 (args + TradeArgs.modeOff) == 3) = true := by
    rcases hm with h2 | h3
    · rw [h2]
      decide
    · rw [h3]
      decide
  unfold tradeCore at h
  svm_symexec h 14 using [step_clock]
  have memClk := hframe.to_memStackOr hHi
  have hStClk := hstack
  have hHi1 : s₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hStClk.2 hHi
  have dClk : TradeDebtStep pid c mk m pL pS s s₁ := stack_debt_step qf hHi hframe
  clear hF₁ hframe hstack
  obtain ⟨sOr, frOr, stOr, h⟩ := mode23_oracle_jp ⟨by
      have := hStClk.1
      omega, hHi1⟩ h
  have memOr := frOr.to_memStackOr hHi1
  have hHiOr : sOr.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stOr.2 hHi1
  have hKeyOr : readPubkey sOr mktKey = mk :=
    (ctx.read_pres (memOr.weaken fun _ hf => hf.elim)).trans
      ((ctx.read_pres (memClk.weaken fun _ hf => hf.elim)).trans hKeyRd)
  have dOr : TradeDebtStep pid c mk m pL pS s₁ sOr := stack_debt_step qf hHi1 frOr
  svm_symexec h 3
  obtain ⟨slotSell, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hEqF, hFirst⟩ := findLegLoop_spec pL _ 0 slotSell sOr sF hFind
  subst sF
  svm_symexec h 1
  have hiSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_3
  have hActSell0 : (Leg.read sOr (legPtrAt pL slotSell)).active ≠ 0 :=
    hFirst.elim (·.2.2.1.1) fun bad => absurd (bad.1 ▸ hreq_3) (by decide)
  rw [hKeyPtr] at h
  obtain ⟨⟨⟩, sRm, hRm, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hMkSell0, hEqRm⟩ := (Leg.require_market_ok_iff ..).mp hRm
  subst sRm
  have hMkSell : (Leg.read sOr (legPtrAt pL slotSell)).market = mk := hMkSell0.trans hKeyOr
  svm_symexec h
  have hSideSell0 : (Leg.read sOr (legPtrAt pL slotSell)).side =
      if s.readU8 (args + TradeArgs.modeOff) == 2 then SIDE_LONG else SIDE_SHORT := by
    simpa only [Leg.read, beq_iff_eq] using hreq_4
  obtain ⟨slotBuy, sAl, hAl, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨stAl, dAl', hiBuy, hActBuy0, hMkBuy0⟩ :=
    alloc_debt_step qf.swap hHiOr ctx.disjS ctx.nw hKeyOr ctx.live hAl
  have dAl := dAl'.swap
  have hL_Al : Leg.read sAl (legPtrAt pL slotSell) = Leg.read sOr (legPtrAt pL slotSell) :=
    legs_eq_of_memStackOr_avoid qf.pfL
      ((findOrAllocLegSlot_pres qf.pfS mktKey _ hAl).2.2.2.2.2.1.to_memStackOr hHiOr)
      (fun x hs hl => not_inSpan_of_spansDisjoint qf.disjLS hs hl) slotSell hiSell
  svm_symexec h
  have hSideBuy0 : (Leg.read sAl (legPtrAt pS slotBuy)).side = SIDE_FLAT ∨
      (Leg.read sAl (legPtrAt pS slotBuy)).side =
        if s.readU8 (args + TradeArgs.modeOff) == 2 then SIDE_LONG else SIDE_SHORT := by
    simpa only [Leg.read, beq_iff_eq] using hreq_5
  obtain ⟨_, sS1, hSetSell, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sS2, hSetBuy, h⟩ := (bind_ok_iff ..).mp h
  have hHiAl : sAl.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stAl.2 hHiOr
  have hLoAl : 56 ≤ sAl.stackSp.toNat := by
    have := hStClk.1
    have := stOr.1
    have := stAl.1
    omega
  obtain ⟨stS1, dS1, hLP1, hS_S1⟩ :=
    settle_debt_step (pid := pid) (c := c) (mk := mk) qf hiSell ⟨hLoAl, hHiAl⟩
      (hL_Al ▸ hActSell0) (hL_Al ▸ hMkSell) hSetSell
  have hHiS1 : sS1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stS1.2 hHiAl
  have hLoS1 : 56 ≤ sS1.stackSp.toNat := by
    have := hStClk.1
    have := stOr.1
    have := stAl.1
    have := stS1.1
    omega
  obtain ⟨stS2, dS2', hLP2, hL_S2⟩ :=
    settle_debt_step (pid := pid) (c := c) (mk := mk) qf.swap hiBuy ⟨hLoS1, hHiS1⟩
      (hS_S1 slotBuy hiBuy ▸ hActBuy0) (hS_S1 slotBuy hiBuy ▸ hMkBuy0) hSetBuy
  have dS2 := dS2'.swap
  have hHiS2 : sS2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans stS2.2 hHiS1
  have hLoS2 : 800 ≤ sS2.stackSp.toNat := by
    have := hStClk.1
    have := stOr.1
    have := stAl.1
    have := stS1.1
    have := stS2.1
    omega
  svm_symexec h 2 using [sideCap_rule]
  have memCap := hframe.to_memStackOr hHiS2
  have hStCap := hstack
  have dCap : TradeDebtStep pid c mk m pL pS sS2 sS2₁ := stack_debt_step qf hHiS2 hframe
  have hBnd := sideCapAndRedU64_bounds ⟨by omega, hHiS2⟩ hsideCapAndRedU64
  clear hF₁ hframe hstack
  have hHiCap : sS2₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hStCap.2 hHiS2
  obtain ⟨sD, frD, stD, h⟩ := mode23_dust_jp ⟨by
      have := hStCap.1
      omega, hHiCap⟩ h
  have memD := frD.to_memStackOr hHiCap
  have dDust : TradeDebtStep pid c mk m pL pS sS2₁ sD := stack_debt_step qf hHiCap frD
  have hMD : Market.read sD m = Market.read sS2 m :=
    (mkt_eq_of_memStackOr_avoid qf.pfL memD fun _ hf => hf.elim).trans
      (mkt_eq_of_memStackOr_avoid qf.pfL memCap fun _ hf => hf.elim)
  have hLD : ∀ j : UInt64, j.toNat < 8 → Leg.read sD (legPtrAt pL j) = Leg.read sS2 (legPtrAt pL j) := fun j hj =>
    (legs_eq_of_memStackOr_avoid qf.pfL memD (fun _ hf => hf.elim) j hj).trans
      (legs_eq_of_memStackOr_avoid qf.pfL memCap (fun _ hf => hf.elim) j hj)
  have hSD : ∀ j : UInt64, j.toNat < 8 → Leg.read sD (legPtrAt pS j) = Leg.read sS2 (legPtrAt pS j) := fun j hj =>
    (legs_eq_of_memStackOr_avoid qf.pfS memD (fun _ hf => hf.elim) j hj).trans
      (legs_eq_of_memStackOr_avoid qf.pfS memCap (fun _ hf => hf.elim) j hj)
  have hRoomD : StackRoom sD 752 := ⟨by
      have := hStCap.1
      have := stD.1
      omega,
    Nat.le_trans stD.2 hHiCap⟩
  have hActSell_D : (Leg.read sD (legPtrAt pL slotSell)).active ≠ 0 := by
    rw [hLD slotSell hiSell, hL_S2 slotSell hiSell]
    exact (settle_step_side_helper qf hiSell ⟨hLoAl, hHiAl⟩ (hL_Al ▸ hActSell0) hSetSell).2
  have hActBuy_D : (Leg.read sD (legPtrAt pS slotBuy)).active ≠ 0 := by
    rw [hSD slotBuy hiBuy]
    exact (settle_step_side_helper qf.swap hiBuy ⟨hLoS1, hHiS1⟩ (hS_S1 slotBuy hiBuy ▸ hActBuy0) hSetBuy).2
  have stTail := mode23_tail_stack (pid := pid) (c := c) (mk := mk) qf hiSell hiBuy hRoomD hActSell_D hActBuy_D h
  have dPre : TradeDebtStep pid c mk m pL pS s sD :=
    (((((dClk.trans dOr).trans dAl).trans dS1).trans dS2).trans dCap).trans dDust
  refine ⟨KernelSpecs.stackStep_mono
      (((((((hStClk.trans stOr).trans stAl).trans stS1).trans stS2).trans hStCap).trans stD).trans stTail)
      (by decide),
    tradeDebtStep_chain dPre stTail.2 fun ext u0 hStInit => ?_⟩
  have rClk := dClk.step ext u0 hStInit
  have rOr := dOr.step ext _ rClk.2.2.2.1
  have rAl := dAl.step ext _ rOr.2.2.2.1
  have rLP1 := hLP1 ext _ rAl.2.2.2.1
  have rS1 := dS1.step ext _ rAl.2.2.2.1
  have rLP2 := hLP2 ext _ (tradeDebtState_swap rS1.2.2.2.1)
  have rS2 := dS2.step ext _ rS1.2.2.2.1
  have hMkSell_D : (Leg.read sD (legPtrAt pL slotSell)).market = mk := by
    rw [hLD slotSell hiSell, hL_S2 slotSell hiSell, rLP1.1.2.1, hL_Al]
    exact hMkSell
  have hSideSell_D : (Leg.read sD (legPtrAt pL slotSell)).side =
      if s.readU8 (args + TradeArgs.modeOff) == 2 then SIDE_LONG else SIDE_SHORT := by
    rw [hLD slotSell hiSell, hL_S2 slotSell hiSell, rLP1.1.2.2.2.1, hL_Al]
    exact hSideSell0
  have hMkBuy_D : (Leg.read sD (legPtrAt pS slotBuy)).market = mk := by
    rw [hSD slotBuy hiBuy, rLP2.1.2.1, hS_S1 slotBuy hiBuy]
    exact hMkBuy0
  have hSideBuy_D : (Leg.read sD (legPtrAt pS slotBuy)).side = SIDE_FLAT ∨
      (Leg.read sD (legPtrAt pS slotBuy)).side =
        if s.readU8 (args + TradeArgs.modeOff) == 2 then SIDE_LONG else SIDE_SHORT := by
    rw [hSD slotBuy hiBuy, rLP2.1.2.2.2.1, hS_S1 slotBuy hiBuy]
    exact hSideBuy0
  have hSetSell_D : (Leg.read sD (legPtrAt pL slotSell)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read sD m)
        (if s.readU8 (args + TradeArgs.modeOff) == 2 then SIDE_LONG else SIDE_SHORT) := by
    have hne : (Leg.read sS1 (legPtrAt pL slotSell)).side ≠ SIDE_FLAT := by
      rw [rLP1.1.2.2.2.1, hL_Al, hSideSell0]
      split
      · decide
      · decide
    have hpos : 0 < (Leg.read sS1 (legPtrAt pL slotSell)).rawBasis.toNat := by
      have w := rS1.2.2.2.1.2.1 slotSell hiSell
      have hrb : (Leg.read sS1 (legPtrAt pL slotSell)).rawBasis ≠ 0 := fun e => hne (w.2.1.mpr e)
      exact Nat.pos_of_ne_zero fun e => hrb (UInt64.toNat_inj.mp e)
    have hK := rLP1.2 hne hpos
    rw [rLP1.1.2.2.2.1, hL_Al, hSideSell0] at hK
    rw [hLD slotSell hiSell, hL_S2 slotSell hiSell, hMD]
    unfold Percolator.Core.Kernels.Specs.kSideOf at hK ⊢
    rw [rS2.1, rS2.2.1]
    exact hK
  have hSetBuy_D : (Leg.read sD (legPtrAt pS slotBuy)).side =
        (if s.readU8 (args + TradeArgs.modeOff) == 2 then SIDE_LONG else SIDE_SHORT) →
      (Leg.read sD (legPtrAt pS slotBuy)).entryK =
        Percolator.Core.Kernels.Specs.kSideOf (Market.read sD m)
          (if s.readU8 (args + TradeArgs.modeOff) == 2 then SIDE_LONG else SIDE_SHORT) := by
    intro hSb
    have hSb2 : (Leg.read sS2 (legPtrAt pS slotBuy)).side =
        if s.readU8 (args + TradeArgs.modeOff) == 2 then SIDE_LONG else SIDE_SHORT := by
      rwa [← hSD slotBuy hiBuy]
    have hne : (Leg.read sS2 (legPtrAt pS slotBuy)).side ≠ SIDE_FLAT := by
      rw [hSb2]
      split
      · decide
      · decide
    have hpos : 0 < (Leg.read sS2 (legPtrAt pS slotBuy)).rawBasis.toNat := by
      have w := rS2.2.2.2.1.2.2 slotBuy hiBuy
      have hrb : (Leg.read sS2 (legPtrAt pS slotBuy)).rawBasis ≠ 0 := fun e => hne (w.2.1.mpr e)
      exact Nat.pos_of_ne_zero fun e => hrb (UInt64.toNat_inj.mp e)
    have hK := rLP2.2 hne hpos
    rw [hSb2] at hK
    rw [hSD slotBuy hiBuy, hMD]
    exact hK
  exact mode23_tail_debt (pid := pid) (c := c) (mk := mk) qf hiSell hiBuy hRoomD
    hBnd.1 (hLD slotSell hiSell ▸ hBnd.2.1) hActSell_D hMkSell_D hSideSell_D hSetSell_D
    hActBuy_D hMkBuy_D hSideBuy_D hSetBuy_D h

#print axioms mode23_debt

end Percolator.Verify.TypedResolveDebtTradeCoreD

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtTradeCoreD."
