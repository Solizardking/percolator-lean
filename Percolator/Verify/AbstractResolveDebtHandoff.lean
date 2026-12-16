import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtHandoffTail
import LeanSVM.Verify.Hygiene
/-!
# Debt step of `tradeCore` in `mode = 2 / 3` from its one-time factorization (Issue #171)

`mode23_debt` has the statement of the legacy `AbstractResolveDebtNettedTop.mode23_debt`, but is
derived from `tradeCore_handoff_run` without unfolding `tradeCore`: each link of the
`TradeHandoffRun` is consumed by a per-kernel debt rule applied to that link's run equation, and
the tail by `handoff_tail_debt`.
-/
namespace Percolator.Verify.AbstractResolveDebtHandoff
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs AbstractTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open AbstractPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtRawDeltaA AbstractResolveDebtRawDelta
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeRulesB
open AbstractResolveDebtTradeRulesC AbstractResolveDebtTradeRulesD
open AbstractResolveDebtTradeRulesE AbstractResolveDebtTradeRulesF
open AbstractResolveDebtTradeCoreA AbstractResolveDebtTradeCoreB0
open AbstractExactCoreSpecTradeHandoffSteps AbstractExactCoreSpecTradeHandoffStep AbstractResolveDebtHandoffTail

/-- The handed-off side is never flat. -/
theorem hoSide_ne_flat (mode : UInt8) : hoSide mode ≠ SIDE_FLAT := by
  intro h
  unfold hoSide at h
  split at h
  · exact nomatch h
  · exact nomatch h

/-- A stack-only step is a trade debt step. -/
theorem debt_of_stack {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {u v : SvmState} {k : Nat} (ok : StepOK u v k) : TradeDebtStep pid c mk m pL pS u v :=
  have p := pres_of_stack qf ok.2.1
  TradeDebtStep.of_pres p.1 p.2.1 p.2.2 ok.1.2

/-- `tradeCore` in `mode = 2 / 3` is a trade debt step within 1056 bytes of stack (statement of the
    legacy `AbstractResolveDebtNettedTop.mode23_debt`). -/
theorem mode23_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS args mktKey : Ptr}
    {s t : SvmState} (qf : QuadFrame d m pL pS) (ctx : MktKeyCtx pid c mk d m pL pS mktKey)
    (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (hKeyPtr : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey)
    (hKeyRd : readPubkey s mktKey = mk)
    (h : tradeCore d m pL pS args s = .ok () t) :
    StackStep s t 1056 ∧ TradeDebtStep pid c mk m pL pS s t := by
  obtain ⟨x, run, rooms⟩ := tradeCore_handoff_run qf room hm rfl hKeyPtr rfl rfl rfl h
  have hHi := room.2
  have memClk : MemStackOr s x.s1 (fun _ => False) := run.clockStep.2.1.to_memStackOr hHi
  have dClk : TradeDebtStep pid c mk m pL pS s x.s1 :=
    stack_debt_step qf hHi ⟨run.clockStep.2.1, run.clockStep.1.2, run.clockStep.2.2⟩
  have hKey1 : readPubkey x.s1 mktKey = mk := (ctx.read_pres (memClk.weaken fun _ hf => hf.elim)).trans hKeyRd
  have hiSell := run.sellLt
  have hActSell0 : (Leg.read x.s1 (legPtrAt pL x.slotSell)).active ≠ 0 :=
    (findLegLoop_spec _ _ _ _ _ _ run.find).2.elim (·.2.2.1.1) fun bad => absurd (bad.1 ▸ hiSell) (by decide)
  have hMkSell : (Leg.read x.s1 (legPtrAt pL x.slotSell)).market = mk := run.sellKey.trans hKey1
  have hSideSell0 := run.sellSide
  obtain ⟨stAl, dAl', hiBuy, hActBuy0, hMkBuy0⟩ :=
    alloc_debt_step qf.swap rooms.r1.2 ctx.disjS ctx.nw hKey1 ctx.live run.alloc
  have dAl := dAl'.swap
  have hL_Al : Leg.read x.sAl (legPtrAt pL x.slotSell) = Leg.read x.s1 (legPtrAt pL x.slotSell) :=
    legs_eq_of_memStackOr_avoid qf.pfL
      ((findOrAllocLegSlot_pres qf.pfS mktKey _ run.alloc).2.2.2.2.2.1.to_memStackOr rooms.r1.2)
      (fun x hs hl => not_inSpan_of_spansDisjoint qf.disjLS hs hl) x.slotSell hiSell
  have hSideBuy0 := run.buySide
  have rAl56 : StackRoom x.sAl 56 := rooms.rAl.mono (by decide)
  have rS156 : StackRoom x.sS1 56 := rooms.rS1.mono (by decide)
  obtain ⟨stS1, dS1, hLP1, hS_S1⟩ :=
    settle_debt_step (pid := pid) (c := c) (mk := mk) qf hiSell rAl56
      (hL_Al ▸ hActSell0) (hL_Al ▸ hMkSell) run.settleSell
  obtain ⟨stS2, dS2', hLP2, hL_S2⟩ :=
    settle_debt_step (pid := pid) (c := c) (mk := mk) qf.swap hiBuy rS156
      (hS_S1 x.slotBuy hiBuy ▸ hActBuy0) (hS_S1 x.slotBuy hiBuy ▸ hMkBuy0) run.settleBuy
  have dS2 := dS2'.swap
  have dCap : TradeDebtStep pid c mk m pL pS x.sS2 x.sCap := debt_of_stack qf run.capStep
  have dDust : TradeDebtStep pid c mk m pL pS x.sCap x.sD := debt_of_stack qf run.dustStep
  have memD : MemStackOr x.sS2 x.sD (fun _ => False) := run.capStep.2.1.trans_same run.dustStep.2.1
  have hMD : Market.read x.sD m = Market.read x.sS2 m :=
    mkt_eq_of_memStackOr_avoid qf.pfL memD fun _ hf => hf.elim
  have hLD : ∀ j : UInt64, j.toNat < 8 → Leg.read x.sD (legPtrAt pL j) = Leg.read x.sS2 (legPtrAt pL j) :=
    legs_eq_of_memStackOr_avoid qf.pfL memD fun _ hf => hf.elim
  have hSD : ∀ j : UInt64, j.toNat < 8 → Leg.read x.sD (legPtrAt pS j) = Leg.read x.sS2 (legPtrAt pS j) :=
    legs_eq_of_memStackOr_avoid qf.pfS memD fun _ hf => hf.elim
  have hActSell_D : (Leg.read x.sD (legPtrAt pL x.slotSell)).active ≠ 0 := by
    rw [hLD x.slotSell hiSell, hL_S2 x.slotSell hiSell]
    exact (settle_step_side_helper qf hiSell rAl56 (hL_Al ▸ hActSell0) run.settleSell).2
  have hActBuy_D : (Leg.read x.sD (legPtrAt pS x.slotBuy)).active ≠ 0 := by
    rw [hSD x.slotBuy hiBuy]
    exact (settle_step_side_helper qf.swap hiBuy rS156 (hS_S1 x.slotBuy hiBuy ▸ hActBuy0) run.settleBuy).2
  have dPre : TradeDebtStep pid c mk m pL pS s x.sD :=
    ((((dClk.trans dAl).trans dS1).trans dS2).trans dCap).trans dDust
  refine ⟨rooms.total, tradeDebtStep_chain dPre rooms.tail.2 fun ext u0 hStInit => ?_⟩
  have rClk := dClk.step ext u0 hStInit
  have rAl := dAl.step ext _ rClk.2.2.2.1
  have rLP1 := hLP1 ext _ rAl.2.2.2.1
  have rS1 := dS1.step ext _ rAl.2.2.2.1
  have rLP2 := hLP2 ext _ (tradeDebtState_swap rS1.2.2.2.1)
  have rS2 := dS2.step ext _ rS1.2.2.2.1
  have hMkSell_D : (Leg.read x.sD (legPtrAt pL x.slotSell)).market = mk := by
    rw [hLD x.slotSell hiSell, hL_S2 x.slotSell hiSell, rLP1.1.2.1, hL_Al]
    exact hMkSell
  have hSideSell_D : (Leg.read x.sD (legPtrAt pL x.slotSell)).side = hoSide (s.readU8 (args + TradeArgs.modeOff)) := by
    rw [hLD x.slotSell hiSell, hL_S2 x.slotSell hiSell, rLP1.1.2.2.2.1, hL_Al]
    exact hSideSell0
  have hMkBuy_D : (Leg.read x.sD (legPtrAt pS x.slotBuy)).market = mk := by
    rw [hSD x.slotBuy hiBuy, rLP2.1.2.1, hS_S1 x.slotBuy hiBuy]
    exact hMkBuy0
  have hSideBuy_D : (Leg.read x.sD (legPtrAt pS x.slotBuy)).side = SIDE_FLAT ∨
      (Leg.read x.sD (legPtrAt pS x.slotBuy)).side = hoSide (s.readU8 (args + TradeArgs.modeOff)) := by
    rw [hSD x.slotBuy hiBuy, rLP2.1.2.2.2.1, hS_S1 x.slotBuy hiBuy]
    exact hSideBuy0
  have hSetSell_D : (Leg.read x.sD (legPtrAt pL x.slotSell)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read x.sD m) (hoSide (s.readU8 (args + TradeArgs.modeOff))) := by
    have hne : (Leg.read x.sS1 (legPtrAt pL x.slotSell)).side ≠ SIDE_FLAT := by
      rw [rLP1.1.2.2.2.1, hL_Al, hSideSell0]
      exact hoSide_ne_flat _
    have hpos : 0 < (Leg.read x.sS1 (legPtrAt pL x.slotSell)).rawBasis.toNat := by
      have w := rS1.2.2.2.1.2.1 x.slotSell hiSell
      have hrb : (Leg.read x.sS1 (legPtrAt pL x.slotSell)).rawBasis ≠ 0 := fun e => hne (w.2.1.mpr e)
      exact Nat.pos_of_ne_zero fun e => hrb (UInt64.toNat_inj.mp e)
    have hK := rLP1.2 hne hpos
    rw [rLP1.1.2.2.2.1, hL_Al, hSideSell0] at hK
    rw [hLD x.slotSell hiSell, hL_S2 x.slotSell hiSell, hMD]
    unfold Percolator.Core.Kernels.Specs.kSideOf at hK ⊢
    rw [rS2.1, rS2.2.1]
    exact hK
  have hSetBuy_D : (Leg.read x.sD (legPtrAt pS x.slotBuy)).side = hoSide (s.readU8 (args + TradeArgs.modeOff)) →
      (Leg.read x.sD (legPtrAt pS x.slotBuy)).entryK =
        Percolator.Core.Kernels.Specs.kSideOf (Market.read x.sD m) (hoSide (s.readU8 (args + TradeArgs.modeOff))) := by
    intro hSb
    have hSb2 : (Leg.read x.sS2 (legPtrAt pS x.slotBuy)).side = hoSide (s.readU8 (args + TradeArgs.modeOff)) := by
      rwa [← hSD x.slotBuy hiBuy]
    have hne : (Leg.read x.sS2 (legPtrAt pS x.slotBuy)).side ≠ SIDE_FLAT := by
      rw [hSb2]
      exact hoSide_ne_flat _
    have hpos : 0 < (Leg.read x.sS2 (legPtrAt pS x.slotBuy)).rawBasis.toNat := by
      have w := rS2.2.2.2.1.2.2 x.slotBuy hiBuy
      have hrb : (Leg.read x.sS2 (legPtrAt pS x.slotBuy)).rawBasis ≠ 0 := fun e => hne (w.2.1.mpr e)
      exact Nat.pos_of_ne_zero fun e => hrb (UInt64.toNat_inj.mp e)
    have hK := rLP2.2 hne hpos
    rw [hSb2] at hK
    rw [hSD x.slotBuy hiBuy, hMD]
    exact hK
  exact handoff_tail_debt qf run rooms (hLD x.slotSell hiSell ▸ run.capGuards.2.2.2.1) hActSell_D hMkSell_D
    hSideSell_D hSetSell_D hActBuy_D hMkBuy_D hSideBuy_D hSetBuy_D

end Percolator.Verify.AbstractResolveDebtHandoff

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtHandoff."
