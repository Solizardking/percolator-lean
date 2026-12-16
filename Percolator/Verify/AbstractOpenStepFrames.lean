import Percolator.Verify.AbstractOpenStepFields

/-!
# State-level frames shared by the open-step equity proofs

The leg-slot well-formedness invariant `InactiveLegsZeroPnl`, the all-legs equality `LegsEq`, stack-only
step frames for both portfolios, and the capital writes that leave every leg slot untouched.
-/

namespace Percolator.Verify.AbstractOpenStepFrames
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractKernelInvPfl
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractCoreExactRules
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.AbstractLiqMode1Helpers2 Percolator.Verify.AbstractOpenStepDefs
open Percolator.Verify.AbstractOpenStepFields

/-- Well-formedness invariant on leg slots: inactive legs hold zero pending `posPnl`, and active
zero-rawBasis legs are `SIDE_FLAT`. True at `initPortfolio` and preserved by every Core op. -/
def InactiveLegsZeroPnl (s : SvmState) (p : Ptr) : Prop :=
  (∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0 →
    (Leg.read s (legPtrAt p j)).posPnl = 0) ∧
  (∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active ≠ 0 →
    (Leg.read s (legPtrAt p j)).rawBasis = 0 → (Leg.read s (legPtrAt p j)).side = SIDE_FLAT)

theorem InactiveLegsZeroPnl.of_legs_eq {s t : SvmState} {p : Ptr}
    (h : InactiveLegsZeroPnl s p)
    (hEq : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    InactiveLegsZeroPnl t p :=
  ⟨fun j hj ha => by
      rw [hEq j hj] at ha ⊢
      exact h.1 j hj ha,
   fun j hj ha hr => by
      rw [hEq j hj] at ha hr ⊢
      exact h.2 j hj ha hr⟩

theorem inactiveZero_of_single_slot {s t : SvmState} {p i : Ptr}
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j))
    (hInact : (Leg.read t (legPtrAt p i)).active = 0 → (Leg.read t (legPtrAt p i)).posPnl = 0)
    (hFlat : (Leg.read t (legPtrAt p i)).active ≠ 0 → (Leg.read t (legPtrAt p i)).rawBasis = 0 →
      (Leg.read t (legPtrAt p i)).side = SIDE_FLAT)
    (hC : InactiveLegsZeroPnl s p) : InactiveLegsZeroPnl t p :=
  ⟨fun j hj ha => by
      by_cases hji : j = i
      · exact hji ▸ hInact (hji ▸ ha)
      · rw [hOth j hj hji] at ha ⊢
        exact hC.1 j hj ha,
   fun j hj ha hr => by
      by_cases hji : j = i
      · exact hji ▸ hFlat (hji ▸ ha) (hji ▸ hr)
      · rw [hOth j hj hji] at ha hr ⊢
        exact hC.2 j hj ha hr⟩

/-- All 8 leg slots of portfolio `p` are unchanged between `s` and `t`. -/
abbrev LegsEq (s t : SvmState) (p : Ptr) : Prop :=
  ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)

theorem pure_step_quad {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hM : MemStackOr s t (fun _ => False)) :
    portfolioEquityState t fL = portfolioEquityState s fL ∧
    portfolioEquityState t fS = portfolioEquityState s fS ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t fL j = legEquityState s fL j) ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t fS j = legEquityState s fS j) ∧
    Market.read t m = Market.read s m ∧
    LegsEq s t fL ∧ LegsEq s t fS ∧
    PortfolioSnap.ofState t fL = PortfolioSnap.ofState s fL ∧
    PortfolioSnap.ofState t fS = PortfolioSnap.ofState s fS := by
  have hL (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfL.vp hj hM (fun _ _ b => b)
  have hS (j : UInt64) (hj : j.toNat < 8) := equity_eq_of_memStackOr qf.pfS.vp hj hM (fun _ _ b => b)
  exact ⟨(hL 0 (by decide)).2.2.1, (hS 0 (by decide)).2.2.1,
    fun j hj => (hL j hj).2.2.2, fun j hj => (hS j hj).2.2.2,
    Market.read_eq_of_memStackOr qf.pfL.vm hM (fun _ _ b => b),
    (hL 0 (by decide)).2.1, (hS 0 (by decide)).2.1,
    PortfolioSnap.ofState_eq_of_parts (hL 0 (by decide)).1 (hL 0 (by decide)).2.1,
    PortfolioSnap.ofState_eq_of_parts (hS 0 (by decide)).1 (hS 0 (by decide)).2.1⟩

theorem quadWall_swap {d m fL fS : Ptr} {s t : SvmState}
    (h : MemStackOr s t (QuadWall d m fS fL)) : MemStackOr s t (QuadWall d m fL fS) :=
  h.weaken fun _ hw => by
    rcases hw with hd | hm | hs | hl
    · exact Or.inl hd
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (Or.inr hs))
    · exact Or.inr (Or.inr (Or.inl hl))

theorem fin8_u64_eq {i : UInt64} (hi : i.toNat < 8) : UInt64.ofNat (⟨i.toNat, hi⟩ : Fin 8).val = i :=
  UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])

theorem fin8_u64_ne {i : UInt64} (hi : i.toNat < 8) {j : Fin 8} (hne : j ≠ ⟨i.toNat, hi⟩) :
    UInt64.ofNat j.val ≠ i := fun heq =>
  hne (Fin.ext (by
    have h1 := congrArg UInt64.toNat heq
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1
    exact h1))

private theorem rule_of {W : Ptr → Prop} {k : Nat} {s s' : SvmState}
    (f : AccountFrameAuto.StepFrame W k s s') : SymExec.SymFrame W s s' ∧ StackStep s s' k :=
  AccountFrameAuto.StepFrame.iff_symFrame.mp f

theorem marginReq_frame {eff mark bps r : UInt64} {s t : SvmState}
    (hlo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : computeMarginReq eff mark bps s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 16 := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [computeMarginReq]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem sideCap_frame {oi rM rL q r : UInt64} {s t : SvmState}
    (hlo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : sideCapAndRedU64 oi rM rL q s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 16 := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [sideCapAndRedU64, proportionalRawRedU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem legCloseCap_frame {rawB oi raw r : UInt64} {s t : SvmState}
    (hlo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : legCloseCap rawB oi raw s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [legCloseCap]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem pure_of_symFrame {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (fr : SymExec.SymFrame (fun _ => False) s t) :
    portfolioEquityState t fL = portfolioEquityState s fL ∧
    portfolioEquityState t fS = portfolioEquityState s fS ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t fL j = legEquityState s fL j) ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t fS j = legEquityState s fS j) ∧
    Market.read t m = Market.read s m ∧
    MemStackOr s t (QuadWall d m fL fS) ∧ LegsEq s t fL ∧ LegsEq s t fS ∧
    PortfolioSnap.ofState t fL = PortfolioSnap.ofState s fL ∧
    PortfolioSnap.ofState t fS = PortfolioSnap.ofState s fS := by
  have hM : MemStackOr s t (fun _ => False) := fr.to_memStackOr hHi
  obtain ⟨hL, hS, hLLe, hLSe, hMk, hLL, hLS, hSnL, hSnS⟩ := pure_step_quad qf hM
  exact ⟨hL, hS, hLLe, hLSe, hMk, hM.weaken fun _ b => b.elim, hLL, hLS, hSnL, hSnS⟩

end Percolator.Verify.AbstractOpenStepFrames

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepFrames."
