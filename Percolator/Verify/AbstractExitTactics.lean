import Percolator.Verify.AbstractReadySim
import Percolator.Verify.AbstractEconPotential

/-!
Reusable tactics and proof-combinator helpers for Sealevel concurrency, `MustExit`,
`ReadySim`, and `EconPotential` telescoping (Issue #193).

Provides:
- `sealevel_diamond`: discharges Sealevel diamond / lock-disjointness goals while leaving
  unknown CPI or shared-state effects visible.
- `must_exit_step`: discharges `MustExit.step` non-interfering / absurd branches while leaving
  resets or stale-attempt obligations visible.
- `ready_sim_step`: discharges `ReadySim` forward/backward steps while leaving guard mismatches
  visible.
- `econ_potential`: unfolds `NoArbitrageStep` / `AlphaGriefRepellentStep`, normalizes `Int` casts,
  and closes linear integer accounting via `omega`.
-/

namespace Percolator.Verify.AbstractExitTactics

open Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractJustMustExit
open Percolator.Verify.AbstractReadySim Percolator.Verify.AbstractEconPotential

/-! ## 1. Sealevel Diamond & Lock-Disjointness Helpers -/

/-- Convenience helper combining `sealevel_diamond` with explicit lock disjointness checks. -/
theorem sealevel_diamond_of_disjoint {ActorId AccountId IxPayload Val : Type}
    {lts : SealevelLts (AccountId → Val) ActorId AccountId IxPayload}
    (hRes : ResourceConstrained lts) {s s₁ s₂ : AccountId → Val}
    {a₁ a₂ : SealevelAction ActorId AccountId IxPayload}
    (hD₁₂ : DisjointLocks a₁.writes (a₂.reads ++ a₂.writes))
    (hD₂₁ : DisjointLocks a₂.writes (a₁.reads ++ a₁.writes))
    (h₁ : lts.step s a₁ s₁) (h₂ : lts.step s a₂ s₂) :
    ∃ sJoin, LtsStep lts.step s₁ a₂ sJoin ∧ LtsStep lts.step s₂ a₁ sJoin :=
  sealevel_diamond hRes ⟨not_interferes_iff.mpr hD₁₂, not_interferes_iff.mpr hD₂₁⟩ h₁ h₂

/-- Close `Independent` / `DisjointLocks` / `¬ Interferes` goals when lock sets are concrete. -/
syntax "sealevel_diamond" : tactic
macro_rules
  | `(tactic| sealevel_diamond) => `(tactic|
    first
      | exact sealevel_diamond_of_disjoint ‹_› (by decide) (by decide) ‹_› ‹_›
      | apply sealevel_diamond
      | (simp only [Independent, Interferes, Classical.not_not, DisjointLocks, List.mem_append]
         try decide))

/-! ## 2. `MustExit` Step & Branch Discharge Helpers -/

/-- Helper packaging a `MustExit.step` transition from separated non-interfering and
    interfering obligations. -/
theorem mustExit_step_split {State ActorId AccountId IxPayload : Type}
    {lts : SealevelLts State ActorId AccountId IxPayload}
    {u : ActorId} {μ κ : State → Nat}
    {honestAct : State → SealevelAction ActorId AccountId IxPayload}
    {Goal : State → Prop} {s : State}
    (hNotGoal : ¬ Goal s)
    (hActor : (honestAct s).actor = u)
    (hEn : Enabled lts s (honestAct s))
    (hDrop : ∀ s_u, lts.step s (honestAct s) s_u → μ s_u < μ s)
    (hNoInt : ∀ a_E s_E, lts.step s a_E s_E → ¬ Interferes a_E (honestAct s) →
      Enabled lts s_E (honestAct s) ∧ μ s_E ≤ μ s ∧ κ s_E ≤ κ s ∧ honestAct s_E = honestAct s)
    (hInt : ∀ a_E s_E, lts.step s a_E s_E → Interferes a_E (honestAct s) → LexDec μ κ s_E s) :
    MustExit lts u μ κ honestAct Goal s :=
  .step hNotGoal hActor hEn hDrop fun a_E s_E hStep =>
    ⟨hNoInt a_E s_E hStep, hInt a_E s_E hStep⟩

/-- Split `MustExit.step` goals and auto-close trivial non-interfering/latched arithmetic. -/
syntax "must_exit_step" : tactic
macro_rules
  | `(tactic| must_exit_step) => `(tactic|
    first
      | apply mustExit_step_split
      | (simp only [Interferes, Classical.not_not, DisjointLocks, LexDec]
         try omega)
      | omega)

/-! ## 3. `ReadySim` Step Helpers -/

/-- Single-step helper for functional simulation `s ↦ proj s`. -/
theorem readySim_of_functional {S_c S_a ActorId AccountId IxPayload : Type}
    {P : SealevelLts S_c ActorId AccountId IxPayload}
    {Q : SealevelLts S_a ActorId AccountId IxPayload}
    {Honest : SealevelAction ActorId AccountId IxPayload → Prop}
    (proj : S_c → S_a)
    (hFwd : ∀ sc sc' a, P.step sc a sc' → Q.step (proj sc) a (proj sc'))
    (hBwd : ∀ sc a, Honest a → Enabled Q (proj sc) a → Enabled P sc a) :
    ReadySim P Q Honest (fun sc sa => sa = proj sc) where
  fwd := fun sc sc' _ a hEq hStep => by
    subst hEq
    exact ⟨proj sc', .mk (hFwd sc sc' a hStep), rfl⟩
  bwd_enabled := fun sc _ a hEq hHon hEn => by
    subst hEq
    exact hBwd sc a hHon hEn

/-- Construct `LtsStep` / functional `ReadySim` step goals cleanly. -/
syntax "ready_sim_step" : tactic
macro_rules
  | `(tactic| ready_sim_step) => `(tactic|
    first
      | exact ⟨_, .mk ‹_›, rfl⟩
      | (refine ⟨_, .mk ?_, rfl⟩)
      | apply readySim_of_functional)

/-! ## 4. Economic Potential (`EconPotential`) Helpers -/

/-- Close `NoArbitrageStep` goals from an integer conservation bound. -/
theorem noArbitrage_of_le {State : Type} {wealthC phi : State → Int} {s s' : State}
    (h : wealthC s' + phi s' ≤ wealthC s + phi s) :
    NoArbitrageStep wealthC phi s s' := by
  unfold NoArbitrageStep
  omega

/-- Close `AlphaGriefRepellentStep` with `α = 1, β = 0` from value/wealth inequality. -/
theorem unitGriefRepellent_of_le {State : Type} {wealthC valU : State → Int} {μ : State → Nat}
    {cost : Nat} {s s' : State}
    (h : valU s - valU s' ≤ (cost : Int) + (wealthC s - wealthC s')) :
    AlphaGriefRepellentStep wealthC valU μ 1 0 cost s s' := by
  unfold AlphaGriefRepellentStep
  omega

/-- Unfold economic potential predicates, normalize integer casts, and close via `omega`. -/
syntax "econ_potential" : tactic
macro_rules
  | `(tactic| econ_potential) => `(tactic|
    first
      | (unfold NoArbitrageStep
         try dsimp only
         try omega)
      | (unfold AlphaGriefRepellentStep
         try dsimp only
         try omega)
      | (apply noArbitrage_of_le
         try omega))

/-! ## 5. Tactic Sanity Tests -/

private def tActA : SealevelAction Nat Nat Nat :=
  { actor := 1, reads := [0], writes := [1], cost := 1, deltaVal := fun _ => 0, payload := 0 }

private def tActB : SealevelAction Nat Nat Nat :=
  { actor := 2, reads := [0], writes := [2], cost := 1, deltaVal := fun _ => 0, payload := 0 }

theorem exitTactics_witness :
    Independent tActA tActB ∧
    NoArbitrageStep (fun n : Nat => (n : Int)) (fun n : Nat => -((n : Int))) 3 4 := by
  refine ⟨?_, ?_⟩
  · sealevel_diamond
  · econ_potential

end Percolator.Verify.AbstractExitTactics

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExitTactics."
