import Percolator.Verify.AbstractJustMustExit

/-!
van Glabbeek Ready-Simulation (`ReadySim` / `⊑_RS`), parallel composition congruence, and
universal reflection of `MustExit` from abstract specs down to concrete LTSs (Issue #191).
-/

namespace Percolator.Verify.AbstractReadySim

open Percolator.Verify.AbstractSealevelLts
open Percolator.Verify.AbstractJustMustExit

/-! ## 1. Ready-Simulation (`ReadySim`) -/

/-- van Glabbeek Ready-Simulation `P ⊑_RS[Honest] Q` witnessed by relation `R`:
    1. Forward simulation: every concrete step `P.step sc a sc'` matches an abstract step
       `Q.step sa a sa'` preserving `R`.
    2. Backward enabledness on honest actions: any `Honest` action enabled in `Q` at `sa`
       is enabled in `P` at `sc` (never spuriously refused by concrete guards). -/
structure ReadySim {S_c S_a ActorId AccountId IxPayload : Type}
    (P : SealevelLts S_c ActorId AccountId IxPayload)
    (Q : SealevelLts S_a ActorId AccountId IxPayload)
    (Honest : SealevelAction ActorId AccountId IxPayload → Prop)
    (R : S_c → S_a → Prop) : Prop where
  fwd : ∀ sc sc' sa a, R sc sa → P.step sc a sc' →
    ∃ sa', LtsStep Q.step sa a sa' ∧ R sc' sa'
  bwd_enabled : ∀ sc sa a, R sc sa → Honest a → Enabled Q sa a → Enabled P sc a

/-- Non-vacuous Ready-Simulation refinement `P ⊑_RS[Honest] Q` with initial-state coverage:
    every `InitP` state has a related `InitQ` state in `R` (ruling out `R := fun _ _ => False`). -/
def RefinesRS {S_c S_a ActorId AccountId IxPayload : Type}
    (P : SealevelLts S_c ActorId AccountId IxPayload)
    (Q : SealevelLts S_a ActorId AccountId IxPayload)
    (Honest : SealevelAction ActorId AccountId IxPayload → Prop)
    (InitP : S_c → Prop) (InitQ : S_a → Prop) : Prop :=
  ∃ R, ReadySim P Q Honest R ∧ ∀ s, InitP s → ∃ t, InitQ t ∧ R s t

/-- Pointed Ready-Simulation refinement from explicit initial states `(s₀, t₀)`. -/
def RefinesRSAt {S_c S_a ActorId AccountId IxPayload : Type}
    (P : SealevelLts S_c ActorId AccountId IxPayload)
    (Q : SealevelLts S_a ActorId AccountId IxPayload)
    (Honest : SealevelAction ActorId AccountId IxPayload → Prop)
    (s₀ : S_c) (t₀ : S_a) : Prop :=
  RefinesRS P Q Honest (fun s => s = s₀) (fun t => t = t₀)

/-- Ready-Simulation is reflexive. -/
theorem readySim_refl {S ActorId AccountId IxPayload : Type}
    (P : SealevelLts S ActorId AccountId IxPayload)
    (Honest : SealevelAction ActorId AccountId IxPayload → Prop) :
    ReadySim P P Honest (fun s₁ s₂ => s₁ = s₂) where
  fwd := fun _ sc' sa a hEq hStep => by
    subst hEq
    exact ⟨sc', .mk hStep, rfl⟩
  bwd_enabled := fun sc sa a hEq _ hEn => by
    subst hEq
    exact hEn

/-- Pointed/covered `RefinesRS` is reflexive. -/
theorem refinesRS_refl {S ActorId AccountId IxPayload : Type}
    (P : SealevelLts S ActorId AccountId IxPayload)
    (Honest : SealevelAction ActorId AccountId IxPayload → Prop) (Init : S → Prop) :
    RefinesRS P P Honest Init Init :=
  ⟨fun s₁ s₂ => s₁ = s₂, readySim_refl P Honest, fun s hs => ⟨s, hs, rfl⟩⟩

/-- Ready-Simulation composes transitively (`P ⊑_RS Q → Q ⊑_RS T → P ⊑_RS T`). -/
theorem readySim_trans {S₁ S₂ S₃ ActorId AccountId IxPayload : Type}
    {P : SealevelLts S₁ ActorId AccountId IxPayload}
    {Q : SealevelLts S₂ ActorId AccountId IxPayload}
    {T : SealevelLts S₃ ActorId AccountId IxPayload}
    {Honest : SealevelAction ActorId AccountId IxPayload → Prop}
    {R₁ : S₁ → S₂ → Prop} {R₂ : S₂ → S₃ → Prop}
    (h₁ : ReadySim P Q Honest R₁) (h₂ : ReadySim Q T Honest R₂) :
    ReadySim P T Honest (fun s₁ s₃ => ∃ s₂, R₁ s₁ s₂ ∧ R₂ s₂ s₃) where
  fwd := fun s₁ s₁' s₃ a ⟨s₂, hr₁, hr₂⟩ hStep => by
    obtain ⟨s₂', hs₂', hr₁'⟩ := h₁.fwd s₁ s₁' s₂ a hr₁ hStep
    cases hs₂' with
    | mk hStepQ =>
      obtain ⟨s₃', hs₃', hr₂'⟩ := h₂.fwd s₂ s₂' s₃ a hr₂ hStepQ
      exact ⟨s₃', hs₃', ⟨s₂', hr₁', hr₂'⟩⟩
  bwd_enabled := fun s₁ s₃ a ⟨s₂, hr₁, hr₂⟩ hHon hEnT =>
    h₁.bwd_enabled s₁ s₂ a hr₁ hHon (h₂.bwd_enabled s₂ s₃ a hr₂ hHon hEnT)

/-- Covered `RefinesRS` composes transitively. -/
theorem refinesRS_trans {S₁ S₂ S₃ ActorId AccountId IxPayload : Type}
    {P : SealevelLts S₁ ActorId AccountId IxPayload}
    {Q : SealevelLts S₂ ActorId AccountId IxPayload}
    {T : SealevelLts S₃ ActorId AccountId IxPayload}
    {Honest : SealevelAction ActorId AccountId IxPayload → Prop}
    {InitP : S₁ → Prop} {InitQ : S₂ → Prop} {InitT : S₃ → Prop}
    (h₁ : RefinesRS P Q Honest InitP InitQ) (h₂ : RefinesRS Q T Honest InitQ InitT) :
    RefinesRS P T Honest InitP InitT := by
  obtain ⟨R₁, hR₁, hCov₁⟩ := h₁
  obtain ⟨R₂, hR₂, hCov₂⟩ := h₂
  refine ⟨fun s₁ s₃ => ∃ s₂, R₁ s₁ s₂ ∧ R₂ s₂ s₃, readySim_trans hR₁ hR₂, fun s₁ hs₁ => ?_⟩
  obtain ⟨s₂, hs₂, hr₁⟩ := hCov₁ s₁ hs₁
  obtain ⟨s₃, hs₃, hr₂⟩ := hCov₂ s₂ hs₂
  exact ⟨s₃, hs₃, ⟨s₂, hr₁, hr₂⟩⟩

/-! ## 2. Parallel Composition & Congruence (`readySim_par_congr`) -/

/-- Interleaving parallel composition `P₁ ∥ P₂` of two `SealevelLts` systems. -/
def parLts {S₁ S₂ ActorId AccountId IxPayload : Type}
    (P₁ : SealevelLts S₁ ActorId AccountId IxPayload)
    (P₂ : SealevelLts S₂ ActorId AccountId IxPayload) :
    SealevelLts (S₁ × S₂) ActorId AccountId IxPayload where
  step := fun s a s' =>
    (P₁.step s.1 a s'.1 ∧ s'.2 = s.2) ∨ (P₂.step s.2 a s'.2 ∧ s'.1 = s.1)

/-- Product simulation relation for parallel composition. -/
def parRel {S₁ S₂ T₁ T₂ : Type} (R₁ : S₁ → T₁ → Prop) (R₂ : S₂ → T₂ → Prop) :
    (S₁ × S₂) → (T₁ × T₂) → Prop :=
  fun s t => R₁ s.1 t.1 ∧ R₂ s.2 t.2

/-- **Parallel Composition Congruence**:
    `ReadySim P₁ Q₁ Honest R₁ → ReadySim P₂ Q₂ Honest R₂ → ReadySim (P₁ ∥ P₂) (Q₁ ∥ Q₂) Honest (R₁ × R₂)`. -/
theorem readySim_par_congr {S₁ S₂ T₁ T₂ ActorId AccountId IxPayload : Type}
    {P₁ : SealevelLts S₁ ActorId AccountId IxPayload}
    {P₂ : SealevelLts S₂ ActorId AccountId IxPayload}
    {Q₁ : SealevelLts T₁ ActorId AccountId IxPayload}
    {Q₂ : SealevelLts T₂ ActorId AccountId IxPayload}
    {Honest : SealevelAction ActorId AccountId IxPayload → Prop}
    {R₁ : S₁ → T₁ → Prop} {R₂ : S₂ → T₂ → Prop}
    (h₁ : ReadySim P₁ Q₁ Honest R₁) (h₂ : ReadySim P₂ Q₂ Honest R₂) :
    ReadySim (parLts P₁ P₂) (parLts Q₁ Q₂) Honest (parRel R₁ R₂) where
  fwd := fun ⟨c₁, c₂⟩ ⟨c₁', c₂'⟩ ⟨a₁, a₂⟩ act ⟨hr₁, hr₂⟩ hStep => by
    rcases hStep with ⟨hL, hEq₂⟩ | ⟨hR, hEq₁⟩
    · simp only at hL hEq₂
      obtain ⟨a₁', hs₁', hr₁'⟩ := h₁.fwd c₁ c₁' a₁ act hr₁ hL
      cases hs₁' with
      | mk hQ₁ =>
        refine ⟨(a₁', a₂), .mk (Or.inl ⟨hQ₁, rfl⟩), hr₁', ?_⟩
        simpa [hEq₂] using hr₂
    · simp only at hR hEq₁
      obtain ⟨a₂', hs₂', hr₂'⟩ := h₂.fwd c₂ c₂' a₂ act hr₂ hR
      cases hs₂' with
      | mk hQ₂ =>
        refine ⟨(a₁, a₂'), .mk (Or.inr ⟨hQ₂, rfl⟩), ?_, hr₂'⟩
        simpa [hEq₁] using hr₁
  bwd_enabled := fun ⟨c₁, c₂⟩ ⟨a₁, a₂⟩ act ⟨hr₁, hr₂⟩ hHon hEnQ => by
    obtain ⟨⟨a₁', a₂'⟩, hStepQ⟩ := hEnQ
    rcases hStepQ with ⟨hL, _⟩ | ⟨hR, _⟩
    · obtain ⟨c₁', hC₁⟩ := h₁.bwd_enabled c₁ a₁ act hr₁ hHon ⟨a₁', hL⟩
      exact ⟨(c₁', c₂), Or.inl ⟨hC₁, rfl⟩⟩
    · obtain ⟨c₂', hC₂⟩ := h₂.bwd_enabled c₂ a₂ act hr₂ hHon ⟨a₂', hR⟩
      exact ⟨(c₁, c₂'), Or.inr ⟨hC₂, rfl⟩⟩

/-- Covered existential wrapper for parallel composition congruence. -/
theorem refinesRS_par_congr {S₁ S₂ T₁ T₂ ActorId AccountId IxPayload : Type}
    {P₁ : SealevelLts S₁ ActorId AccountId IxPayload}
    {P₂ : SealevelLts S₂ ActorId AccountId IxPayload}
    {Q₁ : SealevelLts T₁ ActorId AccountId IxPayload}
    {Q₂ : SealevelLts T₂ ActorId AccountId IxPayload}
    {Honest : SealevelAction ActorId AccountId IxPayload → Prop}
    {InitP₁ : S₁ → Prop} {InitQ₁ : T₁ → Prop}
    {InitP₂ : S₂ → Prop} {InitQ₂ : T₂ → Prop}
    (h₁ : RefinesRS P₁ Q₁ Honest InitP₁ InitQ₁) (h₂ : RefinesRS P₂ Q₂ Honest InitP₂ InitQ₂) :
    RefinesRS (parLts P₁ P₂) (parLts Q₁ Q₂) Honest
      (fun s => InitP₁ s.1 ∧ InitP₂ s.2) (fun t => InitQ₁ t.1 ∧ InitQ₂ t.2) := by
  obtain ⟨R₁, hR₁, hCov₁⟩ := h₁
  obtain ⟨R₂, hR₂, hCov₂⟩ := h₂
  refine ⟨parRel R₁ R₂, readySim_par_congr hR₁ hR₂, fun ⟨s₁, s₂⟩ ⟨hs₁, hs₂⟩ => ?_⟩
  obtain ⟨t₁, ht₁, hr₁⟩ := hCov₁ s₁ hs₁
  obtain ⟨t₂, ht₂, hr₂⟩ := hCov₂ s₂ hs₂
  exact ⟨(t₁, t₂), ⟨ht₁, ht₂⟩, hr₁, hr₂⟩

/-! ## 3. Reflection of `MustExit` & Bounded Sovereign Exit -/

/-- **Universal Reflection of `MustExit`**:
    Given `ReadySim P Q (fun a => a.actor = u) R` with total functional abstraction `proj`
    (matching `AbstractWorld.abstractOf` + `AbsRel.unique`), `MustExit` proved on the abstract
    LTS `Q` reflects cleanly down to the concrete LTS `P`. -/
theorem readySim_reflects_mustExit {S_c S_a ActorId AccountId IxPayload : Type}
    {P : SealevelLts S_c ActorId AccountId IxPayload}
    {Q : SealevelLts S_a ActorId AccountId IxPayload}
    {R : S_c → S_a → Prop} {proj : S_c → S_a}
    {u : ActorId} {μ_a κ_a : S_a → Nat}
    {honestAct_a : S_a → SealevelAction ActorId AccountId IxPayload} {Goal_a : S_a → Prop}
    (hRS : ReadySim P Q (fun a => a.actor = u) R)
    (hTotal : ∀ sc, R sc (proj sc))
    (hUnique : ∀ sc sa₁ sa₂, R sc sa₁ → R sc sa₂ → sa₁ = sa₂)
    {sc : S_c} (hMustQ : MustExit Q u μ_a κ_a honestAct_a Goal_a (proj sc)) :
    MustExit P u (fun s => μ_a (proj s)) (fun s => κ_a (proj s))
      (fun s => honestAct_a (proj s)) (fun s => Goal_a (proj s)) sc := by
  cases hMustQ with
  | reached hG => exact .reached hG
  | step hNotG hActU hEnQ hDropQ hAdvQ =>
    refine .step hNotG hActU
      (hRS.bwd_enabled sc (proj sc) (honestAct_a (proj sc)) (hTotal sc) hActU hEnQ) ?_ ?_
    · intro sc_u hStepCu
      obtain ⟨sa_u, hs_u, hr_u⟩ := hRS.fwd sc sc_u (proj sc) (honestAct_a (proj sc)) (hTotal sc) hStepCu
      cases hs_u with
      | mk hStepQu =>
        have hEq := hUnique sc_u (proj sc_u) sa_u (hTotal sc_u) hr_u
        rw [hEq]
        exact hDropQ sa_u hStepQu
    · intro a_E sc_E hStepCE
      obtain ⟨sa_E, hs_E, hr_E⟩ := hRS.fwd sc sc_E (proj sc) a_E (hTotal sc) hStepCE
      cases hs_E with
      | mk hStepQE =>
        have hEq := hUnique sc_E (proj sc_E) sa_E (hTotal sc_E) hr_E
        have hBranch := hAdvQ a_E sa_E hStepQE
        refine ⟨?_, ?_⟩
        · intro hNoInt
          obtain ⟨hEn', hμ, hκ, hActEq⟩ := hBranch.1 hNoInt
          rw [← hEq] at hEn' hμ hκ hActEq
          exact ⟨hRS.bwd_enabled sc_E (proj sc_E) (honestAct_a (proj sc)) (hTotal sc_E) hActU hEn',
            hμ, hκ, hActEq⟩
        · intro hInt
          have hLex := hBranch.2 hInt
          rwa [← hEq] at hLex

/-- One-line transport of bounded sovereign exit from abstract invariant `Inv_a` to concrete
    `J`-just traces of `P` via `ReadySim`. -/
theorem readySim_reflects_just_liveness {S_c S_a ActorId AccountId IxPayload : Type}
    {P : SealevelLts S_c ActorId AccountId IxPayload}
    {Q : SealevelLts S_a ActorId AccountId IxPayload}
    {R : S_c → S_a → Prop} {proj : S_c → S_a}
    {Inv_a : S_a → Prop} {u : ActorId} {μ_a κ_a : S_a → Nat}
    {honestAct_a : S_a → SealevelAction ActorId AccountId IxPayload} {Goal_a : S_a → Prop}
    {J K : Nat}
    (hRS : ReadySim P Q (fun a => a.actor = u) R)
    (hTotal : ∀ sc, R sc (proj sc))
    (hUnique : ∀ sc sa₁ sa₂, R sc sa₁ → R sc sa₂ → sa₁ = sa₂)
    (hInvPres : ∀ sa a sa', Inv_a sa → Q.step sa a sa' → Inv_a sa')
    (hCap : ∀ sa, Inv_a sa → κ_a sa ≤ K)
    (hMustQ : ∀ sa, Inv_a sa → MustExit Q u μ_a κ_a honestAct_a Goal_a sa)
    (tr : Nat → S_c) (act : Nat → SealevelAction ActorId AccountId IxPayload)
    (hJust : VanGlabbeekJust P u (fun s => μ_a (proj s)) (fun s => Goal_a (proj s)) J tr act)
    (hInv0 : Inv_a (proj (tr 0))) :
    ∃ k, k ≤ exitBound J K (μ_a (proj (tr 0))) (κ_a (proj (tr 0))) ∧ Goal_a (proj (tr k)) := by
  refine mustExit_implies_just_liveness
    (Inv := fun s => Inv_a (proj s))
    (μ := fun s => μ_a (proj s)) (κ := fun s => κ_a (proj s))
    (honestAct := fun s => honestAct_a (proj s)) (Goal := fun s => Goal_a (proj s))
    ?_ (fun s hs => hCap (proj s) hs)
    (fun s hs => readySim_reflects_mustExit hRS hTotal hUnique (hMustQ (proj s) hs))
    tr act hJust hInv0
  intro sc a sc' hInv hStep
  obtain ⟨sa', hs', hr'⟩ := hRS.fwd sc sc' (proj sc) a (hTotal sc) hStep
  cases hs' with
  | mk hStepQ =>
    rw [hUnique sc' (proj sc') sa' (hTotal sc') hr']
    exact hInvPres (proj sc) a sa' hInv hStepQ

/-! ## 4. Concrete `decide +kernel` Ready-Simulation Witness -/

private def simLts : SealevelLts Bool Nat Nat Nat where
  step := fun s a s' => a.payload = 1 ∧ s = false ∧ s' = true

private def witnessAct : SealevelAction Nat Nat Nat :=
  { actor := 1, reads := [], writes := [0], cost := 0, deltaVal := fun _ => 0, payload := 1 }

/-- Concrete non-vacuity witness for `Enabled` under `parLts` and pointed `RefinesRSAt`. -/
theorem parLts_enabled_witness :
    simLts.step false witnessAct true ∧
    (parLts simLts simLts).step (false, false) witnessAct (true, false) := by
  dsimp only [simLts, parLts, witnessAct]
  decide +kernel

/-- Pointed parallel composition congruence. -/
theorem refinesRS_par_congr_at {S₁ S₂ T₁ T₂ ActorId AccountId IxPayload : Type}
    {P₁ : SealevelLts S₁ ActorId AccountId IxPayload}
    {P₂ : SealevelLts S₂ ActorId AccountId IxPayload}
    {Q₁ : SealevelLts T₁ ActorId AccountId IxPayload}
    {Q₂ : SealevelLts T₂ ActorId AccountId IxPayload}
    {Honest : SealevelAction ActorId AccountId IxPayload → Prop}
    {s₁ : S₁} {t₁ : T₁} {s₂ : S₂} {t₂ : T₂}
    (h₁ : RefinesRSAt P₁ Q₁ Honest s₁ t₁) (h₂ : RefinesRSAt P₂ Q₂ Honest s₂ t₂) :
    RefinesRSAt (parLts P₁ P₂) (parLts Q₁ Q₂) Honest (s₁, s₂) (t₁, t₂) := by
  obtain ⟨R₁, hR₁, hCov₁⟩ := h₁
  obtain ⟨R₂, hR₂, hCov₂⟩ := h₂
  refine ⟨parRel R₁ R₂, readySim_par_congr hR₁ hR₂, fun ⟨x₁, x₂⟩ hx => ?_⟩
  obtain ⟨y₁, hy₁, hr₁⟩ := hCov₁ x₁ (congrArg Prod.fst hx)
  obtain ⟨y₂, hy₂, hr₂⟩ := hCov₂ x₂ (congrArg Prod.snd hx)
  exact ⟨(y₁, y₂), Prod.ext hy₁ hy₂, hr₁, hr₂⟩

theorem simLts_refinesRS_witness :
    RefinesRSAt (parLts simLts simLts) (parLts simLts simLts)
      (fun a => a.actor = 1) (false, false) (false, false) :=
  refinesRS_par_congr_at (refinesRS_refl simLts _ _) (refinesRS_refl simLts _ _)

end Percolator.Verify.AbstractReadySim

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReadySim."
