import Percolator.Verify.AbstractJustMustExit

/-!
van Glabbeek Ready-Simulation (`ReadySim` / `⊑_RS`), disjoint and shared-state Rely-Guarantee
parallel composition congruence, and universal reflection of `MustExit` (Issues #191, #193).
-/

namespace Percolator.Verify.AbstractReadySim

open Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractJustMustExit

/-! ## 1. Ready-Simulation (`ReadySim`) -/

/-- van Glabbeek Ready-Simulation `P ⊑_RS[Honest] Q` witnessed by relation `R`. -/
structure ReadySim {S_c S_a ActorId AccountId IxPayload : Type}
    (P : SealevelLts S_c ActorId AccountId IxPayload)
    (Q : SealevelLts S_a ActorId AccountId IxPayload)
    (Honest : SealevelAction ActorId AccountId IxPayload → Prop)
    (R : S_c → S_a → Prop) : Prop where
  fwd : ∀ sc sc' sa a, R sc sa → P.step sc a sc' →
    ∃ sa', LtsStep Q.step sa a sa' ∧ R sc' sa'
  bwd_enabled : ∀ sc sa a, R sc sa → Honest a → Enabled Q sa a → Enabled P sc a

/-- Non-vacuous Ready-Simulation refinement `P ⊑_RS[Honest] Q` with initial-state coverage. -/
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

theorem readySim_refl {S ActorId AccountId IxPayload : Type}
    (P : SealevelLts S ActorId AccountId IxPayload) (Honest : SealevelAction ActorId AccountId IxPayload → Prop) :
    ReadySim P P Honest (fun s₁ s₂ => s₁ = s₂) where
  fwd := fun _ sc' _ _ hEq hStep => hEq ▸ ⟨sc', .mk hStep, rfl⟩
  bwd_enabled := fun _ _ _ hEq _ hEn => hEq ▸ hEn

theorem refinesRS_refl {S ActorId AccountId IxPayload : Type}
    (P : SealevelLts S ActorId AccountId IxPayload)
    (Honest : SealevelAction ActorId AccountId IxPayload → Prop) (Init : S → Prop) :
    RefinesRS P P Honest Init Init :=
  ⟨fun s₁ s₂ => s₁ = s₂, readySim_refl P Honest, fun s hs => ⟨s, hs, rfl⟩⟩

theorem readySim_trans {S₁ S₂ S₃ ActorId AccountId IxPayload : Type}
    {P : SealevelLts S₁ ActorId AccountId IxPayload} {Q : SealevelLts S₂ ActorId AccountId IxPayload}
    {T : SealevelLts S₃ ActorId AccountId IxPayload}
    {Honest : SealevelAction ActorId AccountId IxPayload → Prop}
    {R₁ : S₁ → S₂ → Prop} {R₂ : S₂ → S₃ → Prop}
    (h₁ : ReadySim P Q Honest R₁) (h₂ : ReadySim Q T Honest R₂) :
    ReadySim P T Honest (fun s₁ s₃ => ∃ s₂, R₁ s₁ s₂ ∧ R₂ s₂ s₃) where
  fwd := fun s₁ s₁' s₃ a ⟨s₂, hr₁, hr₂⟩ hStep => by
    obtain ⟨s₂', hs₂', hr₁'⟩ := h₁.fwd s₁ s₁' s₂ a hr₁ hStep
    cases hs₂' with | mk hStepQ =>
      obtain ⟨s₃', hs₃', hr₂'⟩ := h₂.fwd s₂ s₂' s₃ a hr₂ hStepQ
      exact ⟨s₃', hs₃', ⟨s₂', hr₁', hr₂'⟩⟩
  bwd_enabled := fun s₁ s₃ a ⟨s₂, hr₁, hr₂⟩ hHon hEnT =>
    h₁.bwd_enabled s₁ s₂ a hr₁ hHon (h₂.bwd_enabled s₂ s₃ a hr₂ hHon hEnT)

theorem refinesRS_trans {S₁ S₂ S₃ ActorId AccountId IxPayload : Type}
    {P : SealevelLts S₁ ActorId AccountId IxPayload} {Q : SealevelLts S₂ ActorId AccountId IxPayload}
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

/-! ## 2. Disjoint & Shared-State Rely-Guarantee Parallel Composition -/

/-- Interleaving parallel composition `P₁ ∥ P₂` over disjoint product state `S₁ × S₂`. -/
def parLts {S₁ S₂ ActorId AccountId IxPayload : Type}
    (P₁ : SealevelLts S₁ ActorId AccountId IxPayload)
    (P₂ : SealevelLts S₂ ActorId AccountId IxPayload) :
    SealevelLts (S₁ × S₂) ActorId AccountId IxPayload where
  step := fun s a s' =>
    (P₁.step s.1 a s'.1 ∧ s'.2 = s.2) ∨ (P₂.step s.2 a s'.2 ∧ s'.1 = s.1)

def parRel {S₁ S₂ T₁ T₂ : Type} (R₁ : S₁ → T₁ → Prop) (R₂ : S₂ → T₂ → Prop) :
    (S₁ × S₂) → (T₁ × T₂) → Prop :=
  fun s t => R₁ s.1 t.1 ∧ R₂ s.2 t.2

theorem readySim_par_congr {S₁ S₂ T₁ T₂ ActorId AccountId IxPayload : Type}
    {P₁ : SealevelLts S₁ ActorId AccountId IxPayload} {P₂ : SealevelLts S₂ ActorId AccountId IxPayload}
    {Q₁ : SealevelLts T₁ ActorId AccountId IxPayload} {Q₂ : SealevelLts T₂ ActorId AccountId IxPayload}
    {Honest : SealevelAction ActorId AccountId IxPayload → Prop}
    {R₁ : S₁ → T₁ → Prop} {R₂ : S₂ → T₂ → Prop}
    (h₁ : ReadySim P₁ Q₁ Honest R₁) (h₂ : ReadySim P₂ Q₂ Honest R₂) :
    ReadySim (parLts P₁ P₂) (parLts Q₁ Q₂) Honest (parRel R₁ R₂) where
  fwd := fun ⟨c₁, c₂⟩ ⟨c₁', c₂'⟩ ⟨a₁, a₂⟩ act ⟨hr₁, hr₂⟩ hStep => by
    rcases hStep with ⟨hL, hEq₂⟩ | ⟨hR, hEq₁⟩
    · dsimp only at hL hEq₂
      obtain ⟨a₁', hs₁', hr₁'⟩ := h₁.fwd c₁ c₁' a₁ act hr₁ hL
      cases hs₁' with | mk hQ₁ => exact ⟨(a₁', a₂), .mk (Or.inl ⟨hQ₁, rfl⟩), hr₁', hEq₂ ▸ hr₂⟩
    · dsimp only at hR hEq₁
      obtain ⟨a₂', hs₂', hr₂'⟩ := h₂.fwd c₂ c₂' a₂ act hr₂ hR
      cases hs₂' with | mk hQ₂ => exact ⟨(a₁, a₂'), .mk (Or.inr ⟨hQ₂, rfl⟩), hEq₁ ▸ hr₁, hr₂'⟩
  bwd_enabled := fun ⟨c₁, c₂⟩ ⟨a₁, a₂⟩ act ⟨hr₁, hr₂⟩ hHon ⟨⟨a₁', a₂'⟩, hStepQ⟩ => by
    rcases hStepQ with ⟨hL, _⟩ | ⟨hR, _⟩
    · obtain ⟨c₁', hC₁⟩ := h₁.bwd_enabled c₁ a₁ act hr₁ hHon ⟨a₁', hL⟩
      exact ⟨(c₁', c₂), Or.inl ⟨hC₁, rfl⟩⟩
    · obtain ⟨c₂', hC₂⟩ := h₂.bwd_enabled c₂ a₂ act hr₂ hHon ⟨a₂', hR⟩
      exact ⟨(c₁, c₂'), Or.inr ⟨hC₂, rfl⟩⟩

theorem refinesRS_par_congr {S₁ S₂ T₁ T₂ ActorId AccountId IxPayload : Type}
    {P₁ : SealevelLts S₁ ActorId AccountId IxPayload} {P₂ : SealevelLts S₂ ActorId AccountId IxPayload}
    {Q₁ : SealevelLts T₁ ActorId AccountId IxPayload} {Q₂ : SealevelLts T₂ ActorId AccountId IxPayload}
    {Honest : SealevelAction ActorId AccountId IxPayload → Prop}
    {InitP₁ : S₁ → Prop} {InitQ₁ : T₁ → Prop} {InitP₂ : S₂ → Prop} {InitQ₂ : T₂ → Prop}
    (h₁ : RefinesRS P₁ Q₁ Honest InitP₁ InitQ₁) (h₂ : RefinesRS P₂ Q₂ Honest InitP₂ InitQ₂) :
    RefinesRS (parLts P₁ P₂) (parLts Q₁ Q₂) Honest
      (fun s => InitP₁ s.1 ∧ InitP₂ s.2) (fun t => InitQ₁ t.1 ∧ InitQ₂ t.2) := by
  obtain ⟨R₁, hR₁, hCov₁⟩ := h₁
  obtain ⟨R₂, hR₂, hCov₂⟩ := h₂
  refine ⟨parRel R₁ R₂, readySim_par_congr hR₁ hR₂, fun ⟨s₁, s₂⟩ ⟨hs₁, hs₂⟩ => ?_⟩
  obtain ⟨t₁, ht₁, hr₁⟩ := hCov₁ s₁ hs₁
  obtain ⟨t₂, ht₂, hr₂⟩ := hCov₂ s₂ hs₂
  exact ⟨(t₁, t₂), ⟨ht₁, ht₂⟩, hr₁, hr₂⟩

def sharedStateParLts {G L₁ L₂ ActorId AccountId IxPayload : Type}
    (P₁ : SealevelLts (G × L₁) ActorId AccountId IxPayload)
    (P₂ : SealevelLts (G × L₂) ActorId AccountId IxPayload) :
    SealevelLts (G × L₁ × L₂) ActorId AccountId IxPayload where
  step := fun s a s' =>
    (P₁.step (s.1, s.2.1) a (s'.1, s'.2.1) ∧ s'.2.2 = s.2.2) ∨
    (P₂.step (s.1, s.2.2) a (s'.1, s'.2.2) ∧ s'.2.1 = s.2.1)

def sharedParRel {Gc Ga Lc₁ Lc₂ La₁ La₂ : Type}
    (R₁ : (Gc × Lc₁) → (Ga × La₁) → Prop) (R₂ : (Gc × Lc₂) → (Ga × La₂) → Prop) :
    (Gc × Lc₁ × Lc₂) → (Ga × La₁ × La₂) → Prop :=
  fun s t => R₁ (s.1, s.2.1) (t.1, t.2.1) ∧ R₂ (s.1, s.2.2) (t.1, t.2.2)

structure SharedRGCompat {Gc Ga Lc₁ Lc₂ La₁ La₂ ActorId AccountId IxPayload : Type}
    (P₁ : SealevelLts (Gc × Lc₁) ActorId AccountId IxPayload)
    (P₂ : SealevelLts (Gc × Lc₂) ActorId AccountId IxPayload)
    (Q₁ : SealevelLts (Ga × La₁) ActorId AccountId IxPayload)
    (Q₂ : SealevelLts (Ga × La₂) ActorId AccountId IxPayload)
    (R₁ : (Gc × Lc₁) → (Ga × La₁) → Prop) (R₂ : (Gc × Lc₂) → (Ga × La₂) → Prop) : Prop where
  compat₁₂ : ∀ gc gc' lc₁ lc₁' lc₂ ga ga' la₁ la₁' la₂ a,
    R₁ (gc, lc₁) (ga, la₁) → R₂ (gc, lc₂) (ga, la₂) →
    P₁.step (gc, lc₁) a (gc', lc₁') → Q₁.step (ga, la₁) a (ga', la₁') →
    R₁ (gc', lc₁') (ga', la₁') → R₂ (gc', lc₂) (ga', la₂)
  compat₂₁ : ∀ gc gc' lc₁ lc₂ lc₂' ga ga' la₁ la₂ la₂' a,
    R₁ (gc, lc₁) (ga, la₁) → R₂ (gc, lc₂) (ga, la₂) →
    P₂.step (gc, lc₂) a (gc', lc₂') → Q₂.step (ga, la₂) a (ga', la₂') →
    R₂ (gc', lc₂') (ga', la₂') → R₁ (gc', lc₁) (ga', la₁)

theorem readySim_shared_par_congr {Gc Ga Lc₁ Lc₂ La₁ La₂ ActorId AccountId IxPayload : Type}
    {P₁ : SealevelLts (Gc × Lc₁) ActorId AccountId IxPayload}
    {P₂ : SealevelLts (Gc × Lc₂) ActorId AccountId IxPayload}
    {Q₁ : SealevelLts (Ga × La₁) ActorId AccountId IxPayload}
    {Q₂ : SealevelLts (Ga × La₂) ActorId AccountId IxPayload}
    {Honest : SealevelAction ActorId AccountId IxPayload → Prop}
    {R₁ : (Gc × Lc₁) → (Ga × La₁) → Prop} {R₂ : (Gc × Lc₂) → (Ga × La₂) → Prop}
    (h₁ : ReadySim P₁ Q₁ Honest R₁) (h₂ : ReadySim P₂ Q₂ Honest R₂)
    (hRG : SharedRGCompat P₁ P₂ Q₁ Q₂ R₁ R₂) :
    ReadySim (sharedStateParLts P₁ P₂) (sharedStateParLts Q₁ Q₂) Honest (sharedParRel R₁ R₂) where
  fwd := fun ⟨gc, lc₁, lc₂⟩ ⟨gc', lc₁', lc₂'⟩ ⟨ga, la₁, la₂⟩ act ⟨hr₁, hr₂⟩ hStep => by
    rcases hStep with ⟨hL, hEq₂⟩ | ⟨hR, hEq₁⟩
    · dsimp only at hL hEq₂
      obtain ⟨⟨ga', la₁'⟩, hs₁', hr₁'⟩ := h₁.fwd (gc, lc₁) (gc', lc₁') (ga, la₁) act hr₁ hL
      cases hs₁' with | mk hQ₁ =>
        exact ⟨(ga', la₁', la₂), .mk (Or.inl ⟨hQ₁, rfl⟩), hr₁',
          hEq₂ ▸ hRG.compat₁₂ gc gc' lc₁ lc₁' lc₂ ga ga' la₁ la₁' la₂ act hr₁ hr₂ hL hQ₁ hr₁'⟩
    · dsimp only at hR hEq₁
      obtain ⟨⟨ga', la₂'⟩, hs₂', hr₂'⟩ := h₂.fwd (gc, lc₂) (gc', lc₂') (ga, la₂) act hr₂ hR
      cases hs₂' with | mk hQ₂ =>
        exact ⟨(ga', la₁, la₂'), .mk (Or.inr ⟨hQ₂, rfl⟩),
          hEq₁ ▸ hRG.compat₂₁ gc gc' lc₁ lc₂ lc₂' ga ga' la₁ la₂ la₂' act hr₁ hr₂ hR hQ₂ hr₂', hr₂'⟩
  bwd_enabled := fun ⟨gc, lc₁, lc₂⟩ ⟨ga, la₁, la₂⟩ act ⟨hr₁, hr₂⟩ hHon ⟨⟨ga', la₁', la₂'⟩, hStepQ⟩ => by
    rcases hStepQ with ⟨hL, _⟩ | ⟨hR, _⟩
    · obtain ⟨⟨gc', lc₁'⟩, hC₁⟩ := h₁.bwd_enabled (gc, lc₁) (ga, la₁) act hr₁ hHon ⟨(ga', la₁'), hL⟩
      exact ⟨(gc', lc₁', lc₂), Or.inl ⟨hC₁, rfl⟩⟩
    · obtain ⟨⟨gc', lc₂'⟩, hC₂⟩ := h₂.bwd_enabled (gc, lc₂) (ga, la₂) act hr₂ hHon ⟨(ga', la₂'), hR⟩
      exact ⟨(gc', lc₁, lc₂'), Or.inr ⟨hC₂, rfl⟩⟩

/-! ## 3. Reflection of `MustExit` & Bounded Sovereign Exit -/

theorem readySim_reflects_mustExit {S_c S_a ActorId AccountId IxPayload : Type}
    {P : SealevelLts S_c ActorId AccountId IxPayload} {Q : SealevelLts S_a ActorId AccountId IxPayload}
    {R : S_c → S_a → Prop} {proj : S_c → S_a} {u : ActorId} {μ_a κ_a : S_a → Nat}
    {honestAct_a : S_a → SealevelAction ActorId AccountId IxPayload} {Goal_a : S_a → Prop}
    (hRS : ReadySim P Q (fun a => a.actor = u) R) (hTotal : ∀ sc, R sc (proj sc))
    (hUnique : ∀ sc sa₁ sa₂, R sc sa₁ → R sc sa₂ → sa₁ = sa₂)
    {sc : S_c} (hMustQ : MustExit Q u μ_a κ_a honestAct_a Goal_a (proj sc)) :
    MustExit P u (fun s => μ_a (proj s)) (fun s => κ_a (proj s))
      (fun s => honestAct_a (proj s)) (fun s => Goal_a (proj s)) sc := by
  cases hMustQ with
  | reached hG => exact .reached hG
  | step hNotG hActU hEnQ hDropQ hAdvQ =>
    refine .step hNotG hActU (hRS.bwd_enabled sc (proj sc) (honestAct_a (proj sc)) (hTotal sc) hActU hEnQ) ?_ ?_
    · intro sc_u hStepCu
      obtain ⟨sa_u, hs_u, hr_u⟩ := hRS.fwd sc sc_u (proj sc) (honestAct_a (proj sc)) (hTotal sc) hStepCu
      cases hs_u with | mk hStepQu =>
        rw [hUnique sc_u (proj sc_u) sa_u (hTotal sc_u) hr_u]
        exact hDropQ sa_u hStepQu
    · intro a_E sc_E hStepCE
      obtain ⟨sa_E, hs_E, hr_E⟩ := hRS.fwd sc sc_E (proj sc) a_E (hTotal sc) hStepCE
      cases hs_E with | mk hStepQE =>
        have hEq := hUnique sc_E (proj sc_E) sa_E (hTotal sc_E) hr_E
        have hBranch := hAdvQ a_E sa_E hStepQE
        refine ⟨fun hNoInt => ?_, fun hInt => ?_⟩
        · obtain ⟨hEn', hμ, hκ, hActEq⟩ := hBranch.1 hNoInt
          rw [← hEq] at hEn' hμ hκ hActEq
          exact ⟨hRS.bwd_enabled sc_E (proj sc_E) (honestAct_a (proj sc)) (hTotal sc_E) hActU hEn', hμ, hκ, hActEq⟩
        · have hLex := hBranch.2 hInt
          rwa [← hEq] at hLex

theorem readySim_reflects_just_liveness {S_c S_a ActorId AccountId IxPayload : Type}
    {P : SealevelLts S_c ActorId AccountId IxPayload} {Q : SealevelLts S_a ActorId AccountId IxPayload}
    {R : S_c → S_a → Prop} {proj : S_c → S_a} {Inv_a : S_a → Prop} {u : ActorId} {μ_a κ_a : S_a → Nat}
    {honestAct_a : S_a → SealevelAction ActorId AccountId IxPayload} {Goal_a : S_a → Prop} {J K : Nat}
    (hRS : ReadySim P Q (fun a => a.actor = u) R) (hTotal : ∀ sc, R sc (proj sc))
    (hUnique : ∀ sc sa₁ sa₂, R sc sa₁ → R sc sa₂ → sa₁ = sa₂)
    (hInvPres : ∀ sa a sa', Inv_a sa → Q.step sa a sa' → Inv_a sa') (hCap : ∀ sa, Inv_a sa → κ_a sa ≤ K)
    (hMustQ : ∀ sa, Inv_a sa → MustExit Q u μ_a κ_a honestAct_a Goal_a sa)
    (tr : Nat → S_c) (act : Nat → SealevelAction ActorId AccountId IxPayload)
    (hJust : VanGlabbeekJust P (fun a => a.actor = u) J tr act) (hInv0 : Inv_a (proj (tr 0))) :
    ∃ k, k ≤ exitBound J K (μ_a (proj (tr 0))) (κ_a (proj (tr 0))) ∧ Goal_a (proj (tr k)) := by
  refine mustExit_implies_just_liveness (Inv := fun s => Inv_a (proj s)) (μ := fun s => μ_a (proj s))
    (κ := fun s => κ_a (proj s)) (honestAct := fun s => honestAct_a (proj s)) (Goal := fun s => Goal_a (proj s))
    ?_ (fun s hs => hCap (proj s) hs) (fun s hs => readySim_reflects_mustExit hRS hTotal hUnique (hMustQ (proj s) hs))
    tr act hJust hInv0
  intro sc a sc' hInv hStep
  obtain ⟨sa', hs', hr'⟩ := hRS.fwd sc sc' (proj sc) a (hTotal sc) hStep
  cases hs' with | mk hStepQ =>
    rw [hUnique sc' (proj sc') sa' (hTotal sc') hr']
    exact hInvPres (proj sc) a sa' hInv hStepQ

/-! ## 4. Concrete `decide +kernel` Ready-Simulation Witnesses -/

private def simLts : SealevelLts Bool Nat Nat Nat where
  step := fun s a s' => a.payload = 1 ∧ s = false ∧ s' = true

private def sharedSimLts : SealevelLts (Bool × Bool) Nat Nat Nat where
  step := fun s a s' => a.payload = 1 ∧ s.1 = false ∧ s'.1 = true ∧ s'.2 = s.2

private def witnessAct : SealevelAction Nat Nat Nat :=
  { actor := 1, reads := [], writes := [0], cost := 0, deltaVal := fun _ => 0, payload := 1 }

theorem parLts_enabled_witness :
    simLts.step false witnessAct true ∧ (parLts simLts simLts).step (false, false) witnessAct (true, false) ∧
    (sharedStateParLts sharedSimLts sharedSimLts).step (false, false, false) witnessAct (true, false, false) := by
  dsimp only [simLts, sharedSimLts, parLts, sharedStateParLts, witnessAct]
  decide +kernel

theorem refinesRS_par_congr_at {S₁ S₂ T₁ T₂ ActorId AccountId IxPayload : Type}
    {P₁ : SealevelLts S₁ ActorId AccountId IxPayload} {P₂ : SealevelLts S₂ ActorId AccountId IxPayload}
    {Q₁ : SealevelLts T₁ ActorId AccountId IxPayload} {Q₂ : SealevelLts T₂ ActorId AccountId IxPayload}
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
    RefinesRSAt (parLts simLts simLts) (parLts simLts simLts) (fun a => a.actor = 1) (false, false) (false, false) :=
  refinesRS_par_congr_at (refinesRS_refl simLts _ _) (refinesRS_refl simLts _ _)

theorem sharedSimLts_readySim_witness :
    ReadySim (sharedStateParLts sharedSimLts sharedSimLts) (sharedStateParLts sharedSimLts sharedSimLts)
      (fun a => a.actor = 1) (sharedParRel (fun x y => x = y) (fun x y => x = y)) :=
  readySim_shared_par_congr (readySim_refl sharedSimLts _) (readySim_refl sharedSimLts _)
    { compat₁₂ := fun _ _ _ _ _ _ _ _ _ _ _ _ hr₂ _ _ hr₁' => by
        cases hr₁'
        cases hr₂
        rfl
      compat₂₁ := fun _ _ _ _ _ _ _ _ _ _ _ hr₁ _ _ _ hr₂' => by
        cases hr₁
        cases hr₂'
        rfl }

end Percolator.Verify.AbstractReadySim

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReadySim."
