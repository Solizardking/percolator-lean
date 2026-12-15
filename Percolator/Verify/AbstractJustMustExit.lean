import Percolator.Verify.AbstractSealevelLts

/-!
van Glabbeek Justness and inductive alternating-game `MustExit` liveness (Issue #191).

Defines lexicographic `(μ, κ)` descent, the alternating-game `MustExit` predicate over a
`SealevelLts`, bounded-horizon van Glabbeek Justness (`VanGlabbeekJust`), the universal
meta-theorem `mustExit_implies_just_liveness` lifting `MustExit` to an explicit bounded-step
exit guarantee `∃ k ≤ exitBound J K (μ (tr 0)) (κ (tr 0)), Goal (tr k)`, and an
anti-regression theorem showing adversarial timer/measure resets make `MustExit` unprovable.
-/

namespace Percolator.Verify.AbstractJustMustExit

open Percolator.Verify.AbstractSealevelLts

/-! ## 1. Lexicographic Progress & Alternating-Game `MustExit` -/

/-- Strict lexicographic descent on `(μ, κ) : State → Nat × Nat`. -/
def LexDec {State : Type} (μ κ : State → Nat) (s' s : State) : Prop :=
  μ s' < μ s ∨ (μ s' = μ s ∧ κ s' < κ s)

/-- Explicit step bound from initial `(m, k)`, global `κ`-cap `K`, and justness horizon `J`. -/
def exitBound (J K m k : Nat) : Nat :=
  (J + 1) * (m * (K + 1) + k)

private def rank (K : Nat) {State : Type} (μ κ : State → Nat) (s : State) : Nat :=
  μ s * (K + 1) + κ s

private theorem rank_lt_of_lexDec {State : Type} {μ κ : State → Nat} {K : Nat} {s' s : State}
    (hLex : LexDec μ κ s' s) (hCap : κ s' ≤ K) :
    rank K μ κ s' < rank K μ κ s := by
  unfold rank
  rcases hLex with hm | ⟨hm, hk⟩
  · have hMul : (μ s' + 1) * (K + 1) ≤ μ s * (K + 1) :=
      Nat.mul_le_mul_right (K + 1) hm
    rw [Nat.add_mul, Nat.one_mul] at hMul
    omega
  · rw [hm]
    omega

private theorem rank_le_of_le {State : Type} {μ κ : State → Nat} {K : Nat} {s' s : State}
    (hm : μ s' ≤ μ s) (hk : κ s' ≤ κ s) :
    rank K μ κ s' ≤ rank K μ κ s := by
  unfold rank
  have hMul : μ s' * (K + 1) ≤ μ s * (K + 1) := Nat.mul_le_mul_right (K + 1) hm
  omega

/-- Inductive alternating-game `MustExit` predicate at state `s`:
    either `Goal s` already holds, or user `u` has a unilateral action `honestAct s` that
    (1) is enabled and strictly reduces `μ`,
    (2) stays enabled without increasing `(μ, κ)` or changing `honestAct` under non-interfering
        steps, and
    (3) forces strict lexicographic `(μ, κ)` descent on any interfering step (vacuously true when
        the interfering step is structurally blocked). -/
inductive MustExit {State ActorId AccountId IxPayload : Type}
    (lts : SealevelLts State ActorId AccountId IxPayload)
    (u : ActorId) (μ κ : State → Nat)
    (honestAct : State → SealevelAction ActorId AccountId IxPayload)
    (Goal : State → Prop) : State → Prop where
  | reached {s : State} : Goal s → MustExit lts u μ κ honestAct Goal s
  | step {s : State} :
      ¬ Goal s →
      (honestAct s).actor = u →
      Enabled lts s (honestAct s) →
      (∀ s_u, lts.step s (honestAct s) s_u → μ s_u < μ s) →
      (∀ a_E s_E, lts.step s a_E s_E →
        (¬ Interferes a_E (honestAct s) →
          Enabled lts s_E (honestAct s) ∧
          μ s_E ≤ μ s ∧ κ s_E ≤ κ s ∧
          honestAct s_E = honestAct s) ∧
        (Interferes a_E (honestAct s) → LexDec μ κ s_E s)) →
      MustExit lts u μ κ honestAct Goal s

/-! ## 2. van Glabbeek Justness (`VanGlabbeekJust`) & Liveness Lifting -/

/-- Valid protocol-level justness response at offset `δ` from `t`: action `a_u` itself fires,
    or an interfering transition against `a_u` fires. -/
inductive JustResponse {ActorId AccountId IxPayload : Type}
    (act : Nat → SealevelAction ActorId AccountId IxPayload)
    (a_u : SealevelAction ActorId AccountId IxPayload) (t : Nat) : Nat → Prop where
  | fired {δ : Nat} : act (t + δ) = a_u → JustResponse act a_u t δ
  | interfere {δ : Nat} : Interferes (act (t + δ)) a_u → JustResponse act a_u t δ

/-- Bounded-horizon van Glabbeek Justness (`J`-justness) over an action class `Honest`: pure
    protocol-level property of the trace alone, independent of `μ`, `Goal`, or `u`. Every
    enabled `Honest` action `a_u` at `tr t` either fires itself or is interfered with within `J`. -/
def VanGlabbeekJust {State ActorId AccountId IxPayload : Type}
    (lts : SealevelLts State ActorId AccountId IxPayload)
    (Honest : SealevelAction ActorId AccountId IxPayload → Prop) (J : Nat)
    (tr : Nat → State) (act : Nat → SealevelAction ActorId AccountId IxPayload) : Prop :=
  ValidTrace lts tr act ∧
  ∀ t a_u, Honest a_u → Enabled lts (tr t) a_u → ∃ δ, δ ≤ J ∧ JustResponse act a_u t δ

private theorem first_just_response {ActorId AccountId IxPayload : Type}
    {act : Nat → SealevelAction ActorId AccountId IxPayload}
    {a_u : SealevelAction ActorId AccountId IxPayload} {t : Nat} :
    ∀ d, JustResponse act a_u t d →
      ∃ δ₀, δ₀ ≤ d ∧ JustResponse act a_u t δ₀ ∧
        ∀ i, i < δ₀ → ¬ Interferes (act (t + i)) a_u
  | 0, h => ⟨0, Nat.le_refl 0, h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | d + 1, h => by
    by_cases hInt : Interferes (act (t + 0)) a_u
    · exact ⟨0, Nat.zero_le _, .interfere hInt, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    · have hShift : JustResponse act a_u (t + 1) d := by
        cases h with
        | fired hf =>
          rw [show t + (d + 1) = (t + 1) + d from by omega] at hf
          exact .fired hf
        | interfere hi =>
          rw [show t + (d + 1) = (t + 1) + d from by omega] at hi
          exact .interfere hi
      obtain ⟨δ₁, hLe, hResp₁, hMin₁⟩ := first_just_response d hShift
      refine ⟨δ₁ + 1, Nat.succ_le_succ hLe, ?_, ?_⟩
      · cases hResp₁ with
        | fired hf =>
          rw [show (t + 1) + δ₁ = t + (δ₁ + 1) from by omega] at hf
          exact .fired hf
        | interfere hi =>
          rw [show (t + 1) + δ₁ = t + (δ₁ + 1) from by omega] at hi
          exact .interfere hi
      · intro i hi
        cases i with
        | zero => exact hInt
        | succ j =>
          have hSub := hMin₁ j (Nat.lt_of_succ_lt_succ hi)
          rwa [show (t + 1) + j = t + (j + 1) from by omega] at hSub

private theorem noninterfering_prefix_pres {State ActorId AccountId IxPayload : Type}
    {lts : SealevelLts State ActorId AccountId IxPayload}
    {Inv : State → Prop} {u : ActorId} {μ κ : State → Nat}
    {honestAct : State → SealevelAction ActorId AccountId IxPayload} {Goal : State → Prop}
    {tr : Nat → State} {act : Nat → SealevelAction ActorId AccountId IxPayload}
    (hInvTrace : ∀ k, Inv (tr k))
    (hStepTrace : ValidTrace lts tr act)
    (hMust : ∀ s, Inv s → MustExit lts u μ κ honestAct Goal s)
    (t : Nat) {δ₀ : Nat}
    (hNoInt : ∀ i, i < δ₀ → ¬ Goal (tr (t + i)) ∧ ¬ Interferes (act (t + i)) (honestAct (tr t))) :
    ∀ i, i ≤ δ₀ →
      honestAct (tr (t + i)) = honestAct (tr t) ∧
      μ (tr (t + i)) ≤ μ (tr t) ∧
      κ (tr (t + i)) ≤ κ (tr t)
  | 0, _ => ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩
  | i + 1, hi => by
    have ih := noninterfering_prefix_pres hInvTrace hStepTrace hMust t hNoInt i (Nat.le_of_succ_le hi)
    have hPre := hNoInt i hi
    have hm : MustExit lts u μ κ honestAct Goal (tr (t + i)) := hMust _ (hInvTrace (t + i))
    cases hm with
    | reached hG => exact absurd hG hPre.1
    | step _ _ _ _ hAdv =>
      have hNon := (hAdv (act (t + i)) (tr (t + i + 1)) (hStepTrace (t + i))).1
      rw [ih.1] at hNon
      obtain ⟨_, hμ, hκ, hAct⟩ := hNon hPre.2
      rw [show t + (i + 1) = t + i + 1 from by omega]
      exact ⟨hAct, Nat.le_trans hμ ih.2.1, Nat.le_trans hκ ih.2.2⟩

private theorem liveness_by_rank {State ActorId AccountId IxPayload : Type}
    {lts : SealevelLts State ActorId AccountId IxPayload}
    {Inv : State → Prop} {u : ActorId} {μ κ : State → Nat}
    {honestAct : State → SealevelAction ActorId AccountId IxPayload} {Goal : State → Prop}
    {J K : Nat} {tr : Nat → State} {act : Nat → SealevelAction ActorId AccountId IxPayload}
    (hInvTrace : ∀ k, Inv (tr k))
    (hCap : ∀ s, Inv s → κ s ≤ K)
    (hMust : ∀ s, Inv s → MustExit lts u μ κ honestAct Goal s)
    (hJust : VanGlabbeekJust lts (fun a => a.actor = u) J tr act) :
    ∀ r t, rank K μ κ (tr t) ≤ r → ∃ k, k ≤ (J + 1) * r ∧ Goal (tr (t + k))
  | 0, t, hr => by
    cases hMust (tr t) (hInvTrace t) with
    | reached hG => exact ⟨0, Nat.zero_le _, hG⟩
    | step _ _ hEn hDrop _ =>
      obtain ⟨s_u, hs_u⟩ := hEn
      have hLt := hDrop s_u hs_u
      unfold rank at hr
      have hMulZero : μ (tr t) * (K + 1) = 0 := by omega
      rcases Nat.mul_eq_zero.mp hMulZero with _ | _
      · omega
      · omega
  | r + 1, t, hr => by
    cases hMust (tr t) (hInvTrace t) with
    | reached hG => exact ⟨0, Nat.zero_le _, hG⟩
    | step _ hActU hEn _ _ =>
      obtain ⟨δ, hδLe, hResp⟩ := hJust.2 t (honestAct (tr t)) hActU hEn
      obtain ⟨δ₀, hδ₀Le, hResp₀, hMin⟩ := first_just_response δ hResp
      by_cases hEarly : ∃ i, i ≤ δ₀ ∧ Goal (tr (t + i))
      · obtain ⟨i, hiLe, hG⟩ := hEarly
        have h1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
        have := Nat.mul_le_mul_left (J + 1) h1
        exact ⟨i, Nat.le_trans hiLe (Nat.le_trans hδ₀Le (Nat.le_trans hδLe (by omega))), hG⟩
      · have hNoInt : ∀ i, i < δ₀ → ¬ Goal (tr (t + i)) ∧ ¬ Interferes (act (t + i)) (honestAct (tr t)) :=
          fun i hi => ⟨fun hg => hEarly ⟨i, Nat.le_of_lt hi, hg⟩, hMin i hi⟩
        have hPref := noninterfering_prefix_pres hInvTrace hJust.1 hMust t hNoInt δ₀ (Nat.le_refl _)
        have hRankδ₀ : rank K μ κ (tr (t + δ₀)) ≤ r + 1 :=
          Nat.le_trans (rank_le_of_le hPref.2.1 hPref.2.2) hr
        cases hMust _ (hInvTrace (t + δ₀)) with
        | reached hG => exact absurd hG fun hg => hEarly ⟨δ₀, Nat.le_refl _, hg⟩
        | step _ _ _ hDropδ₀ hAdvδ₀ =>
          have hLex : LexDec μ κ (tr (t + δ₀ + 1)) (tr (t + δ₀)) := by
            cases hResp₀ with
            | fired hFired =>
              have hStepU : lts.step (tr (t + δ₀)) (honestAct (tr (t + δ₀))) (tr (t + δ₀ + 1)) := by
                rw [hPref.1, ← hFired]
                exact hJust.1 (t + δ₀)
              exact Or.inl (hDropδ₀ _ hStepU)
            | interfere hInt =>
              have hIntδ₀ : Interferes (act (t + δ₀)) (honestAct (tr (t + δ₀))) := by
                rw [hPref.1]
                exact hInt
              exact (hAdvδ₀ (act (t + δ₀)) (tr (t + δ₀ + 1)) (hJust.1 (t + δ₀))).2 hIntδ₀
          have hRank' : rank K μ κ (tr (t + δ₀ + 1)) ≤ r :=
            Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le
              (rank_lt_of_lexDec hLex (hCap _ (hInvTrace _))) hRankδ₀)
          obtain ⟨k', hk'Le, hG'⟩ := liveness_by_rank hInvTrace hCap hMust hJust r (t + δ₀ + 1) hRank'
          refine ⟨δ₀ + 1 + k', ?_, ?_⟩
          · rw [Nat.mul_succ]
            omega
          · rwa [show t + (δ₀ + 1 + k') = (t + δ₀ + 1) + k' from by omega]

/-- **Universal Bounded Sovereign Exit Theorem**:
    Whenever `Inv` is a trace invariant bounding `κ ≤ K` and every `Inv`-state satisfies
    `MustExit`, EVERY `J`-just trace starting in `Inv` reaches `Goal` within
    `exitBound J K (μ (tr 0)) (κ (tr 0))` steps! -/
theorem mustExit_implies_just_liveness {State ActorId AccountId IxPayload : Type}
    {lts : SealevelLts State ActorId AccountId IxPayload}
    {Inv : State → Prop} {u : ActorId} {μ κ : State → Nat}
    {honestAct : State → SealevelAction ActorId AccountId IxPayload} {Goal : State → Prop}
    {J K : Nat}
    (hInvPres : ∀ s a s', Inv s → lts.step s a s' → Inv s')
    (hCap : ∀ s, Inv s → κ s ≤ K)
    (hMust : ∀ s, Inv s → MustExit lts u μ κ honestAct Goal s)
    (tr : Nat → State) (act : Nat → SealevelAction ActorId AccountId IxPayload)
    (hJust : VanGlabbeekJust lts (fun a => a.actor = u) J tr act)
    (hInv0 : Inv (tr 0)) :
    ∃ k, k ≤ exitBound J K (μ (tr 0)) (κ (tr 0)) ∧ Goal (tr k) := by
  have hInvTrace : ∀ t, Inv (tr t) := by
    intro t
    induction t with
    | zero => exact hInv0
    | succ t ih => exact hInvPres _ _ _ ih (hJust.1 t)
  obtain ⟨k, hk, hG⟩ :=
    liveness_by_rank hInvTrace hCap hMust hJust (rank K μ κ (tr 0)) 0 (Nat.le_refl _)
  exact ⟨k, hk, by simpa using hG⟩

/-! ## 3. Anti-Regression Theorem (Timer / Progress Resets Block `MustExit`) -/

/-- If an interfering adversarial step `s →[a_E] s_E` does not decrease `(μ, κ)` lexicographically
    (`μ s ≤ μ s_E` and `μ s = μ s_E → κ s ≤ κ s_E`, as in #181 `CancelVaultAmmExit` resets), then
    `MustExit` is provably UNPROVABLE at `s` whenever `¬ Goal s`. -/
theorem mustExit_impossible_on_reset {State ActorId AccountId IxPayload : Type}
    {lts : SealevelLts State ActorId AccountId IxPayload}
    {u : ActorId} {μ κ : State → Nat}
    {honestAct : State → SealevelAction ActorId AccountId IxPayload} {Goal : State → Prop}
    {s s_E : State} {a_E : SealevelAction ActorId AccountId IxPayload}
    (hNotGoal : ¬ Goal s)
    (hStep : lts.step s a_E s_E)
    (hInt : Interferes a_E (honestAct s))
    (hResetMu : μ s ≤ μ s_E)
    (hResetKappa : μ s = μ s_E → κ s ≤ κ s_E) :
    ¬ MustExit lts u μ κ honestAct Goal s := by
  intro hm
  cases hm with
  | reached hG => exact hNotGoal hG
  | step _ _ _ _ hAdv =>
    have hLex := (hAdv a_E s_E hStep).2 hInt
    rcases hLex with hm | ⟨hm, hk⟩
    · omega
    · have hκ := hResetKappa hm.symm
      omega

end Percolator.Verify.AbstractJustMustExit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractJustMustExit."
