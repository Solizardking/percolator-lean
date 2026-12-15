import LeanSVM.Verify.Hygiene

/-!
Sealevel resource-indexed LTS and true-concurrency independence (Issue #191).

Models Solana `AccountMeta` read/write lock sets (`reads`, `writes`) alongside economic flow
(`cost`, `deltaVal`) in `SealevelAction`, defines asymmetric `Interferes` and symmetric
`Independent`, proves the universal Sealevel Diamond commutation law from read/write lock-set
confinement (`ResourceConstrained`), and provides a `decide +kernel` witness.
-/

namespace Percolator.Verify.AbstractSealevelLts

/-! ## 1. Sealevel Actions & Lock-Set Independence -/

/-- Decidable list disjointness: no element of `xs` appears in `ys`. -/
def DisjointLocks {α : Type} (xs ys : List α) : Prop :=
  ∀ x, x ∈ xs → x ∉ ys

/-- Boolean disjointness check for `decide +kernel` witnesses. -/
def disjointLocksB {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  xs.all (fun x => !ys.contains x)

theorem disjointLocksB_iff {α : Type} [DecidableEq α] (xs ys : List α) :
    disjointLocksB xs ys = true ↔ DisjointLocks xs ys := by
  unfold disjointLocksB DisjointLocks
  rw [List.all_eq_true]
  constructor
  · intro h x hx hmem
    have hb := h x hx
    simp [hmem] at hb
  · intro h x hx
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    exact h x hx

instance {α : Type} [DecidableEq α] (xs ys : List α) : Decidable (DisjointLocks xs ys) :=
  decidable_of_iff (disjointLocksB xs ys = true) (disjointLocksB_iff xs ys)

theorem disjointLocks_symm {α : Type} {xs ys : List α} (h : DisjointLocks xs ys) :
    DisjointLocks ys xs :=
  fun y hy hx => h y hx hy

theorem disjointLocks_append_right {α : Type} {xs ys zs : List α} :
    DisjointLocks xs (ys ++ zs) ↔ DisjointLocks xs ys ∧ DisjointLocks xs zs := by
  constructor
  · intro h
    exact ⟨fun x hx hy => h x hx (List.mem_append.mpr (Or.inl hy)),
      fun x hx hz => h x hx (List.mem_append.mpr (Or.inr hz))⟩
  · rintro ⟨hy, hz⟩ x hx hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hy x hx h1
    · exact hz x hx h2

/-- A Sealevel transaction action carrying Solana `reads`/`writes` lock sets and economic flow. -/
structure SealevelAction (ActorId AccountId IxPayload : Type) where
  actor    : ActorId
  reads    : List AccountId
  writes   : List AccountId
  cost     : Nat
  deltaVal : ActorId → Int
  payload  : IxPayload

/-- `a₁` interferes with `a₂` when `a₁.writes` overlaps `a₂.reads ++ a₂.writes`. -/
def Interferes {ActorId AccountId IxPayload : Type}
    (a₁ a₂ : SealevelAction ActorId AccountId IxPayload) : Prop :=
  ¬ DisjointLocks a₁.writes (a₂.reads ++ a₂.writes)

/-- Two actions are independent when neither interferes with the other. -/
def Independent {ActorId AccountId IxPayload : Type}
    (a₁ a₂ : SealevelAction ActorId AccountId IxPayload) : Prop :=
  ¬ Interferes a₁ a₂ ∧ ¬ Interferes a₂ a₁

instance {ActorId AccountId IxPayload : Type} [DecidableEq AccountId]
    (a₁ a₂ : SealevelAction ActorId AccountId IxPayload) : Decidable (Interferes a₁ a₂) :=
  inferInstanceAs (Decidable (¬ DisjointLocks a₁.writes (a₂.reads ++ a₂.writes)))

instance {ActorId AccountId IxPayload : Type} [DecidableEq AccountId]
    (a₁ a₂ : SealevelAction ActorId AccountId IxPayload) : Decidable (Independent a₁ a₂) :=
  inferInstanceAs (Decidable (¬ Interferes a₁ a₂ ∧ ¬ Interferes a₂ a₁))

theorem not_interferes_iff {ActorId AccountId IxPayload : Type}
    {a₁ a₂ : SealevelAction ActorId AccountId IxPayload} :
    ¬ Interferes a₁ a₂ ↔ DisjointLocks a₁.writes (a₂.reads ++ a₂.writes) :=
  Classical.not_not

theorem independent_symm {ActorId AccountId IxPayload : Type}
    {a₁ a₂ : SealevelAction ActorId AccountId IxPayload}
    (h : Independent a₁ a₂) : Independent a₂ a₁ :=
  ⟨h.2, h.1⟩

/-! ## 2. Resource-Indexed LTS, Enabledness, and Trace Semantics -/

/-- Labeled transition system indexed by `SealevelAction`. -/
structure SealevelLts (State ActorId AccountId IxPayload : Type) where
  step : State → SealevelAction ActorId AccountId IxPayload → State → Prop

/-- Inductive step wrapper so existential witnesses remain cleanly bound under Hygiene. -/
inductive LtsStep {State Act : Type} (stepRel : State → Act → State → Prop) :
    State → Act → State → Prop where
  | mk {s : State} {a : Act} {s' : State} : stepRel s a s' → LtsStep stepRel s a s'

/-- An action `a` is enabled at state `s` when some successor `s'` exists. -/
inductive Enabled {State ActorId AccountId IxPayload : Type}
    (lts : SealevelLts State ActorId AccountId IxPayload)
    (s : State) (a : SealevelAction ActorId AccountId IxPayload) : Prop where
  | intro (s' : State) : lts.step s a s' → Enabled lts s a

theorem Enabled.elim {State ActorId AccountId IxPayload : Type}
    {lts : SealevelLts State ActorId AccountId IxPayload}
    {s : State} {a : SealevelAction ActorId AccountId IxPayload}
    (h : Enabled lts s a) : ∃ s', LtsStep lts.step s a s' := by
  obtain ⟨s', hs⟩ := h
  exact ⟨s', .mk hs⟩

/-- Finite execution trace of length `n` starting at `tr 0`. -/
def ValidTracePrefix {State ActorId AccountId IxPayload : Type}
    (lts : SealevelLts State ActorId AccountId IxPayload)
    (tr : Nat → State) (act : Nat → SealevelAction ActorId AccountId IxPayload) (n : Nat) : Prop :=
  ∀ t, t < n → lts.step (tr t) (act t) (tr (t + 1))

/-- Infinite execution trace of a `SealevelLts`. -/
def ValidTrace {State ActorId AccountId IxPayload : Type}
    (lts : SealevelLts State ActorId AccountId IxPayload)
    (tr : Nat → State) (act : Nat → SealevelAction ActorId AccountId IxPayload) : Prop :=
  ∀ t, lts.step (tr t) (act t) (tr (t + 1))

theorem validTrace_prefix {State ActorId AccountId IxPayload : Type}
    {lts : SealevelLts State ActorId AccountId IxPayload}
    {tr : Nat → State} {act : Nat → SealevelAction ActorId AccountId IxPayload}
    (h : ValidTrace lts tr act) (n : Nat) : ValidTracePrefix lts tr act n :=
  fun t _ => h t

/-! ## 3. Sealevel Resource Confinement & Universal Diamond Commutation -/

/-- Two account stores agree on a lock list `xs`. -/
def AgreeOn {AccountId Val : Type} (xs : List AccountId) (s₁ s₂ : AccountId → Val) : Prop :=
  ∀ k, k ∈ xs → s₁ k = s₂ k

/-- Resource-soundness of a Sealevel store LTS: each action reads only `reads ++ writes` and
    modifies only `writes`, determining updated written slots purely from `reads ++ writes`. -/
structure ResourceConstrained {ActorId AccountId IxPayload Val : Type}
    (lts : SealevelLts (AccountId → Val) ActorId AccountId IxPayload) : Prop where
  writes_within : ∀ s a s' k, lts.step s a s' → k ∉ a.writes → s' k = s k
  reads_det : ∀ s₁ s₂ a s₁',
    AgreeOn (a.reads ++ a.writes) s₁ s₂ →
    lts.step s₁ a s₁' →
    ∃ s₂', LtsStep lts.step s₂ a s₂' ∧ AgreeOn a.writes s₁' s₂'

/-- Non-interference (`¬ Interferes a₁ a₂`) preserves enabledness of `a₂` across `a₁`. -/
theorem noninterfering_preserves_enabled {ActorId AccountId IxPayload Val : Type}
    {lts : SealevelLts (AccountId → Val) ActorId AccountId IxPayload}
    (hRes : ResourceConstrained lts) {s s₁ : AccountId → Val}
    {a₁ a₂ : SealevelAction ActorId AccountId IxPayload}
    (hNoInt : ¬ Interferes a₁ a₂) (hStep : lts.step s a₁ s₁)
    (hEn : Enabled lts s a₂) : Enabled lts s₁ a₂ := by
  have hDisj : DisjointLocks a₁.writes (a₂.reads ++ a₂.writes) := not_interferes_iff.mp hNoInt
  obtain ⟨s₂, hs₂⟩ := hEn
  have hAgree : AgreeOn (a₂.reads ++ a₂.writes) s s₁ := by
    intro k hk
    have hkNotW : k ∉ a₁.writes := fun hw => hDisj k hw hk
    exact (hRes.writes_within s a₁ s₁ k hStep hkNotW).symm
  obtain ⟨s₁₂, hs₁₂, _⟩ := hRes.reads_det s s₁ a₂ s₂ hAgree hs₂
  cases hs₁₂ with
  | mk hStep₁₂ => exact ⟨s₁₂, hStep₁₂⟩

/-- Universal Sealevel Diamond theorem: independent actions from the same store commute to an
    identical merged post-store `s₁₂ = s₂₁`. -/
theorem sealevel_diamond {ActorId AccountId IxPayload Val : Type}
    {lts : SealevelLts (AccountId → Val) ActorId AccountId IxPayload}
    (hRes : ResourceConstrained lts) {s s₁ s₂ : AccountId → Val}
    {a₁ a₂ : SealevelAction ActorId AccountId IxPayload}
    (hInd : Independent a₁ a₂) (h₁ : lts.step s a₁ s₁) (h₂ : lts.step s a₂ s₂) :
    ∃ sJoin, LtsStep lts.step s₁ a₂ sJoin ∧ LtsStep lts.step s₂ a₁ sJoin := by
  have hD₁₂ : DisjointLocks a₁.writes (a₂.reads ++ a₂.writes) := not_interferes_iff.mp hInd.1
  have hD₂₁ : DisjointLocks a₂.writes (a₁.reads ++ a₁.writes) := not_interferes_iff.mp hInd.2
  have hAg₁ : AgreeOn (a₂.reads ++ a₂.writes) s s₁ := fun k hk =>
    (hRes.writes_within s a₁ s₁ k h₁ (fun hw => hD₁₂ k hw hk)).symm
  have hAg₂ : AgreeOn (a₁.reads ++ a₁.writes) s s₂ := fun k hk =>
    (hRes.writes_within s a₂ s₂ k h₂ (fun hw => hD₂₁ k hw hk)).symm
  obtain ⟨s₁₂, hs₁₂, hW₂⟩ := hRes.reads_det s s₁ a₂ s₂ hAg₁ h₂
  obtain ⟨s₂₁, hs₂₁, hW₁⟩ := hRes.reads_det s s₂ a₁ s₁ hAg₂ h₁
  cases hs₁₂ with
  | mk step₁₂ =>
    cases hs₂₁ with
    | mk step₂₁ =>
      have hEq : s₁₂ = s₂₁ := by
        funext k
        by_cases hk₁ : k ∈ a₁.writes
        · have hk₂ : k ∉ a₂.writes := fun hw₂ =>
            (disjointLocks_append_right.mp hD₁₂).2 k hk₁ hw₂
          have e₁ := hRes.writes_within s₁ a₂ s₁₂ k step₁₂ hk₂
          have e₂ := hW₁ k hk₁
          exact e₁.trans e₂
        · by_cases hk₂ : k ∈ a₂.writes
          · have e₁ := hW₂ k hk₂
            have e₂ := hRes.writes_within s₂ a₁ s₂₁ k step₂₁ hk₁
            exact e₁.symm.trans e₂.symm
          · have e₁ := (hRes.writes_within s₁ a₂ s₁₂ k step₁₂ hk₂).trans
              (hRes.writes_within s a₁ s₁ k h₁ hk₁)
            have e₂ := (hRes.writes_within s₂ a₁ s₂₁ k step₂₁ hk₁).trans
              (hRes.writes_within s a₂ s₂ k h₂ hk₂)
            exact e₁.trans e₂.symm
      subst hEq
      exact ⟨s₁₂, .mk step₁₂, .mk step₂₁⟩

/-- Alias emphasizing symmetric commutation of independent Sealevel transactions. -/
theorem independent_commutes {ActorId AccountId IxPayload Val : Type}
    {lts : SealevelLts (AccountId → Val) ActorId AccountId IxPayload}
    (hRes : ResourceConstrained lts) {s s₁ s₂ : AccountId → Val}
    {a₁ a₂ : SealevelAction ActorId AccountId IxPayload}
    (hInd : Independent a₁ a₂) (h₁ : lts.step s a₁ s₁) (h₂ : lts.step s a₂ s₂) :
    ∃ sJoin, LtsStep lts.step s₁ a₂ sJoin ∧ LtsStep lts.step s₂ a₁ sJoin :=
  sealevel_diamond hRes hInd h₁ h₂

/-! ## 4. Concrete `decide +kernel` Witness -/

private def wActA : SealevelAction Nat Nat Nat :=
  { actor := 1, reads := [0], writes := [1], cost := 5, deltaVal := fun _ => 0, payload := 10 }

private def wActB : SealevelAction Nat Nat Nat :=
  { actor := 2, reads := [0], writes := [2], cost := 5, deltaVal := fun _ => 0, payload := 20 }

private def wActC : SealevelAction Nat Nat Nat :=
  { actor := 3, reads := [1], writes := [2], cost := 5, deltaVal := fun _ => 0, payload := 30 }

/-- Concrete `decide +kernel` witness: disjoint writes `[1]` and `[2]` reading `[0]` are
    independent, whereas writing `[2]` vs reading `[1]` (and writing `[1]` vs reading `[1]`)
    violates independence. -/
theorem sealevel_lock_witness :
    Independent wActA wActB ∧ ¬ Independent wActA wActC ∧ Interferes wActA wActC := by
  decide +kernel

end Percolator.Verify.AbstractSealevelLts

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSealevelLts."
