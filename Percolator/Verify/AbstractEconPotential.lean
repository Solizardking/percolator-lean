import Percolator.Verify.AbstractSealevelLts

/-!
Rational UC incentive compatibility and quantitative `α`-grief-repellence via telescoping
potentials (Issue #191).

Defines single-step No-Arbitrage (`ΔWealth_C + ΔΦ ≤ 0`) and `α`-Grief-Repellence
(`cost + (-ΔWealth_C) ≥ α * (ΔV_u + β * Δμ)`), and proves universal `n`-step telescoping
theorems lifting local single-step accounting to arbitrary `n`-step adaptive coalition
strategies.
-/

namespace Percolator.Verify.AbstractEconPotential

open Percolator.Verify.AbstractSealevelLts

/-! ## 1. Finite Sums & Telescoping Identities -/

/-- Sum of an `Int`-valued step sequence over `0 ≤ t < n`. -/
def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

/-- Sum of a `Nat`-valued step sequence over `0 ≤ t < n`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat f n + f n

theorem sumNat_cast_int (f : Nat → Nat) (n : Nat) :
    (sumNat f n : Int) = sumInt (fun t => (f t : Int)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat, sumInt, Int.natCast_add, ih]

theorem telescope_int (f : Nat → Int) (n : Nat) :
    sumInt (fun t => f (t + 1) - f t) n = f n - f 0 := by
  induction n with
  | zero =>
    simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih]
    omega

theorem telescope_neg_int (f : Nat → Int) (n : Nat) :
    sumInt (fun t => f t - f (t + 1)) n = f 0 - f n := by
  induction n with
  | zero =>
    simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_add (f g : Nat → Int) (n : Nat) :
    sumInt (fun t => f t + g t) n = sumInt f n + sumInt g n := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_mul_const (c : Int) (f : Nat → Int) (n : Nat) :
    sumInt (fun t => c * f t) n = c * sumInt f n := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih, Int.mul_add]

theorem sumInt_zero (n : Nat) : sumInt (fun _ => (0 : Int)) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumInt, ih]

theorem sumInt_le_of_step {f g : Nat → Int} (n : Nat) (h : ∀ t, t < n → f t ≤ g t) :
    sumInt f n ≤ sumInt g n := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    have hPrev := ih (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have hLast := h n (Nat.lt_succ_self n)
    simp only [sumInt]
    omega

/-! ## 2. Local Single-Step Economic Predicates -/

/-- Coalition wealth summed across a finite coalition roster `C`. -/
def coalitionWealth {State ActorId : Type} (C : List ActorId) (bal : State → ActorId → Int)
    (s : State) : Int :=
  (C.map (bal s)).sum

/-- Local single-step No-Arbitrage / Incentive Compatibility:
    `ΔWealth_C + ΔΦ ≤ 0` across transition `s → s'`. -/
def NoArbitrageStep {State : Type} (wealthC phi : State → Int) (s s' : State) : Prop :=
  (wealthC s' - wealthC s) + (phi s' - phi s) ≤ 0

/-- Local single-step `α`-Grief-Repellence:
    whenever `s → s'` incurs coalition cost `cost`, changes coalition wealth by `wealthC s' - wealthC s`,
    reduces victim `u`'s payout by `valU s - valU s'`, and changes exit latency by `μ s' - μ s`,
    `cost + (-ΔWealth_C) ≥ α * (lossV + β * Δμ)`. -/
def AlphaGriefRepellentStep {State : Type} (wealthC valU : State → Int) (μ : State → Nat)
    (α β : Int) (cost : Nat) (s s' : State) : Prop :=
  (cost : Int) + (wealthC s - wealthC s') ≥
    α * ((valU s - valU s') + β * ((μ s' : Int) - (μ s : Int)))

/-- Cumulative action cost paid by coalition `C` over `n` steps. -/
def coalitionCost {ActorId AccountId IxPayload : Type}
    (C : ActorId → Prop) [DecidablePred C]
    (act : Nat → SealevelAction ActorId AccountId IxPayload) (n : Nat) : Nat :=
  sumNat (fun t => if C (act t).actor then (act t).cost else 0) n

/-! ## 3. Universal `n`-Step Telescoping Theorems -/

/-- **Universal `n`-Step No-Arbitrage Theorem (`econ_no_arbitrage_trace`)**:
    Any `n`-step trace under invariant `Inv` where every reachable transition satisfies
    `NoArbitrageStep wealthC phi` obeys `(wealthC (tr n) - wealthC (tr 0)) + (phi (tr n) - phi (tr 0)) ≤ 0`. -/
theorem econ_no_arbitrage_trace {State ActorId AccountId IxPayload : Type}
    {lts : SealevelLts State ActorId AccountId IxPayload}
    {Inv : State → Prop} {wealthC phi : State → Int}
    (hInvPres : ∀ s a s', Inv s → lts.step s a s' → Inv s')
    (hLocal : ∀ s a s', Inv s → lts.step s a s' → NoArbitrageStep wealthC phi s s')
    {tr : Nat → State} {act : Nat → SealevelAction ActorId AccountId IxPayload}
    {n : Nat} (hTrace : ValidTracePrefix lts tr act n) (hInv0 : Inv (tr 0)) :
    (wealthC (tr n) - wealthC (tr 0)) + (phi (tr n) - phi (tr 0)) ≤ 0 := by
  have hInvAt : ∀ t, t ≤ n → Inv (tr t) := by
    intro t ht
    induction t with
    | zero => exact hInv0
    | succ t ih =>
      exact hInvPres _ _ _ (ih (Nat.le_of_succ_le ht)) (hTrace t ht)
  have hSum := sumInt_le_of_step n (f := fun t =>
      (wealthC (tr (t + 1)) - wealthC (tr t)) + (phi (tr (t + 1)) - phi (tr t)))
    (g := fun _ => 0) (fun t ht => hLocal _ _ _ (hInvAt t (Nat.le_of_lt ht)) (hTrace t ht))
  rw [sumInt_add, telescope_int (fun t => wealthC (tr t)), telescope_int (fun t => phi (tr t)),
    sumInt_zero] at hSum
  exact hSum

/-- Non-negative potential corollary: coalition net wealth extraction over `n` steps is bounded
    by the initial protocol potential `phi (tr 0)`. -/
theorem econ_no_arbitrage_potential_bound {State ActorId AccountId IxPayload : Type}
    {lts : SealevelLts State ActorId AccountId IxPayload}
    {Inv : State → Prop} {wealthC phi : State → Int}
    (hInvPres : ∀ s a s', Inv s → lts.step s a s' → Inv s')
    (hLocal : ∀ s a s', Inv s → lts.step s a s' → NoArbitrageStep wealthC phi s s')
    (hNonNeg : ∀ s, Inv s → 0 ≤ phi s)
    {tr : Nat → State} {act : Nat → SealevelAction ActorId AccountId IxPayload}
    {n : Nat} (hTrace : ValidTracePrefix lts tr act n) (hInv0 : Inv (tr 0)) :
    wealthC (tr n) - wealthC (tr 0) ≤ phi (tr 0) := by
  have hInvN : Inv (tr n) := by
    induction n with
    | zero => exact hInv0
    | succ k ih =>
      exact hInvPres _ _ _ (ih (fun t ht => hTrace t (Nat.lt_succ_of_lt ht))) (hTrace k (Nat.lt_succ_self k))
  have hTel := econ_no_arbitrage_trace hInvPres hLocal hTrace hInv0
  have hPhiN := hNonNeg (tr n) hInvN
  omega

/-- **Universal `n`-Step `α`-Grief-Repellence Theorem (`econ_alpha_grief_repellent_trace`)**:
    Lifts local `α`-grief-repellence across arbitrary `n`-step traces. -/
theorem econ_alpha_grief_repellent_trace {State : Type}
    {wealthC valU : State → Int} {μ : State → Nat} {α β : Int}
    {stepCost : Nat → Nat} {tr : Nat → State} {n : Nat}
    (hLocal : ∀ t, t < n →
      AlphaGriefRepellentStep wealthC valU μ α β (stepCost t) (tr t) (tr (t + 1))) :
    (sumNat stepCost n : Int) + (wealthC (tr 0) - wealthC (tr n)) ≥
      α * ((valU (tr 0) - valU (tr n)) + β * ((μ (tr n) : Int) - (μ (tr 0) : Int))) := by
  have hSum := sumInt_le_of_step n
    (f := fun t => α * ((valU (tr t) - valU (tr (t + 1))) +
      β * ((μ (tr (t + 1)) : Int) - (μ (tr t) : Int))))
    (g := fun t => (stepCost t : Int) + (wealthC (tr t) - wealthC (tr (t + 1))))
    (fun t ht => hLocal t ht)
  rw [sumInt_mul_const, sumInt_add, sumInt_mul_const, telescope_neg_int,
    telescope_int (fun t => (μ (tr t) : Int))] at hSum
  rw [sumInt_add, ← sumNat_cast_int, telescope_neg_int] at hSum
  exact hSum

/-- Adaptive coalition `n`-step grief-repellence: splits trace steps into coalition moves
    (obeying `AlphaGriefRepellentStep` at cost `(act t).cost`) and non-coalition honest moves
    (coalition-wealth-neutral, non-diluting `valU s ≤ valU s'`, and latency-reducing `μ s' ≤ μ s`). -/
theorem econ_adaptive_coalition_grief_repellent_trace {State ActorId AccountId IxPayload : Type}
    {lts : SealevelLts State ActorId AccountId IxPayload}
    {Inv : State → Prop} {C : ActorId → Prop} [DecidablePred C]
    {wealthC valU : State → Int} {μ : State → Nat} {α β : Int}
    (hAlpha : 0 ≤ α) (hBeta : 0 ≤ β)
    (hInvPres : ∀ s a s', Inv s → lts.step s a s' → Inv s')
    (hCoal : ∀ s a s', Inv s → lts.step s a s' → C a.actor →
      AlphaGriefRepellentStep wealthC valU μ α β a.cost s s')
    (hHon : ∀ s a s', Inv s → lts.step s a s' → ¬ C a.actor →
      wealthC s' = wealthC s ∧ valU s ≤ valU s' ∧ μ s' ≤ μ s)
    {tr : Nat → State} {act : Nat → SealevelAction ActorId AccountId IxPayload}
    {n : Nat} (hTrace : ValidTracePrefix lts tr act n) (hInv0 : Inv (tr 0)) :
    (coalitionCost C act n : Int) + (wealthC (tr 0) - wealthC (tr n)) ≥
      α * ((valU (tr 0) - valU (tr n)) + β * ((μ (tr n) : Int) - (μ (tr 0) : Int))) := by
  have hInvAt : ∀ t, t ≤ n → Inv (tr t) := by
    intro t ht
    induction t with
    | zero => exact hInv0
    | succ t ih => exact hInvPres _ _ _ (ih (Nat.le_of_succ_le ht)) (hTrace t ht)
  refine econ_alpha_grief_repellent_trace (stepCost := fun t => if C (act t).actor then (act t).cost else 0)
    (fun t ht => ?_)
  have hInvT := hInvAt t (Nat.le_of_lt ht)
  have hStepT := hTrace t ht
  by_cases hc : C (act t).actor
  · simp only [hc, ↓reduceIte]
    exact hCoal _ _ _ hInvT hStepT hc
  · simp only [hc, ↓reduceIte]
    obtain ⟨hW, hV, hM⟩ := hHon _ _ _ hInvT hStepT hc
    have hLossLe : valU (tr t) - valU (tr (t + 1)) ≤ 0 := by omega
    have hMuLe : (μ (tr (t + 1)) : Int) - (μ (tr t) : Int) ≤ 0 := by omega
    have hProdBeta : β * ((μ (tr (t + 1)) : Int) - (μ (tr t) : Int)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos hBeta hMuLe
    have hSumLe : (valU (tr t) - valU (tr (t + 1))) +
        β * ((μ (tr (t + 1)) : Int) - (μ (tr t) : Int)) ≤ 0 := by omega
    have hProdAlpha : α * ((valU (tr t) - valU (tr (t + 1))) +
        β * ((μ (tr (t + 1)) : Int) - (μ (tr t) : Int))) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos hAlpha hSumLe
    change _ ≥ _
    omega

/-! ## 4. Concrete `decide +kernel` Economic Conservation Witness -/

private def wWealth : Nat → Int
  | 0 => 1000
  | 1 => 700
  | _ => 700

private def wPhi : Nat → Int
  | 0 => 500
  | 1 => 800
  | _ => 600

/-- Concrete `decide +kernel` witness: deposit/burn steps obey `NoArbitrageStep` and telescope
    to `(wealth 2 - wealth 0) + (phi 2 - phi 0) ≤ 0`. -/
theorem econ_potential_witness :
    NoArbitrageStep wWealth wPhi 0 1 ∧
    NoArbitrageStep wWealth wPhi 1 2 ∧
    (wWealth 2 - wWealth 0) + (wPhi 2 - wPhi 0) ≤ 0 := by
  dsimp only [NoArbitrageStep, wWealth, wPhi]
  decide +kernel

end Percolator.Verify.AbstractEconPotential

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractEconPotential."
