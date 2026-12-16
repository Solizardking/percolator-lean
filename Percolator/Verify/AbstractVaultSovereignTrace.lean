import Percolator.Verify.AbstractVaultSovereignExit

/-!
Constructive concrete executions of the PercolatorVault #191 Sovereign Exit LTS (Issue #195):
from ANY invariant state where the compiled Op 3 is ready (flat, or open-leg gate with
`totalIm > 0`), `vault_concrete_wd_step` builds the dispatched withdrawal step and
`vault_concrete_just_trace_of_ready` extends it to an infinite `1`-just `ValidTrace`.
`vault_concrete_arm_step` and `vault_concrete_unwind_step` are the gate-closed route: Op 7, then
reducing fills, each discharged from the progress obligations carried by `VaultConcInv`.
-/

namespace Percolator.Verify.AbstractVaultSovereignTrace

open LeanSVM LeanSVM.AccountView Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractJustMustExit
open Percolator.Verify.AbstractVaultSovereignModel Percolator.Verify.AbstractVaultSovereignConcState
open Percolator.Verify.AbstractVaultSovereignConcTx Percolator.Verify.AbstractVaultSovereignConcWd
open Percolator.Verify.AbstractVaultSovereignExit

private theorem wd_keeps_slot {u : Nat} {s s' : VaultAbsState}
    (h : VaultAbsStep u s (mkVaultAct u .withdrawPending) s') : s'.slot = s.slot := by
  cases h
  rfl

/-- The dispatched withdrawal step exists whenever the user is queued, matured and Op 3 is ready. -/
theorem vault_concrete_wd_step {K : Nat} (u : Nat) (c : VaultConcState K)
    (hPos : 0 < (absOfConc c.raw).userPending) (hGe : (absOfConc c.raw).unlockSlot ≤ (absOfConc c.raw).slot)
    (hReady : (absOfConc c.raw).totalIm = 0 ∨ ConcOp3Open c.raw) :
    ∃ c', VaultConcStep K u c (mkVaultAct u .withdrawPending) c' ∧ (absOfConc c'.raw).userPending = 0 ∧
      (absOfConc c'.raw).slot = (absOfConc c.raw).slot ∧
      PercolatorVault.dispatch c.raw.wdInput c.raw.svm = .ok () c'.raw.svm := by
  obtain ⟨v, hDisp, hZero, hStepA, hFr⟩ := wd_core u c.inv.base hPos hGe hReady
  exact ⟨⟨{ c.raw with svm := v }, wd_post_inv c.inv.base hPos hFr hZero hStepA⟩,
    VaultConcStep.wd hPos hGe hReady hDisp rfl, hZero, wd_keeps_slot hStepA, hDisp⟩

/-- Gate closed and not yet armed: the invariant's Op 7 obligation yields the user's dispatched
    `requestAmmExit` step, which arms the exit mode and leaves the inventory untouched. -/
theorem vault_concrete_arm_step {K : Nat} (u : Nat) (c : VaultConcState K)
    (hN : NeedsUnwind (absOfConc c.raw)) (hA : (absOfConc c.raw).armed = false) :
    ∃ c', VaultConcStep K u c (mkVaultAct u .requestAmmExit) c' ∧ (absOfConc c'.raw).armed = true ∧
      (absOfConc c'.raw).totalIm = (absOfConc c.raw).totalIm := by
  obtain ⟨t, c', hW, hInv'⟩ := c.inv.armReady hN hA
  refine ⟨⟨c', hInv'⟩, VaultConcStep.arm t (fun _ => hN) hW, ?_, ?_⟩
  · change (absOfConc c').armed = true
    rw [hW.commit, abs_commitAmm hW.amm.sep]
    exact decide_eq_true hW.armedPost
  · change (absOfConc c').totalIm = _
    rw [hW.commit, abs_commitAmm hW.amm.sep]

/-- Gate closed and armed: the invariant's live-counterparty obligation yields a dispatched Core
    `TradeWithMatcher` fill by the user that strictly reduces `totalIm`. -/
theorem vault_concrete_unwind_step {K : Nat} (u : Nat) (c : VaultConcState K)
    (hN : NeedsUnwind (absOfConc c.raw)) (hA : (absOfConc c.raw).armed = true) :
    ∃ c', VaultConcStep K u c (mkVaultAct u .tradeWithMatcher) c' ∧
      (absOfConc c'.raw).totalIm < (absOfConc c.raw).totalIm := by
  obtain ⟨t, c', hW, hInv'⟩ := c.inv.unwindReady hN hA
  exact ⟨⟨c', hInv'⟩, VaultConcStep.unwind t (fun _ => hN) hW, unwindW_reduces hW⟩

private def advOrIdle {K : Nat} (n : Nat) (c : VaultConcState K) : VaultConcState K :=
  match n with
  | 0 => c
  | k + 1 =>
    let cur := advOrIdle k c
    if h : cur.raw.svm.slot.toNat + 1 < UInt64.size ∧ (absOfConc cur.raw).userPending = 0 then
      ⟨advRaw cur.raw, adv_preserves_inv cur.inv h.1 (Or.inl h.2)⟩
    else cur

private theorem advOrIdle_userPending {K : Nat} (n : Nat) (c : VaultConcState K) :
    (absOfConc (advOrIdle n c).raw).userPending = (absOfConc c.raw).userPending := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [advOrIdle]
    split
    · exact ih
    · exact ih

/-- From a ready state, the compiled Op 3 withdrawal at `t = 0` followed by slot advances (and `idle`
    once the slot saturates) is an infinite `1`-just execution, so the bounded-exit theorem is not vacuous. -/
theorem vault_concrete_just_trace_of_ready {K : Nat} (u : Nat) (c : VaultConcState K)
    (hPos : 0 < (absOfConc c.raw).userPending) (hGe : (absOfConc c.raw).unlockSlot ≤ (absOfConc c.raw).slot)
    (hReady : (absOfConc c.raw).totalIm = 0 ∨ ConcOp3Open c.raw)
    (hRoom : (absOfConc c.raw).slot + 1 < UInt64.size) :
    ∃ tr act, VanGlabbeekJust (VaultConcLts K u) (fun a => a.actor = u) 1 tr act ∧
      tr 0 = c ∧ act 0 = mkVaultAct u .withdrawPending ∧ (absOfConc (tr 1).raw).userPending = 0 := by
  obtain ⟨c', hc', hZero, hSlotEq, _⟩ := vault_concrete_wd_step u c hPos hGe hReady
  have hSlotC' : c'.raw.svm.slot.toNat + 1 < UInt64.size := by
    change (absOfConc c'.raw).slot + 1 < UInt64.size
    rw [hSlotEq]
    exact hRoom
  have hNoNeed : ¬ NeedsUnwind (absOfConc c.raw) := fun hN =>
    hReady.elim (fun h0 => absurd hN.2.1 (by omega)) (fun hG => hN.2.2 hG)
  let tr : Nat → VaultConcState K := fun t => match t with | 0 => c | k + 1 => advOrIdle k c'
  let act : Nat → SealevelAction Nat Nat VaultIx := fun t =>
    match t with
    | 0 => mkVaultAct u .withdrawPending
    | k + 1 => if (advOrIdle k c').raw.svm.slot.toNat + 1 < UInt64.size ∧
        (absOfConc (advOrIdle k c').raw).userPending = 0 then mkVaultAct u .advanceSlot
      else mkVaultAct (u + 1) .idle
  have hPend0 : ∀ k, (absOfConc (advOrIdle k c').raw).userPending = 0 := fun k => by
    rw [advOrIdle_userPending, hZero]
  have hValid : ValidTrace (VaultConcLts K u) tr act := fun t => by
    cases t with
    | zero => exact hc'
    | succ k =>
      dsimp only [tr, act, advOrIdle]
      by_cases hC : (advOrIdle k c').raw.svm.slot.toNat + 1 < UInt64.size ∧
          (absOfConc (advOrIdle k c').raw).userPending = 0
      · simp only [hC, and_self, ↓reduceIte, ↓reduceDIte]
        exact VaultConcStep.adv hC.1 (Or.inl hC.2)
      · simp only [hC, ↓reduceIte, ↓reduceDIte]
        exact VaultConcStep.idle (Nat.succ_ne_self u)
  refine ⟨tr, act, ⟨hValid, fun t a_u hActU ⟨st', hEn⟩ => ?_⟩, rfl, rfl, hZero⟩
  cases t with
  | zero =>
    cases hEn with
    | adv =>
      dsimp only [mkVaultAct] at hActU
      subst hActU
      exact ⟨1, Nat.le_refl 1, .fired (by simp [act, advOrIdle, hSlotC', hZero])⟩
    | wd => exact ⟨0, Nat.zero_le 1, .fired rfl⟩
    | dep _ hNe | cancel _ hNe | idle hNe => exact absurd hActU hNe
    | arm _ hN | unwind _ hN => exact absurd (hN hActU) hNoNeed
  | succ k =>
    cases hEn with
    | adv hCap =>
      dsimp only [mkVaultAct] at hActU
      subst hActU
      dsimp only [tr] at hCap
      exact ⟨0, Nat.zero_le 1, .fired (by
        dsimp only [act]
        simp only [hCap, hPend0 k, and_self, ↓reduceIte])⟩
    | wd hPos' => exact absurd hPos' (by
        dsimp only [tr]
        rw [hPend0 k]
        exact Nat.lt_irrefl 0)
    | dep _ hNe | cancel _ hNe | idle hNe => exact absurd hActU hNe
    | arm _ hN | unwind _ hN => exact absurd (hN hActU).1 (by
        dsimp only [tr]
        rw [hPend0 k]
        exact Nat.lt_irrefl 0)

end Percolator.Verify.AbstractVaultSovereignTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignTrace."
