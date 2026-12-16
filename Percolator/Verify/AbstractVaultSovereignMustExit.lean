import Percolator.Verify.AbstractVaultSovereignModel

/-!
`MustExit`, bounded sovereign exit and custody no-arbitrage for the abstract PercolatorVault model
(Issues #191, #195). The honest strategy waits for maturity (ticking through the cooldown window
even while queued against open inventory, `mustExit_adv`), withdraws when flat or when the
open-leg gate is open, and otherwise arms the AMM exit (Op 7) and unwinds with reducing fills.
`vaultMu` counts slots to maturity, active inventory (`totalIm`) and the un-armed bit, so every
interfering Op 7 or reducing fill strictly shortens the exit.
-/

namespace Percolator.Verify.AbstractVaultSovereignMustExit

open Percolator.PercolatorVault Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractJustMustExit
open Percolator.Verify.AbstractReadySim Percolator.Verify.AbstractEconPotential
open Percolator.Verify.AbstractVaultSovereignModel

local macro "vault_locks" : tactic =>
  `(tactic| simp [Interferes, mkVaultAct, vaultReads, vaultWrites, DisjointLocks])

private theorem int_of {a b : SealevelAction Nat Nat VaultIx} {P Q : Prop} (h : Interferes a b) (hQ : Q) :
    (¬ Interferes a b → P) ∧ (Interferes a b → Q) := ⟨fun hN => absurd h hN, fun _ => hQ⟩

private theorem nonint_of {a b : SealevelAction Nat Nat VaultIx} {P Q : Prop} (h : ¬ Interferes a b) (hP : P) :
    (¬ Interferes a b → P) ∧ (Interferes a b → Q) := ⟨fun _ => hP, fun hI => absurd hI h⟩

private abbrev Goal : VaultAbsState → Prop := fun st => st.userPending = 0

private theorem mustExit_adv {u : Nat} {s : VaultAbsState} (hEx : s.userPending ≠ 0)
    (hUnl : s.unlockSlot < UInt64.size) (hP : s.userPending ≤ s.pendingShares)
    (hLt : s.slot < s.unlockSlot) :
    MustExit (VaultAbsLts u) u vaultMu vaultKappa (vaultHonestAct u) Goal s := by
  have hAct : vaultHonestAct u s = mkVaultAct u .advanceSlot := by simp [vaultHonestAct, hLt]
  have hNxt : s.slot + 1 < UInt64.size := by omega
  refine .step hEx (by simp [hAct, mkVaultAct])
    ⟨{ s with slot := s.slot + 1, openGate := s.openGate },
      hAct ▸ VaultAbsStep.adv s.openGate hNxt (Or.inr (Or.inr hLt))⟩
    (fun s_u hSu => by
      rw [hAct] at hSu
      cases hSu
      simp only [vaultMu, armBit, hEx, ↓reduceIte]
      omega) ?_
  intro a_E s_E hStepE
  rw [hAct]
  cases hStepE with
  | adv g _ _ =>
    refine int_of (by vault_locks) (Or.inl ?_)
    simp only [vaultMu, armBit, hEx, ↓reduceIte]
    omega
  | wd _ _ _ _ _ _ _ hGe => exact absurd hGe (by omega)
  | dep _ amt g _ hAmt hCapLe =>
    refine int_of (by vault_locks) (Or.inr ⟨rfl, ?_⟩)
    dsimp only [vaultKappa, depNext]
    omega
  | cancel _ _ _ hZ => exact absurd hZ (by omega)
  | idle _ =>
    exact nonint_of (by vault_locks)
      ⟨⟨_, VaultAbsStep.adv s.openGate hNxt (Or.inr (Or.inr hLt))⟩, Nat.le_refl _, Nat.le_refl _, hAct⟩
  | arm g hA0 _ _ =>
    refine nonint_of (by vault_locks)
      ⟨⟨_, VaultAbsStep.adv g hNxt (Or.inr (Or.inr hLt))⟩, ?_, Nat.le_refl _, ?_⟩
    · simp [vaultMu, armBit, hEx, hA0]
    · simp [vaultHonestAct, hLt]
  | unwind im' nav' g _ hLt' _ =>
    refine int_of (by vault_locks) (Or.inl ?_)
    simp only [vaultMu, armBit, hEx, ↓reduceIte]
    omega

private theorem mustExit_wd {u : Nat} {s : VaultAbsState} (hEx : s.userPending ≠ 0)
    (hP : s.userPending ≤ s.pendingShares) (hUs : s.userPending ≤ s.userShares)
    (hTot : s.userShares ≤ s.totalShares) (hLt : ¬ s.slot < s.unlockSlot) (hG : s.totalIm = 0 ∨ s.openGate) :
    MustExit (VaultAbsLts u) u vaultMu vaultKappa (vaultHonestAct u) Goal s := by
  have hAct : vaultHonestAct u s = mkVaultAct u .withdrawPending := by simp [vaultHonestAct, hLt, hG]
  have hPos : 0 < s.userPending := Nat.pos_of_ne_zero hEx
  have hGe : s.unlockSlot ≤ s.slot := by omega
  have hWdS : VaultAbsStep u s (mkVaultAct u .withdrawPending)
      (wdNext 0 (s.userShares - s.userPending) s.vaultNav s.totalIm s.armed s.openGate s) :=
    VaultAbsStep.wd 0 (s.userShares - s.userPending) s.vaultNav s.totalIm s.armed s.openGate hPos hGe hP hUs hTot
      (Nat.zero_le _) hG (fun _ => ⟨Nat.zero_le _, rfl⟩) (fun _ => rfl)
  refine .step hEx (by simp [hAct, mkVaultAct]) ⟨_, hAct ▸ hWdS⟩
    (fun s_u hSu => by
      rw [hAct] at hSu
      cases hSu
      simp [vaultMu, wdNext, hEx]) ?_
  intro a_E s_E hStepE
  rw [hAct]
  cases hStepE with
  | adv g hCap hFlat =>
    have hIm : s.totalIm = 0 := by omega
    refine nonint_of (by vault_locks) ⟨⟨_, VaultAbsStep.wd 0 (s.userShares - s.userPending) s.vaultNav s.totalIm
      s.armed g hPos (show s.unlockSlot ≤ s.slot + 1 by omega) hP hUs hTot (Nat.zero_le _) (Or.inl hIm)
      (fun _ => ⟨Nat.zero_le _, rfl⟩) (fun _ => rfl)⟩, ?_, Nat.le_refl _, ?_⟩
    · simp only [vaultMu, armBit, hEx, ↓reduceIte]
      omega
    · simp [vaultHonestAct, hIm, show ¬ (s.slot + 1 < s.unlockSlot) by omega]
  | wd => exact int_of (by vault_locks) (Or.inl (by simp [vaultMu, wdNext, hEx]))
  | dep _ amt g _ hAmt hCapLe =>
    refine int_of (by vault_locks) (Or.inr ⟨rfl, ?_⟩)
    dsimp only [vaultKappa, depNext]
    omega
  | cancel _ _ _ hZ => exact absurd hZ (by omega)
  | idle _ => exact nonint_of (by vault_locks) ⟨⟨_, hWdS⟩, Nat.le_refl _, Nat.le_refl _, hAct⟩
  | arm g hA0 _ _ => exact int_of (by vault_locks) (Or.inl (by simp [vaultMu, armBit, hEx, hA0]))
  | unwind im' nav' g _ hLt' _ =>
    refine int_of (by vault_locks) (Or.inl ?_)
    simp only [vaultMu, armBit, hEx, ↓reduceIte]
    omega

private theorem mustExit_unwind {u : Nat} {s : VaultAbsState} (hEx : s.userPending ≠ 0)
    (hP : s.userPending ≤ s.pendingShares) (hLt : ¬ s.slot < s.unlockSlot)
    (hG : ¬ (s.totalIm = 0 ∨ s.openGate)) (hA : s.armed = true) :
    MustExit (VaultAbsLts u) u vaultMu vaultKappa (vaultHonestAct u) Goal s := by
  have hAct : vaultHonestAct u s = mkVaultAct u .tradeWithMatcher := by simp [vaultHonestAct, hLt, hG, hA]
  have hPos : 0 < s.userPending := Nat.pos_of_ne_zero hEx
  have hImPos : 0 < s.totalIm := Nat.pos_of_ne_zero fun h => hG (Or.inl h)
  have hNeeds : NeedsUnwind s := ⟨hPos, hImPos, fun h => hG (Or.inr h)⟩
  have hUnw : VaultAbsStep u s (mkVaultAct u .tradeWithMatcher)
      { s with totalIm := 0, vaultNav := s.vaultNav, openGate := s.openGate } :=
    VaultAbsStep.unwind 0 s.vaultNav s.openGate hA hImPos (fun _ => hNeeds)
  refine .step hEx (by simp [hAct, mkVaultAct]) ⟨_, hAct ▸ hUnw⟩
    (fun s_u hSu => by
      rw [hAct] at hSu
      cases hSu
      simp only [vaultMu, armBit, hEx, ↓reduceIte]
      omega) ?_
  intro a_E s_E hStepE
  rw [hAct]
  cases hStepE with
  | adv g _ hFlat => exact absurd hFlat (by omega)
  | wd _ _ _ _ _ _ _ _ _ _ _ _ hGate => exact absurd hGate hG
  | dep _ amt g _ hAmt hCapLe =>
    refine int_of (by vault_locks) (Or.inr ⟨rfl, ?_⟩)
    dsimp only [vaultKappa, depNext]
    omega
  | cancel _ _ _ hZ => exact absurd hZ (by omega)
  | idle _ => exact nonint_of (by vault_locks) ⟨⟨_, hUnw⟩, Nat.le_refl _, Nat.le_refl _, hAct⟩
  | arm g hA0 _ _ => exact absurd (hA0.symm.trans hA) (by decide)
  | unwind im' nav' g _ hLt' _ =>
    refine int_of (by vault_locks) (Or.inl ?_)
    simp only [vaultMu, armBit, hEx, ↓reduceIte]
    omega

private theorem mustExit_arm {u : Nat} {s : VaultAbsState} (hEx : s.userPending ≠ 0)
    (hP : s.userPending ≤ s.pendingShares) (hLt : ¬ s.slot < s.unlockSlot)
    (hG : ¬ (s.totalIm = 0 ∨ s.openGate)) (hA : s.armed = false) :
    MustExit (VaultAbsLts u) u vaultMu vaultKappa (vaultHonestAct u) Goal s := by
  have hAct : vaultHonestAct u s = mkVaultAct u .requestAmmExit := by simp [vaultHonestAct, hLt, hG, hA]
  have hPos : 0 < s.userPending := Nat.pos_of_ne_zero hEx
  have hImPos : 0 < s.totalIm := Nat.pos_of_ne_zero fun h => hG (Or.inl h)
  have hNeeds : NeedsUnwind s := ⟨hPos, hImPos, fun h => hG (Or.inr h)⟩
  have hArm : VaultAbsStep u s (mkVaultAct u .requestAmmExit) { s with armed := true, openGate := s.openGate } :=
    VaultAbsStep.arm s.openGate hA (Nat.lt_of_lt_of_le hPos hP) (fun _ => hNeeds)
  refine .step hEx (by simp [hAct, mkVaultAct]) ⟨_, hAct ▸ hArm⟩
    (fun s_u hSu => by
      rw [hAct] at hSu
      cases hSu
      simp [vaultMu, armBit, hEx, hA]) ?_
  intro a_E s_E hStepE
  rw [hAct]
  cases hStepE with
  | adv g _ hFlat => exact absurd hFlat (by omega)
  | wd _ _ _ _ _ _ _ _ _ _ _ _ hGate => exact absurd hGate hG
  | dep _ amt g _ hAmt hCapLe =>
    refine int_of (by vault_locks) (Or.inr ⟨rfl, ?_⟩)
    dsimp only [vaultKappa, depNext]
    omega
  | cancel _ _ _ hZ => exact absurd hZ (by omega)
  | idle _ => exact nonint_of (by vault_locks) ⟨⟨_, hArm⟩, Nat.le_refl _, Nat.le_refl _, hAct⟩
  | arm g hA0 _ _ => exact int_of (by vault_locks) (Or.inl (by simp [vaultMu, armBit, hEx, hA]))
  | unwind im' nav' g hA1 _ _ => exact absurd (hA.symm.trans hA1) (by decide)

theorem vault_pending_mustExit (u K : Nat) (s : VaultAbsState) (hInv : VaultAbsInv K s) :
    MustExit (VaultAbsLts u) u vaultMu vaultKappa (vaultHonestAct u) (fun st => st.userPending = 0) s := by
  by_cases hEx : s.userPending = 0
  · exact .reached hEx
  · obtain ⟨_, _, hUnl, hPend⟩ := hInv
    obtain ⟨hP, hUs, hTot⟩ := hPend (Nat.pos_of_ne_zero hEx)
    by_cases hLt : s.slot < s.unlockSlot
    · exact mustExit_adv hEx hUnl hP hLt
    · by_cases hG : s.totalIm = 0 ∨ s.openGate
      · exact mustExit_wd hEx hP hUs hTot hLt hG
      · cases hA : s.armed with
        | true => exact mustExit_unwind hEx hP hLt hG hA
        | false => exact mustExit_arm hEx hP hLt hG hA

/-- Bounded sovereign exit from any invariant state, including states with `totalIm > 0`. -/
theorem vault_bounded_sovereign_exit {u K J : Nat}
    (tr : Nat → VaultAbsState) (act : Nat → SealevelAction Nat Nat VaultIx)
    (hJust : VanGlabbeekJust (VaultAbsLts u) (fun a => a.actor = u) J tr act)
    (hInv0 : VaultAbsInv K (tr 0)) :
    ∃ k, k ≤ exitBound J K (vaultMu (tr 0)) (vaultKappa (tr 0)) ∧ (tr k).userPending = 0 :=
  mustExit_implies_just_liveness vaultAbsInv_pres
    (fun s hInv => hInv.2.1 ▸ Nat.sub_le s.depositCap s.vaultNav) (vault_pending_mustExit u K) tr act hJust hInv0

/-- Custody no-arbitrage: a withdrawal credits `coalitionWealth` with exactly the tokens that leave
    `custody`, a deposit does the reverse, and Op 7, Op 8 and fills move no custody at all. -/
theorem vault_econ_no_arbitrage {u : Nat} (s : VaultAbsState)
    (a : SealevelAction Nat Nat VaultIx) (s' : VaultAbsState)
    (hStep : (VaultAbsLts u).step s a s') :
    NoArbitrageStep (fun st => st.coalitionWealth) (fun st => (st.custody : Int)) s s' := by
  cases hStep with
  | adv | cancel | idle | arm | unwind => simp [NoArbitrageStep]
  | wd payout _ _ _ _ _ _ _ _ _ _ hLe _ _ _ =>
    dsimp only [NoArbitrageStep, wdNext]
    omega
  | dep =>
    dsimp only [NoArbitrageStep, depNext]
    omega

/-- A withdrawal is exactly wealth-conserving: the payout is credited, not dropped. -/
theorem vault_wd_credits_wealth {u : Nat} {s s' : VaultAbsState}
    (hStep : (VaultAbsLts u).step s (mkVaultAct u .withdrawPending) s') :
    (s'.coalitionWealth - s.coalitionWealth) + ((s'.custody : Int) - (s.custody : Int)) = 0 ∧
      s.coalitionWealth ≤ s'.coalitionWealth := by
  cases hStep with
  | wd payout _ _ _ _ _ _ _ _ _ _ hLe _ _ _ =>
    dsimp only [wdNext]
    omega

/-- Abstract non-vacuity of the gate-closed route, starting INSIDE the cooldown window: a queued user
    in a non-flat vault (`totalIm = 1`, gate closed) ticks to maturity, arms the AMM exit (Op 7),
    unwinds with a reducing fill and withdraws. Model-level only: no compiled transaction is run. -/
theorem vault_abs_gate_closed_route_exists (u : Nat) :
    ∃ s₀ s₁ s₂ s₃ s₄ : VaultAbsState, InCooldown s₀ ∧ ¬ s₀.openGate ∧ s₀.armed = false ∧
      VaultAbsInv 100 s₀ ∧ (VaultAbsLts u).step s₀ (mkVaultAct u .advanceSlot) s₁ ∧ NeedsUnwind s₁ ∧
      (VaultAbsLts u).step s₁ (mkVaultAct u .requestAmmExit) s₂ ∧ s₂.armed = true ∧
      (VaultAbsLts u).step s₂ (mkVaultAct u .tradeWithMatcher) s₃ ∧ s₃.totalIm = 0 ∧
      (VaultAbsLts u).step s₃ (mkVaultAct u .withdrawPending) s₄ ∧ s₄.userPending = 0 := by
  let s₀ : VaultAbsState := ⟨9, 10, 5, 5, 5, 10, 100, 10, 1, false, 10, False, 0⟩
  have hN : NeedsUnwind { s₀ with slot := 10, openGate := False } := ⟨by decide, by decide, id⟩
  exact ⟨s₀, _, _, _, _, ⟨by decide, by decide, by decide⟩, id, rfl,
    ⟨by decide, rfl, by decide, fun _ => ⟨by decide, by decide, by decide⟩⟩,
    VaultAbsStep.adv False (by decide) (Or.inr (Or.inr (by decide))), hN,
    VaultAbsStep.arm False rfl (by decide) (fun _ => hN), rfl,
    VaultAbsStep.unwind 0 10 False rfl (by decide) (fun _ => ⟨by decide, by decide, id⟩), rfl,
    VaultAbsStep.wd 0 0 10 0 true False (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inl rfl) (fun _ => ⟨by decide, rfl⟩) (fun h => absurd rfl h), rfl⟩

theorem vault_n_step_no_arbitrage {u n : Nat}
    (tr : Nat → VaultAbsState) (act : Nat → SealevelAction Nat Nat VaultIx)
    (hTr : ValidTracePrefix (VaultAbsLts u) tr act n) :
    ((tr n).coalitionWealth - (tr 0).coalitionWealth) +
      (((tr n).custody : Int) - ((tr 0).custody : Int)) ≤ 0 :=
  econ_no_arbitrage_trace (Inv := fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun s a s' _ h => vault_econ_no_arbitrage s a s' h) hTr trivial

end Percolator.Verify.AbstractVaultSovereignMustExit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignMustExit."
