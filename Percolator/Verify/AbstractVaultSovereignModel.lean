import Percolator.Verify.AbstractReadySim
import Percolator.Verify.AbstractEconPotential
import Percolator.PercolatorVault

/-!
Abstract PercolatorVault Sovereign-Exit Model (Issue #191):
1. True Sealevel account-lock footprints (`0 = ammCtx`, `1 = vault`, `2 = receipt`, `3 = clock`):
   `deposit` and `withdrawPending` BOTH declare write lock `1 = vault` (`Interferes` is `True`),
   `cancelAmmExit` writes `0 = ammCtx` while `withdrawPending` reads `0` (`Interferes` is `True`),
   and `advanceSlot` touches only `3 = clock` (`¬ Interferes`, genuine Sealevel commutation).
2. `VaultAbsState` derives `exited := (userPending == 0)` with zero ghost boolean, and proves
   `MustExit` + `mustExit_implies_just_liveness` using `κ := depositCap - vaultNav` over real
   portfolio NAV (`PflOff.capital + PflOff.totalLockedMm`) with `0 < depositCap` (per
   `PercolatorVault.lean:1307-1309`, where `depositCap = 0` disables the cap).
3. `EconPotential` (`NoArbitrageStep` + `econ_no_arbitrage_trace`) on deposit/withdraw conservation.
-/

namespace Percolator.Verify.AbstractVaultSovereignModel

open Percolator.PercolatorVault Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractJustMustExit
open Percolator.Verify.AbstractReadySim Percolator.Verify.AbstractEconPotential

-- Account lock indices: 0 = ammCtx, 1 = vault, 2 = receipt, 3 = clock
inductive VaultIx where
  | advanceSlot
  | withdrawPending
  | deposit (amount : Nat)
  | cancelAmmExit
  | idle
  deriving DecidableEq

def vaultReads : VaultIx → List Nat
  | .advanceSlot => [3]
  | .withdrawPending => [0, 1, 2]
  | .deposit _ => [1]
  | .cancelAmmExit => [1]
  | .idle => []

def vaultWrites : VaultIx → List Nat
  | .advanceSlot => [3]
  | .withdrawPending => [1, 2]
  | .deposit _ => [1]
  | .cancelAmmExit => [0]
  | .idle => []

structure VaultAbsState where
  slot : Nat
  totalShares : Nat
  pendingShares : Nat
  userShares : Nat
  userPending : Nat
  unlockSlot : Nat
  depositCap : Nat
  vaultNav : Nat
  coalitionWealth : Int

def VaultAbsState.exited (s : VaultAbsState) : Bool := s.userPending == 0

theorem vaultAbs_exited_iff (s : VaultAbsState) : s.exited = true ↔ s.userPending = 0 := by
  simp [VaultAbsState.exited]

def mkVaultAct (actor : Nat) (ix : VaultIx) : SealevelAction Nat Nat VaultIx :=
  { actor := actor, reads := vaultReads ix, writes := vaultWrites ix,
    cost := 0, deltaVal := fun _ => 0, payload := ix }

def wdNext (payout postUserShares : Nat) (s : VaultAbsState) : VaultAbsState :=
  { s with
    totalShares := s.totalShares - s.userPending,
    pendingShares := s.pendingShares - s.userPending,
    userShares := postUserShares,
    userPending := 0,
    unlockSlot := 0,
    vaultNav := s.vaultNav - payout }

def depNext (amt : Nat) (s : VaultAbsState) : VaultAbsState :=
  { s with
    totalShares := (pvMintSharesNat amt s.totalShares s.vaultNav).2,
    vaultNav := s.vaultNav + amt,
    coalitionWealth := s.coalitionWealth - (amt : Int) }

inductive VaultAbsStep (u : Nat) :
    VaultAbsState → SealevelAction Nat Nat VaultIx → VaultAbsState → Prop where
  | adv {s : VaultAbsState} {actor : Nat} :
      s.slot + 1 < UInt64.size →
      VaultAbsStep u s (mkVaultAct actor .advanceSlot) { s with slot := s.slot + 1 }
  | wd {s : VaultAbsState} (payout postUserShares : Nat) :
      0 < s.userPending → s.unlockSlot ≤ s.slot →
      s.userPending ≤ s.pendingShares → s.userPending ≤ s.userShares → s.userShares ≤ s.totalShares →
      payout ≤ s.vaultNav →
      (s.userShares - s.userPending ≠ 0 → postUserShares = s.userShares - s.userPending) →
      VaultAbsStep u s (mkVaultAct u .withdrawPending) (wdNext payout postUserShares s)
  | dep {s : VaultAbsState} (actor amt : Nat) :
      actor ≠ u → 0 < amt → s.vaultNav + amt ≤ s.depositCap →
      VaultAbsStep u s (mkVaultAct actor (.deposit amt)) (depNext amt s)
  | cancel {s : VaultAbsState} {actor : Nat} :
      actor ≠ u → s.pendingShares = 0 → s.slot + 1 < UInt64.size →
      VaultAbsStep u s (mkVaultAct actor .cancelAmmExit) { s with unlockSlot := s.slot + 1 }
  | idle {s : VaultAbsState} {actor : Nat} :
      actor ≠ u → VaultAbsStep u s (mkVaultAct actor .idle) s

def VaultAbsLts (u : Nat) : SealevelLts VaultAbsState Nat Nat VaultIx := ⟨VaultAbsStep u⟩

/-- Deposit-cap invariant (`0 < depositCap` since `depositCap = 0` means unlimited in `PercolatorVault.lean:1309`). -/
def VaultAbsInv (K : Nat) (s : VaultAbsState) : Prop :=
  0 < s.depositCap ∧ s.depositCap = K ∧ s.vaultNav ≤ s.depositCap ∧ s.unlockSlot < UInt64.size ∧
  (0 < s.userPending →
    s.userPending ≤ s.pendingShares ∧ s.userPending ≤ s.userShares ∧ s.userShares ≤ s.totalShares)

private theorem depNext_shares_ge {amt : Nat} {s : VaultAbsState}
    (h : s.userShares ≤ s.totalShares) : s.userShares ≤ (depNext amt s).totalShares := by
  dsimp only [depNext, pvMintSharesNat]
  split
  · omega
  · split
    · exact h
    · exact Nat.le_trans h (Nat.le_add_right _ _)

theorem vaultAbsInv_pres {u K : Nat} (s : VaultAbsState) (a : SealevelAction Nat Nat VaultIx)
    (s' : VaultAbsState) (hInv : VaultAbsInv K s) (hStep : (VaultAbsLts u).step s a s') :
    VaultAbsInv K s' := by
  obtain ⟨hPosCap, hK, hEqCap, hUnl, hPend⟩ := hInv
  cases hStep with
  | adv => exact ⟨hPosCap, hK, hEqCap, hUnl, hPend⟩
  | wd _ _ _ _ _ _ _ _ _ =>
    exact ⟨hPosCap, hK, Nat.le_trans (Nat.sub_le _ _) hEqCap, by simp [wdNext], fun h => absurd h (by simp [wdNext])⟩
  | dep _ _ _ _ hLe =>
    exact ⟨hPosCap, hK, hLe, hUnl, fun hPos =>
      let ⟨h1, h2, h3⟩ := hPend hPos
      ⟨h1, h2, depNext_shares_ge h3⟩⟩
  | cancel _ hZ hC =>
    refine ⟨hPosCap, hK, hEqCap, hC, fun hPos => ?_⟩
    dsimp only at hPos
    have h1 := (hPend hPos).1
    omega
  | idle _ => exact ⟨hPosCap, hK, hEqCap, hUnl, hPend⟩

def vaultMu (s : VaultAbsState) : Nat := if s.userPending = 0 then 0 else (s.unlockSlot - s.slot) + 1
def vaultKappa (s : VaultAbsState) : Nat := s.depositCap - s.vaultNav

def vaultHonestAct (u : Nat) (s : VaultAbsState) : SealevelAction Nat Nat VaultIx :=
  if s.slot < s.unlockSlot then mkVaultAct u .advanceSlot else mkVaultAct u .withdrawPending

theorem vault_lock_footprint_facts (u actor amt : Nat) :
    Interferes (mkVaultAct actor (.deposit amt)) (mkVaultAct u .withdrawPending) ∧
    Interferes (mkVaultAct actor .cancelAmmExit) (mkVaultAct u .withdrawPending) ∧
    ¬ Interferes (mkVaultAct actor .advanceSlot) (mkVaultAct u .withdrawPending) ∧
    ¬ Interferes (mkVaultAct actor (.deposit amt)) (mkVaultAct u .advanceSlot) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp [Interferes, mkVaultAct, vaultReads, vaultWrites, DisjointLocks]

theorem vault_advance_withdraw_diamond {u actor : Nat} {s s₁ s₂ : VaultAbsState}
    (hAdv : (VaultAbsLts u).step s (mkVaultAct actor .advanceSlot) s₁)
    (hWd : (VaultAbsLts u).step s (mkVaultAct u .withdrawPending) s₂) :
    ∃ t, LtsStep (VaultAbsLts u).step s₁ (mkVaultAct u .withdrawPending) t ∧
      LtsStep (VaultAbsLts u).step s₂ (mkVaultAct actor .advanceSlot) t := by
  cases hAdv with
  | adv hCap =>
    cases hWd with
    | wd payout postSh hPos hGe hP hUs hTot hLe hRem =>
      refine ⟨wdNext payout postSh { s with slot := s.slot + 1 }, ?_, ?_⟩
      · exact .mk (VaultAbsStep.wd payout postSh hPos (show s.unlockSlot ≤ s.slot + 1 by omega) hP hUs hTot hLe hRem)
      · exact .mk (VaultAbsStep.adv hCap)

theorem deposit_preserves_withdraw_enabled {u actor amt : Nat} {s s' : VaultAbsState}
    (hEn : Enabled (VaultAbsLts u) s (mkVaultAct u .withdrawPending))
    (hDep : (VaultAbsLts u).step s (mkVaultAct actor (.deposit amt)) s') :
    Enabled (VaultAbsLts u) s' (mkVaultAct u .withdrawPending) ∧
    vaultMu s' = vaultMu s ∧
    vaultKappa s' < vaultKappa s := by
  obtain ⟨_, hWd⟩ := hEn
  cases hWd with
  | wd payout postSh hPos hGe hP hUs hTot hLe hRem =>
    cases hDep with
    | dep _ _ _ hAmtPos hCapLe =>
      refine ⟨⟨wdNext payout postSh (depNext amt s),
        VaultAbsStep.wd payout postSh hPos hGe hP hUs (depNext_shares_ge hTot)
          (by dsimp only [depNext]
              omega) hRem⟩,
        rfl, ?_⟩
      dsimp only [vaultKappa, depNext]
      omega

private theorem noInt_idle {a u : Nat} {ix : VaultIx} : ¬ Interferes (mkVaultAct a .idle) (mkVaultAct u ix) := by
  simp [Interferes, mkVaultAct, vaultReads, vaultWrites, DisjointLocks]

theorem vault_pending_mustExit (u K : Nat) (s : VaultAbsState) (hInv : VaultAbsInv K s) :
    MustExit (VaultAbsLts u) u vaultMu vaultKappa (vaultHonestAct u) (fun st => st.userPending = 0) s := by
  by_cases hEx : s.userPending = 0
  · exact .reached hEx
  · obtain ⟨_, _, hEqCap, hUnl, hPend⟩ := hInv
    have hPos : 0 < s.userPending := Nat.pos_of_ne_zero hEx
    obtain ⟨hP, hUs, hTot⟩ := hPend hPos
    by_cases hLt : s.slot < s.unlockSlot
    · have hAct : vaultHonestAct u s = mkVaultAct u .advanceSlot := by simp [vaultHonestAct, hLt]
      have hNxt : s.slot + 1 < UInt64.size := by omega
      refine .step hEx (by simp [hAct, mkVaultAct])
        ⟨{ s with slot := s.slot + 1 }, hAct ▸ VaultAbsStep.adv hNxt⟩
        (fun s_u hSu => by
          rw [hAct] at hSu
          cases hSu
          simp [vaultMu, hEx, show s.unlockSlot - (s.slot + 1) < s.unlockSlot - s.slot by omega]) ?_
      intro a_E s_E hStepE
      rw [hAct]
      cases hStepE with
      | adv =>
        exact ⟨fun hN => absurd (by simp [Interferes, mkVaultAct, vaultReads, vaultWrites, DisjointLocks]) hN,
          fun _ => Or.inl (by simp [vaultMu, hEx, show s.unlockSlot - (s.slot + 1) < s.unlockSlot - s.slot by omega])⟩
      | wd _ _ _ hGe => exact absurd hGe (by omega)
      | dep _ amt _ hAmt hCapLe =>
        have hk : vaultKappa (depNext amt s) ≤ vaultKappa s := by
          dsimp only [vaultKappa, depNext]
          omega
        exact ⟨fun _ => ⟨⟨{ depNext amt s with slot := s.slot + 1 }, VaultAbsStep.adv hNxt⟩,
          by simp [vaultMu, depNext, hEx], hk, by simp [vaultHonestAct, depNext, hLt]⟩,
          fun hI => absurd hI (by simp [Interferes, mkVaultAct, vaultReads, vaultWrites, DisjointLocks])⟩
      | cancel _ hZ => exact absurd hZ (by omega)
      | idle _ =>
        exact ⟨fun _ => ⟨⟨_, VaultAbsStep.adv hNxt⟩, Nat.le_refl _, Nat.le_refl _, hAct⟩,
          fun hI => absurd hI noInt_idle⟩
    · have hAct : vaultHonestAct u s = mkVaultAct u .withdrawPending := by simp [vaultHonestAct, hLt]
      have hGe : s.unlockSlot ≤ s.slot := by omega
      have hWdS : VaultAbsStep u s (mkVaultAct u .withdrawPending) (wdNext 0 (s.userShares - s.userPending) s) :=
        VaultAbsStep.wd 0 (s.userShares - s.userPending) hPos hGe hP hUs hTot (Nat.zero_le _) (fun _ => rfl)
      refine .step hEx (by simp [hAct, mkVaultAct])
        ⟨_, hAct ▸ hWdS⟩
        (fun s_u hSu => by
          rw [hAct] at hSu
          cases hSu
          simp [vaultMu, wdNext, hEx]) ?_
      intro a_E s_E hStepE
      rw [hAct]
      cases hStepE with
      | adv =>
        have hLt' : ¬ (s.slot + 1 < s.unlockSlot) := by omega
        exact ⟨fun _ => ⟨⟨wdNext 0 (s.userShares - s.userPending) { s with slot := s.slot + 1 },
            VaultAbsStep.wd 0 (s.userShares - s.userPending) hPos (show s.unlockSlot ≤ s.slot + 1 by omega)
              hP hUs hTot (Nat.zero_le _) (fun _ => rfl)⟩,
          by simp only [vaultMu, hEx, ↓reduceIte]
             change s.unlockSlot - (s.slot + 1) + 1 ≤ s.unlockSlot - s.slot + 1
             omega,
          Nat.le_refl _, by rw [vaultHonestAct, ite_eq_right hLt']⟩,
          fun hI => absurd hI (by simp [Interferes, mkVaultAct, vaultReads, vaultWrites, DisjointLocks])⟩
      | wd =>
        exact ⟨fun hN => absurd (by simp [Interferes, mkVaultAct, vaultReads, vaultWrites, DisjointLocks]) hN,
          fun _ => Or.inl (by simp [vaultMu, wdNext, hEx])⟩
      | dep _ amt _ hAmt hCapLe =>
        have hk : vaultKappa (depNext amt s) < vaultKappa s := by
          dsimp only [vaultKappa, depNext]
          omega
        exact ⟨fun hN => absurd (by simp [Interferes, mkVaultAct, vaultReads, vaultWrites, DisjointLocks]) hN,
          fun _ => Or.inr ⟨by simp [vaultMu, depNext, hEx], hk⟩⟩
      | cancel _ hZ => exact absurd hZ (by omega)
      | idle _ => exact ⟨fun _ => ⟨⟨_, hWdS⟩, Nat.le_refl _, Nat.le_refl _, hAct⟩, fun hI => absurd hI noInt_idle⟩

theorem vault_bounded_sovereign_exit {u K J : Nat}
    (tr : Nat → VaultAbsState) (act : Nat → SealevelAction Nat Nat VaultIx)
    (hJust : VanGlabbeekJust (VaultAbsLts u) u vaultMu (fun st => st.userPending = 0) J tr act)
    (hInv0 : VaultAbsInv K (tr 0)) :
    ∃ k, k ≤ exitBound J K (vaultMu (tr 0)) (vaultKappa (tr 0)) ∧ (tr k).userPending = 0 :=
  mustExit_implies_just_liveness vaultAbsInv_pres
    (fun s hInv => hInv.2.1 ▸ Nat.sub_le s.depositCap s.vaultNav) (vault_pending_mustExit u K) tr act hJust hInv0

theorem vault_econ_no_arbitrage {u : Nat} (s : VaultAbsState)
    (a : SealevelAction Nat Nat VaultIx) (s' : VaultAbsState)
    (hStep : (VaultAbsLts u).step s a s') :
    NoArbitrageStep (fun st => st.coalitionWealth) (fun st => (st.vaultNav : Int)) s s' := by
  cases hStep with
  | adv | cancel | idle => simp [NoArbitrageStep]
  | wd payout _ _ _ _ _ _ hLe _ =>
    dsimp only [NoArbitrageStep, wdNext]
    omega
  | dep =>
    dsimp only [NoArbitrageStep, depNext]
    omega

theorem vault_n_step_no_arbitrage {u n : Nat}
    (tr : Nat → VaultAbsState) (act : Nat → SealevelAction Nat Nat VaultIx)
    (hTr : ValidTracePrefix (VaultAbsLts u) tr act n) :
    ((tr n).coalitionWealth - (tr 0).coalitionWealth) +
      (((tr n).vaultNav : Int) - ((tr 0).vaultNav : Int)) ≤ 0 :=
  econ_no_arbitrage_trace (Inv := fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun s a s' _ h => vault_econ_no_arbitrage s a s' h) hTr trivial

end Percolator.Verify.AbstractVaultSovereignModel

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignModel."
