import Percolator.Verify.AbstractReadySim
import Percolator.Verify.AbstractEconPotential
import Percolator.PercolatorVault

/-!
Abstract PercolatorVault Sovereign-Exit Model (Issues #191, #195), covering non-flat inventory:
1. Sealevel lock footprints (`0 = ammCtx`, `1 = vault`, `2 = receipt`, `3 = clock`, `4 = vaultPfl`).
   `requestAmmExit` (Op 7) writes `0`, `tradeWithMatcher` (reducing fill) writes `0` and `4`,
   `deposit` and `withdrawPending` write `1` and `4`, and `advanceSlot` writes `3` and reads `4`
   (a waiting user depends on the portfolio, so deposits and fills count as interference with it).
2. `VaultAbsState` tracks `totalIm` (active AMM inventory), `armed` (AMM exit mode), `custody`
   (SPL balance backing the vault portfolio) and `openGate` (the open-leg Op 3 premise bundle).
3. `withdrawPending` is enabled when flat (`totalIm = 0`) or when `openGate` holds. The payout is
   debited from `custody` and credited to `coalitionWealth`.
4. Modeling scope (restrictions, not theorems):
   - Fills are reduce-only unwinds gated on `armed`. Inventory-increasing fills are not modeled.
   - `advanceSlot` is enabled when the user has exited, when the vault is flat, and during the
     cooldown window (`slot < unlockSlot`) of a withdrawal queued against open inventory, so a queued
     LP in a non-flat vault ticks through to maturity. `VaultAbsInv` no longer requires maturity.
   - NOT modeled: clock ticks AFTER maturity while a withdrawal is still pending against open
     inventory (the open-leg gate depends on same-slot leg freshness, which a tick invalidates, and
     no fairness assumption re-opens it).
-/

namespace Percolator.Verify.AbstractVaultSovereignModel

open Percolator.PercolatorVault Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractJustMustExit
open Percolator.Verify.AbstractReadySim Percolator.Verify.AbstractEconPotential

-- Account lock indices: 0 = ammCtx, 1 = vault, 2 = receipt, 3 = clock, 4 = vaultPfl
inductive VaultIx where
  | advanceSlot
  | withdrawPending
  | deposit (amount : Nat)
  | cancelAmmExit
  | idle
  | requestAmmExit
  | tradeWithMatcher
  deriving DecidableEq

def vaultReads : VaultIx → List Nat
  | .advanceSlot => [3, 4]
  | .withdrawPending => [0, 1, 2, 4]
  | .deposit _ => [1, 4]
  | .cancelAmmExit => [1, 4]
  | .idle => []
  | .requestAmmExit => [1, 4]
  | .tradeWithMatcher => [0, 4]

def vaultWrites : VaultIx → List Nat
  | .advanceSlot => [3]
  | .withdrawPending => [1, 2, 4]
  | .deposit _ => [1, 4]
  | .cancelAmmExit => [0]
  | .idle => []
  | .requestAmmExit => [0]
  | .tradeWithMatcher => [0, 4]

structure VaultAbsState where
  slot : Nat
  totalShares : Nat
  pendingShares : Nat
  userShares : Nat
  userPending : Nat
  unlockSlot : Nat
  depositCap : Nat
  vaultNav : Nat
  totalIm : Nat
  armed : Bool
  custody : Nat
  openGate : Prop
  coalitionWealth : Int

def VaultAbsState.exited (s : VaultAbsState) : Bool := s.userPending == 0

theorem vaultAbs_exited_iff (s : VaultAbsState) : s.exited = true ↔ s.userPending = 0 := by
  simp [VaultAbsState.exited]

def mkVaultAct (actor : Nat) (ix : VaultIx) : SealevelAction Nat Nat VaultIx :=
  { actor := actor, reads := vaultReads ix, writes := vaultWrites ix,
    cost := 0, deltaVal := fun _ => 0, payload := ix }

/-- Post-state of a withdrawal. `nav'`, `im'`, `ar'` and `g` are read back from the compiled post-state. -/
def wdNext (payout postUserShares nav' im' : Nat) (ar' : Bool) (g : Prop) (s : VaultAbsState) : VaultAbsState :=
  { s with
    totalShares := s.totalShares - s.userPending,
    pendingShares := s.pendingShares - s.userPending,
    userShares := postUserShares,
    userPending := 0,
    unlockSlot := 0,
    vaultNav := nav',
    totalIm := im',
    armed := ar',
    custody := s.custody - payout,
    openGate := g,
    coalitionWealth := s.coalitionWealth + (payout : Int) }

def depNext (amt : Nat) (s : VaultAbsState) : VaultAbsState :=
  { s with
    totalShares := (pvMintSharesNat amt s.totalShares s.vaultNav).2,
    vaultNav := s.vaultNav + amt,
    custody := s.custody + amt,
    coalitionWealth := s.coalitionWealth - (amt : Int) }

/-- Cooldown window of a withdrawal queued against open inventory (`0 < totalIm`, not yet matured). -/
def InCooldown (s : VaultAbsState) : Prop := 0 < s.userPending ∧ 0 < s.totalIm ∧ s.slot < s.unlockSlot

/-- The user is queued against open inventory and the open-leg Op 3 gate is closed. -/
def NeedsUnwind (s : VaultAbsState) : Prop := 0 < s.userPending ∧ 0 < s.totalIm ∧ ¬ s.openGate

inductive VaultAbsStep (u : Nat) :
    VaultAbsState → SealevelAction Nat Nat VaultIx → VaultAbsState → Prop where
  | adv {s : VaultAbsState} {actor : Nat} (g : Prop) :
      s.slot + 1 < UInt64.size → (s.userPending = 0 ∨ s.totalIm = 0 ∨ s.slot < s.unlockSlot) →
      VaultAbsStep u s (mkVaultAct actor .advanceSlot) { s with slot := s.slot + 1, openGate := g }
  | wd {s : VaultAbsState} (payout postUserShares nav' im' : Nat) (ar' : Bool) (g : Prop) :
      0 < s.userPending → s.unlockSlot ≤ s.slot →
      s.userPending ≤ s.pendingShares → s.userPending ≤ s.userShares → s.userShares ≤ s.totalShares →
      payout ≤ s.custody → (s.totalIm = 0 ∨ s.openGate) →
      (s.totalIm = 0 → payout ≤ s.vaultNav ∧ nav' = s.vaultNav - payout) →
      (s.userShares - s.userPending ≠ 0 → postUserShares = s.userShares - s.userPending) →
      VaultAbsStep u s (mkVaultAct u .withdrawPending) (wdNext payout postUserShares nav' im' ar' g s)
  | dep {s : VaultAbsState} (actor amt : Nat) (g : Prop) :
      actor ≠ u → 0 < amt → s.vaultNav + amt ≤ s.depositCap →
      VaultAbsStep u s (mkVaultAct actor (.deposit amt)) { depNext amt s with openGate := g }
  | cancel {s : VaultAbsState} {actor : Nat} (ar' : Bool) (g : Prop) :
      actor ≠ u → s.pendingShares = 0 →
      VaultAbsStep u s (mkVaultAct actor .cancelAmmExit) { s with armed := ar', openGate := g }
  | idle {s : VaultAbsState} {actor : Nat} :
      actor ≠ u → VaultAbsStep u s (mkVaultAct actor .idle) s
  | arm {s : VaultAbsState} {actor : Nat} (g : Prop) :
      s.armed = false → 0 < s.pendingShares → (actor = u → NeedsUnwind s) →
      VaultAbsStep u s (mkVaultAct actor .requestAmmExit) { s with armed := true, openGate := g }
  | unwind {s : VaultAbsState} {actor : Nat} (im' nav' : Nat) (g : Prop) :
      s.armed = true → im' < s.totalIm → (actor = u → NeedsUnwind s) →
      VaultAbsStep u s (mkVaultAct actor .tradeWithMatcher)
        { s with totalIm := im', vaultNav := nav', openGate := g }

def VaultAbsLts (u : Nat) : SealevelLts VaultAbsState Nat Nat VaultIx := ⟨VaultAbsStep u⟩

/-- Deposit-cap invariant (`0 < depositCap`, since `depositCap = 0` means unlimited in
    `PercolatorVault.lean`) plus the share bounds of a queued user. No maturity requirement. -/
def VaultAbsInv (K : Nat) (s : VaultAbsState) : Prop :=
  0 < s.depositCap ∧ s.depositCap = K ∧ s.unlockSlot < UInt64.size ∧
  (0 < s.userPending →
    s.userPending ≤ s.pendingShares ∧ s.userPending ≤ s.userShares ∧ s.userShares ≤ s.totalShares)

theorem depNext_shares_ge {amt : Nat} {s : VaultAbsState}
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
  obtain ⟨hPosCap, hK, hUnl, hPend⟩ := hInv
  cases hStep with
  | adv _ _ _ => exact ⟨hPosCap, hK, hUnl, hPend⟩
  | wd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨hPosCap, hK, by simp [wdNext], fun h => absurd h (by simp [wdNext])⟩
  | dep _ _ _ _ _ _ =>
    refine ⟨hPosCap, hK, hUnl, fun hPos => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hPend hPos
    exact ⟨h1, h2, depNext_shares_ge h3⟩
  | cancel _ _ _ hZ =>
    refine ⟨hPosCap, hK, hUnl, fun hPos => ?_⟩
    have h1 := (hPend hPos).1
    dsimp only at hPos
    omega
  | idle _ => exact ⟨hPosCap, hK, hUnl, hPend⟩
  | arm _ _ _ _ => exact ⟨hPosCap, hK, hUnl, hPend⟩
  | unwind _ _ _ _ _ _ => exact ⟨hPosCap, hK, hUnl, hPend⟩

/-- One unit of exit latency while the AMM exit mode is not yet armed. -/
def armBit (s : VaultAbsState) : Nat := if s.armed = true then 0 else 1

def vaultMu (s : VaultAbsState) : Nat :=
  if s.userPending = 0 then 0 else (s.unlockSlot - s.slot) + s.totalIm + armBit s + 1

def vaultKappa (s : VaultAbsState) : Nat := s.depositCap - s.vaultNav

open Classical in
/-- Honest exit strategy: wait for maturity, withdraw when flat or when the open-leg gate is open,
    otherwise arm the AMM exit (Op 7) and then unwind inventory with reducing fills. -/
noncomputable def vaultHonestAct (u : Nat) (s : VaultAbsState) : SealevelAction Nat Nat VaultIx :=
  if s.slot < s.unlockSlot then mkVaultAct u .advanceSlot
  else if s.totalIm = 0 ∨ s.openGate then mkVaultAct u .withdrawPending
  else if s.armed = true then mkVaultAct u .tradeWithMatcher
  else mkVaultAct u .requestAmmExit

theorem vault_lock_footprint_facts (u actor amt : Nat) :
    Interferes (mkVaultAct actor (.deposit amt)) (mkVaultAct u .withdrawPending) ∧
    Interferes (mkVaultAct actor .cancelAmmExit) (mkVaultAct u .withdrawPending) ∧
    ¬ Interferes (mkVaultAct actor .advanceSlot) (mkVaultAct u .withdrawPending) ∧
    Interferes (mkVaultAct actor (.deposit amt)) (mkVaultAct u .advanceSlot) ∧
    Interferes (mkVaultAct actor .requestAmmExit) (mkVaultAct u .withdrawPending) ∧
    Interferes (mkVaultAct actor .tradeWithMatcher) (mkVaultAct u .withdrawPending) ∧
    Interferes (mkVaultAct actor (.deposit amt)) (mkVaultAct u .tradeWithMatcher) ∧
    Interferes (mkVaultAct actor .tradeWithMatcher) (mkVaultAct u .advanceSlot) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Interferes, mkVaultAct, vaultReads, vaultWrites, DisjointLocks]

theorem vault_advance_withdraw_diamond {u actor : Nat} {s s₁ s₂ : VaultAbsState}
    (hAdv : (VaultAbsLts u).step s (mkVaultAct actor .advanceSlot) s₁)
    (hWd : (VaultAbsLts u).step s (mkVaultAct u .withdrawPending) s₂) :
    ∃ t, LtsStep (VaultAbsLts u).step s₁ (mkVaultAct u .withdrawPending) t ∧
      LtsStep (VaultAbsLts u).step s₂ (mkVaultAct actor .advanceSlot) t := by
  cases hAdv with
  | adv g hCap hFlat =>
    cases hWd with
    | wd payout postSh nav' im' ar' g' hPos hGe hP hUs hTot hLe hGate hNav hRem =>
      have hIm : s.totalIm = 0 := by omega
      refine ⟨wdNext payout postSh nav' im' ar' g' { s with slot := s.slot + 1, openGate := g }, ?_, ?_⟩
      · exact .mk (VaultAbsStep.wd payout postSh nav' im' ar' g' hPos (show s.unlockSlot ≤ s.slot + 1 by omega)
          hP hUs hTot hLe (Or.inl hIm) hNav hRem)
      · exact .mk (VaultAbsStep.adv (s := wdNext payout postSh nav' im' ar' g' s) g' hCap (Or.inl rfl))

/-- In a flat state a deposit keeps the withdrawal enabled and strictly consumes deposit headroom. -/
theorem deposit_preserves_withdraw_enabled {u actor amt : Nat} {s s' : VaultAbsState}
    (hFlat : s.totalIm = 0)
    (hEn : Enabled (VaultAbsLts u) s (mkVaultAct u .withdrawPending))
    (hDep : (VaultAbsLts u).step s (mkVaultAct actor (.deposit amt)) s') :
    Enabled (VaultAbsLts u) s' (mkVaultAct u .withdrawPending) ∧
    vaultMu s' = vaultMu s ∧
    vaultKappa s' < vaultKappa s := by
  obtain ⟨_, hWd⟩ := hEn
  cases hWd with
  | wd payout postSh nav' im' ar' g' hPos hGe hP hUs hTot hLe hGate hNav hRem =>
    cases hDep with
    | dep _ _ g _ hAmtPos hCapLe =>
      refine ⟨⟨wdNext payout postSh (s.vaultNav + amt - payout) im' ar' g' { depNext amt s with openGate := g },
        VaultAbsStep.wd payout postSh _ im' ar' g' hPos hGe hP hUs (depNext_shares_ge hTot)
          (Nat.le_trans hLe (Nat.le_add_right _ _)) (Or.inl hFlat)
          (fun _ => ⟨Nat.le_trans (hNav hFlat).1 (Nat.le_add_right _ _), rfl⟩) hRem⟩,
        rfl, ?_⟩
      dsimp only [vaultKappa, depNext]
      omega

end Percolator.Verify.AbstractVaultSovereignModel

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignModel."
