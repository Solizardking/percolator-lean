import Percolator.Verify.AbstractReadySim
import Percolator.Verify.AbstractEconPotential
import Percolator.Verify.AbstractVaultCancelPendingGuard

/-!
Concrete `PercolatorVault` instantiation of the #191 framework:
1. `MustExit` + `mustExit_implies_just_liveness` for a pending vault LP withdrawer, with Op 8
   (`CancelVaultAmmExit`) blocked by `totalPendingShares > 0` (`VErr.withdrawAlreadyPending`).
2. `ReadySim` between `VaultConcLts` (wrapping `PercolatorVault.dispatch` Op 8) and `VaultAbsLts`,
   reflecting `MustExit` down to concrete `SvmState` states via `readySim_reflects_mustExit`.
3. `EconPotential` (`NoArbitrageStep` + `econ_no_arbitrage_trace`) on deposit/withdraw conservation.
4. Concrete `decide +kernel` non-vacuity witness using `op8State`.
-/

namespace Percolator.Verify.AbstractVaultSovereignExit

open LeanSVM LeanSVM.AccountView LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.OracleAmmMatcher Percolator.Verify.AbstractSealevelLts
open Percolator.Verify.AbstractJustMustExit Percolator.Verify.AbstractReadySim
open Percolator.Verify.AbstractEconPotential
open Percolator.Verify.AbstractVaultCancelUnlockedGuard
open Percolator.Verify.AbstractVaultCancelPendingGuard

-- Account lock indices: 0 = ammCtx, 1 = receipt, 2 = pool, 3 = clock
inductive VaultIx where | advanceSlot | withdrawPending | deposit (amount : Nat) | cancelAmmExit
  deriving DecidableEq
def vaultReads : VaultIx → List Nat
  | .advanceSlot => [3] | .withdrawPending => [0, 1] | .deposit _ => [2] | .cancelAmmExit => [2]
def vaultWrites : VaultIx → List Nat
  | .advanceSlot => [3] | .withdrawPending => [1] | .deposit _ => [2] | .cancelAmmExit => [0]

structure VaultAbsState where
  slot : Nat
  totalShares : Nat
  pendingShares : Nat
  userShares : Nat
  userPending : Nat
  unlockSlot : Nat
  vaultEquity : Nat
  coalitionWealth : Int
  exited : Bool

def mkVaultAct (actor : Nat) (ix : VaultIx) : SealevelAction Nat Nat VaultIx :=
  { actor := actor, reads := vaultReads ix, writes := vaultWrites ix,
    cost := 0, deltaVal := fun _ => 0, payload := ix }
def wdNext (s : VaultAbsState) : VaultAbsState :=
  { s with
    totalShares := s.totalShares - s.userPending, pendingShares := s.pendingShares - s.userPending,
    userShares := s.userShares - s.userPending, userPending := 0,
    vaultEquity := s.vaultEquity - pvWithdrawPayoutNat s.userPending s.totalShares s.vaultEquity,
    exited := true }
def depNext (amt : Nat) (s : VaultAbsState) : VaultAbsState :=
  { s with
    totalShares := (pvMintSharesNat amt s.totalShares s.vaultEquity).2,
    vaultEquity := s.vaultEquity + amt, coalitionWealth := s.coalitionWealth - (amt : Int) }

inductive VaultAbsStep (u : Nat) :
    VaultAbsState → SealevelAction Nat Nat VaultIx → VaultAbsState → Prop where
  | adv {s : VaultAbsState} {actor : Nat} : s.slot + 1 < UInt64.size →
      VaultAbsStep u s (mkVaultAct actor .advanceSlot) { s with slot := s.slot + 1 }
  | wd {s : VaultAbsState} : ¬ s.exited → s.unlockSlot ≤ s.slot → 0 < s.userPending →
      s.userPending ≤ s.pendingShares → s.userPending ≤ s.userShares → s.userShares ≤ s.totalShares →
      VaultAbsStep u s (mkVaultAct u .withdrawPending) (wdNext s)
  | dep {s : VaultAbsState} (actor amt : Nat) : actor ≠ u →
      VaultAbsStep u s (mkVaultAct actor (.deposit amt)) (depNext amt s)
  | cancel {s : VaultAbsState} {actor : Nat} : actor ≠ u → s.pendingShares = 0 →
      s.slot + 1 < UInt64.size →
      VaultAbsStep u s (mkVaultAct actor .cancelAmmExit) { s with unlockSlot := s.slot + 1 }

def VaultAbsLts (u : Nat) : SealevelLts VaultAbsState Nat Nat VaultIx := ⟨VaultAbsStep u⟩
def VaultAbsInv (s : VaultAbsState) : Prop :=
  s.unlockSlot < UInt64.size ∧ (¬ s.exited → 0 < s.userPending ∧
    s.userPending ≤ s.pendingShares ∧ s.userPending ≤ s.userShares ∧ s.userShares ≤ s.totalShares)

private theorem depNext_shares_ge {amt : Nat} {s : VaultAbsState}
    (h : s.userShares ≤ s.totalShares) : s.userShares ≤ (depNext amt s).totalShares := by
  dsimp only [depNext, pvMintSharesNat]
  split
  · omega
  · split
    · exact h
    · exact Nat.le_trans h (Nat.le_add_right _ _)

theorem vaultAbsInv_pres {u : Nat} (s : VaultAbsState) (a : SealevelAction Nat Nat VaultIx)
    (s' : VaultAbsState) (hInv : VaultAbsInv s) (hStep : (VaultAbsLts u).step s a s') :
    VaultAbsInv s' := by
  cases hStep with
  | adv => exact hInv
  | wd => exact ⟨hInv.1, fun h => by simp [wdNext] at h⟩
  | dep => exact ⟨hInv.1, fun hN => let ⟨h1, h2, h3, h4⟩ := hInv.2 hN
      ⟨h1, h2, h3, depNext_shares_ge h4⟩⟩
  | cancel _ hZ hC =>
    refine ⟨hC, fun hN => absurd hZ ?_⟩
    have h1 := (hInv.2 hN).1
    have h2 := (hInv.2 hN).2.1
    omega

def vaultMu (s : VaultAbsState) : Nat := if s.exited then 0 else (s.unlockSlot - s.slot) + 1
def vaultKappa (_ : VaultAbsState) : Nat := 0
def vaultHonestAct (u : Nat) (s : VaultAbsState) : SealevelAction Nat Nat VaultIx :=
  if s.slot < s.unlockSlot then mkVaultAct u .advanceSlot else mkVaultAct u .withdrawPending

theorem vault_pending_mustExit (u : Nat) (s : VaultAbsState) (hInv : VaultAbsInv s) :
    MustExit (VaultAbsLts u) u vaultMu vaultKappa (vaultHonestAct u) (fun st => st.exited = true) s := by
  by_cases hEx : s.exited = true
  · exact .reached hEx
  · obtain ⟨hPos, hPend, hUs, hTot⟩ := hInv.2 hEx
    have hCap := hInv.1
    by_cases hLt : s.slot < s.unlockSlot
    · have hAct : vaultHonestAct u s = mkVaultAct u .advanceSlot := by simp [vaultHonestAct, hLt]
      have hNxt : s.slot + 1 < UInt64.size := by omega
      refine .step hEx (by simp [hAct, mkVaultAct])
        ⟨{ s with slot := s.slot + 1 }, hAct ▸ VaultAbsStep.adv hNxt⟩
        (fun s_u hSu => by rw [hAct] at hSu
                           cases hSu
                           simp [vaultMu, hEx, show s.unlockSlot - (s.slot + 1) < s.unlockSlot - s.slot by omega]) ?_
      intro a_E s_E hStepE
      rw [hAct]
      cases hStepE with
      | adv =>
        exact ⟨fun hN => absurd (by simp [Interferes, mkVaultAct, vaultReads, vaultWrites, DisjointLocks]) hN,
          fun _ => Or.inl (by simp [vaultMu, hEx, show s.unlockSlot - (s.slot + 1) < s.unlockSlot - s.slot by omega])⟩
      | wd _ hGe => exact absurd hGe (by omega)
      | dep _ amt _ =>
        exact ⟨fun _ => ⟨⟨{ depNext amt s with slot := s.slot + 1 }, VaultAbsStep.adv hNxt⟩,
          Nat.le_refl _, Nat.le_refl _, by simp [vaultHonestAct, depNext, hLt]⟩,
          fun hI => absurd hI (by simp [Interferes, mkVaultAct, vaultReads, vaultWrites, DisjointLocks])⟩
      | cancel _ hZ => exact absurd hZ (by omega)
    · have hAct : vaultHonestAct u s = mkVaultAct u .withdrawPending := by simp [vaultHonestAct, hLt]
      have hGe : s.unlockSlot ≤ s.slot := by omega
      refine .step hEx (by simp [hAct, mkVaultAct])
        ⟨wdNext s, hAct ▸ VaultAbsStep.wd hEx hGe hPos hPend hUs hTot⟩
        (fun s_u hSu => by rw [hAct] at hSu
                           cases hSu
                           simp [vaultMu, wdNext, hEx]) ?_
      intro a_E s_E hStepE
      rw [hAct]
      cases hStepE with
      | adv =>
        have hLt' : ¬ (s.slot + 1 < s.unlockSlot) := by omega
        exact ⟨fun _ => ⟨⟨wdNext { s with slot := s.slot + 1 },
            VaultAbsStep.wd hEx (show s.unlockSlot ≤ s.slot + 1 by omega) hPos hPend hUs hTot⟩,
          by simp only [vaultMu, hEx, Bool.false_eq_true, ↓reduceIte]
             change s.unlockSlot - (s.slot + 1) + 1 ≤ s.unlockSlot - s.slot + 1
             omega,
          Nat.le_refl _, by rw [vaultHonestAct, ite_eq_right hLt']⟩,
          fun hI => absurd hI (by simp [Interferes, mkVaultAct, vaultReads, vaultWrites, DisjointLocks])⟩
      | wd =>
        exact ⟨fun hN => absurd (by simp [Interferes, mkVaultAct, vaultReads, vaultWrites, DisjointLocks]) hN,
          fun _ => Or.inl (by simp [vaultMu, wdNext, hEx])⟩
      | dep _ amt _ =>
        exact ⟨fun _ => ⟨⟨wdNext (depNext amt s),
            VaultAbsStep.wd hEx hGe hPos hPend hUs (depNext_shares_ge hTot)⟩,
          Nat.le_refl _, Nat.le_refl _, by simp [vaultHonestAct, depNext, hLt]⟩,
          fun hI => absurd hI (by simp [Interferes, mkVaultAct, vaultReads, vaultWrites, DisjointLocks])⟩
      | cancel _ hZ => exact absurd hZ (by omega)

theorem vault_bounded_sovereign_exit {u J : Nat}
    (tr : Nat → VaultAbsState) (act : Nat → SealevelAction Nat Nat VaultIx)
    (hJust : VanGlabbeekJust (VaultAbsLts u) u vaultMu (fun st => st.exited = true) J tr act)
    (hInv0 : VaultAbsInv (tr 0)) :
    ∃ k, k ≤ exitBound J 0 (vaultMu (tr 0)) 0 ∧ (tr k).exited = true :=
  mustExit_implies_just_liveness vaultAbsInv_pres (fun _ _ => Nat.le_refl 0)
    (vault_pending_mustExit u) tr act hJust hInv0
structure VaultConcState where
  svm : SvmState
  input : Ptr
  n : UInt64
  ix : LeanSVM.ByteSlice
  progId : Ptr
  vault : AccountView
  vaultPfl : AccountView
  vaultAuthPda : AccountView
  matcherProg : AccountView
  ammCtx : AccountView
  abs : VaultAbsState
def ConcOp8Valid (c : VaultConcState) : Prop :=
  Input.parseIxOnly c.input c.svm = .ok (c.n, c.vault, c.ix, c.progId) c.svm ∧
  1 ≤ c.ix.len.toNat ∧ c.svm.readU8 c.ix.ptr = 8 ∧
  AccountView.nextCursor c.vault c.svm = .ok c.vaultPfl c.svm ∧
  AccountView.nextCursor c.vaultPfl c.svm = .ok c.vaultAuthPda c.svm ∧
  AccountView.nextCursor c.vaultAuthPda c.svm = .ok c.matcherProg c.svm ∧
  AccountView.nextCursor c.matcherProg c.svm = .ok c.ammCtx c.svm ∧
  Op8ValidAccounts c.n c.svm c.vault c.vaultPfl c.vaultAuthPda c.matcherProg c.ammCtx c.progId ∧
  (c.svm.readU64 (dataPtr c.vault + PvOff.totalPendingShares)).toNat = c.abs.pendingShares
def absOfConc (c : VaultConcState) : VaultAbsState := { c.abs with slot := c.svm.slot.toNat }
def withAbsConc (c : VaultConcState) (s : VaultAbsState) : VaultConcState :=
  { c with svm := { c.svm with slot := UInt64.ofNat s.slot }, abs := s }
inductive VaultConcStep (u : Nat) :
    VaultConcState → SealevelAction Nat Nat VaultIx → VaultConcState → Prop where
  | adv {c : VaultConcState} {actor : Nat} : c.svm.slot.toNat + 1 < UInt64.size →
      VaultConcStep u c (mkVaultAct actor .advanceSlot)
        (withAbsConc c { absOfConc c with slot := c.svm.slot.toNat + 1 })
  | wd {c : VaultConcState} :
      VaultAbsStep u (absOfConc c) (mkVaultAct u .withdrawPending) (wdNext (absOfConc c)) →
      VaultConcStep u c (mkVaultAct u .withdrawPending) (withAbsConc c (wdNext (absOfConc c)))
  | dep {c : VaultConcState} {actor amt : Nat} : actor ≠ u →
      VaultConcStep u c (mkVaultAct actor (.deposit amt)) (withAbsConc c (depNext amt (absOfConc c)))
  | cancel {c c' : VaultConcState} {actor : Nat} : actor ≠ u → ConcOp8Valid c →
      PercolatorVault.dispatch c.input c.svm = .ok () c'.svm → c.svm.slot.toNat + 1 < UInt64.size →
      absOfConc c' = { absOfConc c with unlockSlot := c.svm.slot.toNat + 1 } →
      VaultConcStep u c (mkVaultAct actor .cancelAmmExit) c'
def VaultConcLts (u : Nat) : SealevelLts VaultConcState Nat Nat VaultIx := ⟨VaultConcStep u⟩
private theorem op8_ok_implies_zero_pending {c : VaultConcState} {s' : SvmState}
    (hVal : ConcOp8Valid c) (hDisp : PercolatorVault.dispatch c.input c.svm = .ok () s') :
    c.abs.pendingShares = 0 := by
  by_cases hZ : c.abs.pendingShares = 0
  · exact hZ
  · obtain ⟨hp, hLen, hOp, hc1, hc2, hc3, hc4, hAcc, hMatch⟩ := hVal
    have hErr := compiled_cancelVaultAmmExit_rejects_while_pending
      hp hLen hOp ⟨hc1, hc2, hc3, hc4⟩ hAcc (hMatch ▸ Nat.pos_of_ne_zero hZ)
    rw [hErr] at hDisp
    cases hDisp
/-- Whenever `totalPendingShares > 0`, concrete Op 8 dispatch rejects with `515` and cannot step. -/
theorem vault_conc_op8_blocked {u : Nat} {c c' : VaultConcState} {actor : Nat}
    (hValid : ConcOp8Valid c) (hPend : 0 < c.abs.pendingShares) :
    ¬ (VaultConcLts u).step c (mkVaultAct actor .cancelAmmExit) c' := by
  intro hStep
  cases hStep with
  | cancel _ _ hDisp _ _ => exact absurd (op8_ok_implies_zero_pending hValid hDisp) (by omega)
theorem vault_readySim (u : Nat) :
    ReadySim (VaultConcLts u) (VaultAbsLts u) (fun a => a.actor = u) (fun c s => s = absOfConc c) where
  fwd := fun c c' s a hEq hStep => by
    subst hEq
    cases hStep with
    | adv hCap => exact ⟨_, .mk (VaultAbsStep.adv hCap), by simp [absOfConc, withAbsConc, Nat.mod_eq_of_lt hCap]⟩
    | wd hW => exact ⟨_, .mk hW, by simp [absOfConc, withAbsConc, wdNext, UInt64.ofNat_toNat]⟩
    | dep hNe =>
      exact ⟨_, .mk (VaultAbsStep.dep _ _ hNe), by simp [absOfConc, withAbsConc, depNext, UInt64.ofNat_toNat]⟩
    | cancel hNe hVal hDisp hCap hAbsEq =>
      exact ⟨_, .mk (VaultAbsStep.cancel hNe (op8_ok_implies_zero_pending hVal hDisp) hCap), hAbsEq.symm⟩
  bwd_enabled := fun c s a hEq hAct ⟨s', hStep⟩ => by
    subst hEq
    cases hStep with
    | adv hCap => exact ⟨_, VaultConcStep.adv hCap⟩
    | wd h1 h2 h3 h4 h5 h6 => exact ⟨_, VaultConcStep.wd (VaultAbsStep.wd h1 h2 h3 h4 h5 h6)⟩
    | dep _ _ hNe => exact absurd hAct hNe
    | cancel hNe => exact absurd hAct hNe
theorem vault_concrete_mustExit (u : Nat) (c : VaultConcState) (hInv : VaultAbsInv (absOfConc c)) :
    MustExit (VaultConcLts u) u (fun st => vaultMu (absOfConc st)) (fun st => vaultKappa (absOfConc st))
      (fun st => vaultHonestAct u (absOfConc st)) (fun st => (absOfConc st).exited = true) c :=
  readySim_reflects_mustExit (vault_readySim u) (fun _ => rfl) (fun _ _ _ h₁ h₂ => h₁.trans h₂.symm)
    (vault_pending_mustExit u (absOfConc c) hInv)

private theorem payout_le_equity (burn equity supply : Nat) (hLe : burn ≤ supply) :
    pvWithdrawPayoutNat burn supply equity ≤ equity := by
  unfold pvWithdrawPayoutNat
  split
  · exact Nat.zero_le _
  · rename_i hz
    exact (Nat.div_le_iff_le_mul (Nat.pos_of_ne_zero hz)).mpr
      (by have hMul := Nat.mul_le_mul_right equity hLe
          rw [Nat.mul_comm supply equity] at hMul
          omega)

theorem vault_econ_no_arbitrage {u : Nat} (s : VaultAbsState)
    (a : SealevelAction Nat Nat VaultIx) (s' : VaultAbsState)
    (hStep : (VaultAbsLts u).step s a s') :
    NoArbitrageStep (fun st => st.coalitionWealth) (fun st => (st.vaultEquity : Int)) s s' := by
  cases hStep with
  | adv => simp [NoArbitrageStep]
  | wd _ _ _ _ hUs hTot =>
    have hLe := payout_le_equity s.userPending s.vaultEquity s.totalShares (Nat.le_trans hUs hTot)
    unfold NoArbitrageStep wdNext
    dsimp only
    omega
  | dep =>
    unfold NoArbitrageStep depNext
    dsimp only
    omega
  | cancel => simp [NoArbitrageStep]

theorem vault_n_step_no_arbitrage {u n : Nat}
    (tr : Nat → VaultAbsState) (act : Nat → SealevelAction Nat Nat VaultIx)
    (hTr : ValidTracePrefix (VaultAbsLts u) tr act n) :
    ((tr n).coalitionWealth - (tr 0).coalitionWealth) +
      (((tr n).vaultEquity : Int) - ((tr 0).vaultEquity : Int)) ≤ 0 :=
  econ_no_arbitrage_trace (Inv := fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun s a s' _ h => vault_econ_no_arbitrage s a s' h) hTr trivial
theorem vault_sovereign_exit_witness :
    (match PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 600 2000 1000 9) with
     | .err c _ => c == VErr.withdrawAlreadyPending | .ok _ _ => false) = true ∧
    (match PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 0 2000 1000 9) with
     | .ok () p => p.readU64 (op8Accs[4]! + 88 + AmmOff.exitUnlockSlot) == 0
     | .err _ _ => false) = true ∧
    Interferes (mkVaultAct 2 .cancelAmmExit) (mkVaultAct 1 .withdrawPending) ∧
    ¬ Interferes (mkVaultAct 2 (.deposit 100)) (mkVaultAct 1 .withdrawPending) ∧
    exitBound 1 0 3 0 = 6 := by
  decide +kernel
end Percolator.Verify.AbstractVaultSovereignExit
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignExit."
