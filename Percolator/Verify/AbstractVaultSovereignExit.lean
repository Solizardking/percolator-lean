import Percolator.Verify.AbstractVaultSovereignConcState

/-!
Concrete `PercolatorVault` #191 LTS, Op 8 blocking theorem, `ReadySim` / `RefinesRS` /
`RefinesRSAt`, and bounded sovereign exit reflection to `SvmState`.
-/

namespace Percolator.Verify.AbstractVaultSovereignExit

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.PercolatorVault
open Percolator.OracleAmmMatcher Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractJustMustExit
open Percolator.Verify.AbstractReadySim Percolator.Verify.AbstractEconPotential
open Percolator.Verify.AbstractVaultCancelUnlockedGuard Percolator.Verify.AbstractVaultCancelPendingGuard
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.AbstractInsAndVaultDelayedExit Percolator.Verify.AbstractVaultSovereignModel
open Percolator.Verify.AbstractVaultSovereignNav Percolator.Verify.AbstractVaultSovereignDispatch
open Percolator.Verify.AbstractVaultSovereignConcState

inductive VaultConcStep (K u : Nat) :
    VaultConcState K → SealevelAction Nat Nat VaultIx → VaultConcState K → Prop where
  | adv {c : VaultConcState K} {actor : Nat} (hCap : c.raw.svmOp3.slot.toNat + 1 < UInt64.size) :
      VaultConcStep K u c (mkVaultAct actor .advanceSlot) ⟨advRaw c.raw, adv_preserves_inv c.inv hCap⟩
  | wd {c c' : VaultConcState K} :
      0 < (absOfConc c.raw).userPending → (absOfConc c.raw).unlockSlot ≤ (absOfConc c.raw).slot →
      PercolatorVault.dispatch c.raw.wdInput c.raw.svmOp3 = .ok () c'.raw.svmOp3 →
      c'.raw.svmOp3.slot = c.raw.svmOp3.slot → c'.raw.coalitionWealth = c.raw.coalitionWealth →
      c'.raw.wdAccs = c.raw.wdAccs →
      absOfConc c'.raw = wdNext (payoutOfFull c.raw.wdAccs c.raw.wdIx c.raw.svmOp3).toNat
        (absOfConc c'.raw).userShares (absOfConc c.raw) →
      VaultConcStep K u c (mkVaultAct u .withdrawPending) c'
  | dep {c c' : VaultConcState K} {actor amt : Nat} :
      actor ≠ u → 0 < amt → (absOfConc c.raw).vaultNav + amt ≤ (absOfConc c.raw).depositCap →
      c'.raw.svmOp3.slot = c.raw.svmOp3.slot → c'.raw.coalitionWealth = c.raw.coalitionWealth - (amt : Int) →
      absOfConc c'.raw = depNext amt (absOfConc c.raw) → VaultConcStep K u c (mkVaultAct actor (.deposit amt)) c'
  | cancel {c c' : VaultConcState K} {actor : Nat} :
      actor ≠ u → ConcOp8Valid c.raw → PercolatorVault.dispatch c.raw.op8Input c.raw.svmOp8 = .ok () c'.raw.svmOp8 →
      c.raw.svmOp3.slot.toNat + 1 < UInt64.size →
      absOfConc c'.raw = { absOfConc c.raw with unlockSlot := c.raw.svmOp3.slot.toNat + 1 } →
      VaultConcStep K u c (mkVaultAct actor .cancelAmmExit) c'
  | idle {c : VaultConcState K} {actor : Nat} :
      actor ≠ u → VaultConcStep K u c (mkVaultAct actor .idle) c

def VaultConcLts (K u : Nat) : SealevelLts (VaultConcState K) Nat Nat VaultIx := ⟨VaultConcStep K u⟩

private theorem op8_ok_implies_zero_pending {c : VaultConcRaw} {s' : SvmState}
    (hSync : ConcViewsSynced c) (hVal : ConcOp8Valid c)
    (hDisp : PercolatorVault.dispatch c.op8Input c.svmOp8 = .ok () s') :
    (absOfConc c).pendingShares = 0 := by
  by_cases hZ : (absOfConc c).pendingShares = 0
  · exact hZ
  · obtain ⟨hp, hLen, hOp, hc1, hc2, hc3, hc4, hAcc⟩ := hVal
    have hPos : 0 < (c.svmOp8.readU64 (dataPtr c.op8Vault + PvOff.totalPendingShares)).toNat := by
      simpa [absOfConc, hSync.2] using Nat.pos_of_ne_zero hZ
    rw [compiled_cancelVaultAmmExit_rejects_while_pending hp hLen hOp ⟨hc1, hc2, hc3, hc4⟩ hAcc hPos] at hDisp
    cases hDisp

/-- Whenever `totalPendingShares > 0`, concrete Op 8 dispatch rejects with `515` and cannot step. -/
theorem vault_conc_op8_blocked {K u : Nat} {c c' : VaultConcState K} {actor : Nat}
    (hValid : ConcOp8Valid c.raw) (hPend : 0 < (absOfConc c.raw).pendingShares) :
    ¬ (VaultConcLts K u).step c (mkVaultAct actor .cancelAmmExit) c' := by
  intro hStep
  cases hStep with
  | cancel _ _ hDisp _ _ => exact absurd (op8_ok_implies_zero_pending c.inv.1 hValid hDisp) (by omega)

private theorem wd_rem_shares_eq {c : VaultConcRaw} {v : SvmState} (hBase : ConcOp3Base c)
    (hUs : (absOfConc c).userPending ≤ (absOfConc c).userShares)
    (hPost : DelayedFlatPost c.wdAccs c.wdIx c.svmOp3 v)
    (hNe : (absOfConc c).userShares - (absOfConc c).userPending ≠ 0) :
    (v.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.shares)).toNat =
      (absOfConc c).userShares - (absOfConc c).userPending := by
  have hLe : c.svmOp3.readU64 (c.wdIx.ptr + 1) ≤ c.svmOp3.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.shares) :=
    UInt64.le_iff_toNat_le.mpr (hBase.burnEq ▸ hUs)
  have hNe64 : c.svmOp3.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.shares) - c.svmOp3.readU64 (c.wdIx.ptr + 1) ≠ 0 :=
    fun hZ => hNe (by
      have hZNat := congrArg UInt64.toNat hZ
      rw [UInt64.toNat_sub_of_le _ _ hLe, hBase.burnEq, UInt64.toNat_zero] at hZNat
      exact hZNat)
  rw [hPost.1.2.2.2.1.1.1 hNe64, UInt64.toNat_sub_of_le _ _ hLe, hBase.burnEq]
  rfl

theorem vault_readySim (K u : Nat) :
    ReadySim (VaultConcLts K u) (VaultAbsLts u) (fun a => a.actor = u) (fun c s => s = absOfConc c.raw) where
  fwd := fun c _ _ a hEq hStep => by
    subst hEq
    cases hStep with
    | adv hCap =>
      have hSlot : (c.raw.svmOp3.slot + 1).toNat = c.raw.svmOp3.slot.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hCap]
      refine ⟨_, .mk (VaultAbsStep.adv hCap), ?_⟩
      dsimp only [absOfConc, advRaw]
      congr 1
      exact hSlot.symm
    | wd hPos hGe hDisp _ _ hAccsEq hAbsEq =>
      obtain ⟨hP, hUs, hTot⟩ := c.inv.2.1.2.2.2.2 hPos
      have hBase := (c.inv.2.2 hPos).2
      obtain ⟨v, hDispV, _, hPost, _, hPayLe, _⟩ := vault_wd_flat_dispatch_slot (delayedHypsOfBase hBase hGe)
        hBase.opcode (fun _ => hBase.handlerDefault) (fun _ => hBase.slotsDisj10240)
      rw [hDisp] at hDispV
      cases hDispV
      refine ⟨_, .mk (VaultAbsStep.wd _ _ hPos hGe hP hUs hTot hPayLe fun hNe => ?_), hAbsEq.symm⟩
      dsimp only [absOfConc]
      rw [hAccsEq]
      exact wd_rem_shares_eq hBase hUs hPost hNe
    | dep hNe hAmt hCapLe _ _ hAbsEq => exact ⟨_, .mk (VaultAbsStep.dep _ _ hNe hAmt hCapLe), hAbsEq.symm⟩
    | cancel hNe hVal hDisp hCap hAbsEq =>
      exact ⟨_, .mk (VaultAbsStep.cancel hNe (op8_ok_implies_zero_pending c.inv.1 hVal hDisp) hCap), hAbsEq.symm⟩
    | idle hNe => exact ⟨_, .mk (VaultAbsStep.idle hNe), rfl⟩
  bwd_enabled := fun c _ _ hEq hAct ⟨_, hStep⟩ => by
    subst hEq
    cases hStep with
    | adv hCap => exact ⟨_, VaultConcStep.adv hCap⟩
    | wd _ _ hPos hGe hP hUs hTot _ _ =>
      have hBase := (c.inv.2.2 hPos).2
      obtain ⟨v, hDisp, hSlot, hPost, hDepCap, hPayLe, hNavDec⟩ := vault_wd_flat_dispatch_slot
        (delayedHypsOfBase hBase hGe) hBase.opcode (fun _ => hBase.handlerDefault) (fun _ => hBase.slotsDisj10240)
      have hDrain := hPost.2.2 hBase.burnEq
      have hPendSub : (v.readU64 (dataPtr c.raw.wdAccs.vault + PvOff.totalPendingShares)).toNat =
          (absOfConc c.raw).pendingShares - (absOfConc c.raw).userPending := by
        rw [hPost.1.2.2.1]
        simp only [show c.raw.svmOp3.readU64 (c.raw.wdIx.ptr + 1) ≥
          c.raw.svmOp3.readU64 (dataPtr c.raw.wdAccs.receipt + PvRecOff.pendingWithdrawShares) from
          hBase.burnEq ▸ UInt64.le_refl _, ↓reduceIte]
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hBase.pend)]
        rfl
      have hTotSub : (v.readU64 (dataPtr c.raw.wdAccs.vault + PvOff.totalShares)).toNat =
          (absOfConc c.raw).totalShares - (absOfConc c.raw).userPending := by
        rw [hPost.1.2.1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hBase.burnEq ▸ Nat.le_trans hUs hTot)),
          hBase.burnEq]
        rfl
      let s8' := c.raw.svmOp8.writeU64 (dataPtr c.raw.op8Vault + PvOff.totalPendingShares)
        (v.readU64 (dataPtr c.raw.wdAccs.vault + PvOff.totalPendingShares))
      let raw' : VaultConcRaw := { c.raw with svmOp3 := v, svmOp8 := s8' }
      have hSync' : ConcViewsSynced raw' :=
        ⟨c.inv.1.1.trans hSlot.symm, SvmState.readU64_writeU64_same _ _ _⟩
      have hAbsEq : absOfConc raw' = wdNext (payoutOfFull c.raw.wdAccs c.raw.wdIx c.raw.svmOp3).toNat
          (absOfConc raw').userShares (absOfConc c.raw) := by
        simp [raw', absOfConc, wdNext, hSlot, hTotSub, hPendSub, hDrain.2.1, hDrain.2.2.2.1, hDepCap, hNavDec]
      have hInv' : VaultConcInv K raw' :=
        ⟨hSync', hAbsEq ▸ vaultAbsInv_pres (absOfConc c.raw) (mkVaultAct u .withdrawPending) _ c.inv.2.1
          (VaultAbsStep.wd _ _ hPos hGe hP hUs hTot hPayLe fun hNe => wd_rem_shares_eq hBase hUs hPost hNe),
         fun hP' => absurd (Eq.mp (congrArg (fun x => 0 < x.userPending) hAbsEq) hP') (Nat.lt_irrefl 0)⟩
      exact ⟨⟨raw', hInv'⟩, VaultConcStep.wd hPos hGe hDisp hSlot rfl rfl hAbsEq⟩
    | dep _ _ hNe => exact absurd hAct hNe
    | cancel hNe => exact absurd hAct hNe
    | idle hNe => exact absurd hAct hNe

theorem vault_refinesRS (K u : Nat) :
    RefinesRS (VaultConcLts K u) (VaultAbsLts u) (fun a => a.actor = u) (fun _ => True) (VaultAbsInv K) :=
  ⟨fun c s => s = absOfConc c.raw, vault_readySim K u, fun c _ => ⟨absOfConc c.raw, c.inv.2.1, rfl⟩⟩

theorem vault_refinesRSAt {K u : Nat} (c₀ : VaultConcState K) :
    RefinesRSAt (VaultConcLts K u) (VaultAbsLts u) (fun a => a.actor = u) c₀ (absOfConc c₀.raw) :=
  ⟨fun c s => s = absOfConc c.raw, vault_readySim K u, fun _ hc => ⟨absOfConc c₀.raw, rfl, hc ▸ rfl⟩⟩

theorem vault_concrete_mustExit (K u : Nat) (c : VaultConcState K) :
    MustExit (VaultConcLts K u) u (fun st => vaultMu (absOfConc st.raw))
      (fun st => vaultKappa (absOfConc st.raw)) (fun st => vaultHonestAct u (absOfConc st.raw))
      (fun st =>
        (st.raw.svmOp3.readU64 (dataPtr st.raw.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat = 0) c :=
  readySim_reflects_mustExit (vault_readySim K u) (fun _ => rfl) (fun _ _ _ h1 h2 => h1.trans h2.symm)
    (vault_pending_mustExit u K (absOfConc c.raw) c.inv.2.1)

theorem vault_concrete_bounded_exit {K u J : Nat} (tr : Nat → VaultConcState K)
    (act : Nat → SealevelAction Nat Nat VaultIx) (hJust : VanGlabbeekJust (VaultConcLts K u) u
      (fun st => vaultMu (absOfConc st.raw))
      (fun st => (st.raw.svmOp3.readU64 (dataPtr st.raw.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat = 0)
      J tr act) :
    ∃ k, k ≤ exitBound J K (vaultMu (absOfConc (tr 0).raw)) (vaultKappa (absOfConc (tr 0).raw)) ∧
      ((tr k).raw.svmOp3.readU64 (dataPtr (tr k).raw.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat = 0 :=
  readySim_reflects_just_liveness (vault_readySim K u) (fun _ => rfl) (fun _ _ _ h1 h2 => h1.trans h2.symm)
    (fun _ _ _ hI hS => vaultAbsInv_pres _ _ _ hI hS) (fun s hI => hI.2.1 ▸ Nat.sub_le s.depositCap s.vaultNav)
    (vault_pending_mustExit u K) tr act hJust (tr 0).inv.2.1

end Percolator.Verify.AbstractVaultSovereignExit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignExit."
