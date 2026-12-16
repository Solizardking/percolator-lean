import Percolator.Verify.AbstractVaultInvExitFill
import Percolator.Verify.AbstractVaultInvExitOpenCore
import Percolator.Verify.AbstractVaultSovereignOpenFive

/-!
# Concrete Inventory-Bearing Exit Witness for the #191 Sovereign Exit Framework (Issue #195)

A gate-closed, inventory-bearing vault that exits through the AMM exit route, with every transaction a
kernel-checked compiled run on ONE account world (`AbstractVaultInvExitData`):
`invSt0` (queued `960000 / 1000000` shares, matured, `totalIm = 10000`, not armed)
`-- Op 7 RequestVaultAmmExit -->` `invSt1` (armed) `-- Core TradeWithMatcher reducing fill -->`
`invSt2` (`totalIm = 5000 > 0`, open-leg gate open) `-- Op 3 WithdrawVault -->` exited.
- `raw0_closed`, `raw1_closed`: the open-leg Op 3 gate is CLOSED at `invSt0` and `invSt1`
  (`¬ ConcOp3Open`), by `open_wd_closed`: the bundle would force `5 * 10000 <= 995000 - 960000 + 5000`.
  So `NeedsUnwind` holds there and the honest strategy is Op 7, then the reducing fill.
- `inv_closed`, `raw_inv`: `VaultConcInv` is inhabited at all three states. Its Op 7 and reducing-fill
  progress obligations are discharged by the concrete `ArmW` and `UnwindW` (compiled runs), not assumed.
- `vault_inventory_exit_compiled`: the compiled facts of the route, including the Op 7 trigger derived
  from the compiled handler (`TriggerAt`, here through its IM half) and the compiled Op 3 on `invSt2`.
- `vault_inventory_exit_trace` and `vault_inventory_bounded_exit`: an infinite `1`-just execution
  `invSt0 -> invSt1 -> invSt2 -> exited -> ...` in which the user (actor `1`, the receipt owner who
  also signs the fill) fires all three steps, and `vault_concrete_bounded_exit` applied to it.
Scope, stated honestly:
- `raw1` is `raw0` with only the AMM `exitRequestSlot` word written (the `commitAmm` model of
  `AbstractVaultSovereignConcTx`). The fill itself runs on stage `1`, whose four exit words are
  kernel-compared with the Op 7 post-state (`arm_run`).
- Stage `2` is a literal chain. `AbstractVaultInvExitRuns` kernel-compares it with the compiled fill
  post-state on the whole LP portfolio, market and `Dex`, and on seven matcher context words. Its other
  matcher context bytes and its taker portfolio (not an Op 3 account) are not kernel-compared.
- In the fixture the queued LP is also the taker of the fill, so the "willing, live counterparty" is the
  user's own opposite position. In general the obligations of `VaultConcInv` remain assumptions.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultInvExitWitness

open LeanSVM LeanSVM.AccountView LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractJustMustExit
open Percolator.Verify.AbstractEconPotential Percolator.Verify.AbstractVaultAmmExit
open Percolator.Verify.AbstractVaultSovereignModel Percolator.Verify.AbstractVaultSovereignConcState
open Percolator.Verify.AbstractVaultSovereignConcTx Percolator.Verify.AbstractVaultSovereignExit
open Percolator.Verify.AbstractVaultSovereignTrace Percolator.Verify.AbstractVaultInvExitData
open Percolator.Verify.AbstractVaultInvExitKit Percolator.Verify.AbstractVaultInvExitStates
open Percolator.Verify.AbstractVaultInvExitArm Percolator.Verify.AbstractVaultInvExitFill
open Percolator.Verify.AbstractVaultInvExitOpenCore Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultSovereignOpenFive Percolator.Verify.AbstractVaultSovereignOpenDispatch

/-- The three states of the route. -/
def invI (c : VaultConcRaw) : Prop := c = raw0 ∨ c = raw1 ∨ c = raw2

/-- Abstract fields of the armed state. -/
theorem raw1_fields : (absOfConc raw1).slot = 10 ∧ (absOfConc raw1).userPending = 960000 ∧
    (absOfConc raw1).unlockSlot = 8 ∧ (absOfConc raw1).totalIm = 10000 ∧ (absOfConc raw1).armed = true := by
  obtain ⟨h1, _, _, _, h5, h6, _, h8, _⟩ := raw0_fields
  rw [raw1_abs]
  exact ⟨h1, h5, h6, h8, rfl⟩

/-- Reads of the two gate-closed states that decide the exit gate for the queued payout. -/
theorem closed_reads (c : VaultConcRaw) (h : c = raw0 ∨ c = raw1) :
    c.svm.readU64 (dataPtr wdA.receipt + PvRecOff.pendingWithdrawShares) > 0 ∧
    c.svm.readU64 (dataPtr wdA.receipt + PvRecOff.withdrawUnlockSlot) ≤ c.svm.slot ∧
    payoutOfFull wdA wdIxS c.svm = 960000 ∧ c.svm.readU64 (dataPtr wdA.vaultPfl + PflOff.totalIm) = 10000 ∧
    c.svm.readU64 (dataPtr wdA.vaultPfl + PflOff.capital) = 995000 ∧
    c.svm.readU64 (dataPtr wdA.vaultPfl + PflOff.totalLockedMm) = 5000 := by
  rcases h with rfl | rfl
  all_goals decide +kernel

private theorem closed_of (c : VaultConcRaw) (h : c = raw0 ∨ c = raw1) :
    ¬ OpenWdHyps 14 ACC_MEM_LO wdA [wdMkt] wdIxS wdPid c.svm := by
  obtain ⟨hP, hM, hPay, hIm, hCap, hLk⟩ := closed_reads c h
  refine open_wd_closed hP hM ?_ ?_
  all_goals
    rw [hPay]
    try rw [hIm, hCap, hLk]
    decide

/-- **The gate is closed before the fill**: no open-leg Op 3 premise bundle exists at `raw0`. -/
theorem raw0_closed : ¬ ConcOp3Open raw0 := closed_of raw0 (Or.inl rfl)

/-- The gate stays closed after arming: Op 7 alone does not open it. -/
theorem raw1_closed : ¬ ConcOp3Open raw1 := closed_of raw1 (Or.inr rfl)

/-- `NeedsUnwind` holds at both gate-closed states: queued against inventory with the gate closed. -/
theorem raw_needs : NeedsUnwind (absOfConc raw0) ∧ NeedsUnwind (absOfConc raw1) := by
  obtain ⟨_, _, _, _, a5, _, _, a8, _⟩ := raw0_fields
  obtain ⟨_, b5, _, b8, _⟩ := raw1_fields
  exact ⟨⟨by omega, by omega, raw0_closed⟩, ⟨by omega, by omega, raw1_closed⟩⟩

/-- `invI` is closed under the honest progress obligations, by the concrete compiled witnesses. -/
theorem inv_closed {t7 : VaultTx} {t23 : CoreTradeTx} (h7 : ArmW raw0 t7 raw1) (h23 : UnwindW raw1 t23 raw2) :
    ExitReadyClosed 2000000 invI := by
  intro c hc
  obtain ⟨a1, _, _, _, _, a6, _, _, _, _, a11, _⟩ := raw0_fields
  obtain ⟨b1, _, b6, _, b11⟩ := raw1_fields
  obtain ⟨c1, _, _, _, _, c6, _⟩ := raw2_fields
  rcases hc with rfl | rfl | rfl
  · exact ⟨raw0_base, fun _ _ => ⟨t7, raw1, h7, Or.inr (Or.inl rfl)⟩,
      fun _ hA => absurd (a11.symm.trans hA) (by decide), fun hC => absurd hC.2.2 (by omega)⟩
  · exact ⟨raw1_base, fun _ hA => absurd (b11.symm.trans hA) (by decide),
      fun _ _ => ⟨t23, raw2, h23, Or.inr (Or.inr rfl)⟩, fun hC => absurd hC.2.2 (by omega)⟩
  · exact ⟨raw2_base, fun hN _ => absurd raw2_gate hN.2.2, fun hN _ => absurd raw2_gate hN.2.2,
      fun hC => absurd hC.2.2 (by omega)⟩

/-- **`VaultConcInv` is inhabited with inventory**: all three states of the route satisfy the
    coinductive invariant, with its progress obligations met by compiled Op 7 and fill runs. -/
theorem raw_inv : VaultConcInv 2000000 raw0 ∧ VaultConcInv 2000000 raw1 ∧ VaultConcInv 2000000 raw2 := by
  obtain ⟨t7, h7⟩ := arm_exists
  obtain ⟨t23, h23⟩ := fill_exists
  have hCl := inv_closed h7 h23
  exact ⟨.mk invI (Or.inl rfl) hCl, .mk invI (Or.inr (Or.inl rfl)) hCl, .mk invI (Or.inr (Or.inr rfl)) hCl⟩

def invSt0 : VaultConcState 2000000 := ⟨raw0, raw_inv.1⟩
def invSt1 : VaultConcState 2000000 := ⟨raw1, raw_inv.2.1⟩
def invSt2 : VaultConcState 2000000 := ⟨raw2, raw_inv.2.2⟩

/-- The handler's `20%` exit-gate arithmetic for the `960000` payout on the three states (reads of the
    unified `svm`): closed while `totalIm = 10000`, open once the fill leaves `totalIm = 5000`. -/
theorem gate_arith :
    ¬ ((absOfConc raw0).totalIm ≤ ((absOfConc raw0).vaultNav - 960000) / 5) ∧
    ¬ ((absOfConc raw1).totalIm ≤ ((absOfConc raw1).vaultNav - 960000) / 5) ∧
    (absOfConc raw2).totalIm ≤ ((absOfConc raw2).vaultNav - 960000) / 5 := by
  obtain ⟨_, _, _, _, _, _, _, a8, a9, _⟩ := raw0_fields
  obtain ⟨_, _, _, _, _, _, _, c8, c9, _⟩ := raw2_fields
  rw [raw1_abs]
  dsimp only
  rw [a8, a9, c8, c9]
  decide

/-- With the clock ticks disabled, an Op 7 or fill step answers every enabled user action. -/
theorem amm_step_responds {K u x : Nat} {c : VaultConcState K} {ix : VaultIx}
    (hix : ix = .requestAmmExit ∨ ix = .tradeWithMatcher)
    (hNo : ¬ ((absOfConc c.raw).userPending = 0 ∨ (absOfConc c.raw).totalIm = 0 ∨
      (absOfConc c.raw).slot < (absOfConc c.raw).unlockSlot)) (a_u : SealevelAction Nat Nat VaultIx)
    (hH : a_u.actor = u) (hEn : Enabled (VaultConcLts K u) c a_u) :
    mkVaultAct x ix = a_u ∨ Interferes (mkVaultAct x ix) a_u := by
  obtain ⟨c', hS⟩ := hEn
  cases hS with
  | adv _ hFlat => exact absurd hFlat hNo
  | dep _ hNe | cancel _ hNe | idle hNe => exact absurd hH hNe
  | wd | arm | unwind =>
    right
    rcases hix with rfl | rfl
    all_goals simp [Interferes, mkVaultAct, vaultReads, vaultWrites, DisjointLocks]

private theorem st2_ready : 0 < (absOfConc invSt2.raw).userPending ∧
    (absOfConc invSt2.raw).unlockSlot ≤ (absOfConc invSt2.raw).slot ∧
    (absOfConc invSt2.raw).slot + 1 < UInt64.size := by
  obtain ⟨c1, _, _, _, c5, c6, _⟩ := raw2_fields
  change 0 < (absOfConc raw2).userPending ∧ (absOfConc raw2).unlockSlot ≤ (absOfConc raw2).slot ∧
    (absOfConc raw2).slot + 1 < UInt64.size
  rw [c1, c5, c6]
  decide

/-- **The compiled route**: on one account world, the compiled vault Op 7 arms the gate-closed vault
    (its compiled trigger holds on the unified state), the compiled Core fill against the armed matcher
    strictly reduces `totalIm` (`10000 -> 5000`), and the compiled vault Op 3 then pays the queued LP
    (`payoutOfFull = 960000`) while `totalIm = 5000 > 0`, clearing the queue. -/
theorem vault_inventory_exit_compiled :
    ∃ (t7 : VaultTx) (t23 : CoreTradeTx) (c' : VaultConcState 2000000),
      ArmW raw0 t7 raw1 ∧ UnwindW raw1 t23 raw2 ∧ TriggerAt raw0.svm wdA.vault wdA.vaultPfl ∧
      ¬ ConcOp3Open raw0 ∧ ¬ ConcOp3Open raw1 ∧
      (absOfConc raw0).userPending = 960000 ∧ (absOfConc raw0).totalIm = 10000 ∧
      (absOfConc raw0).armed = false ∧ (absOfConc raw1).armed = true ∧ (absOfConc raw2).totalIm = 5000 ∧
      ConcOp3Open raw2 ∧ payoutOfFull wdA wdIxS raw2.svm = 960000 ∧
      VaultConcStep 2000000 1 invSt2 (mkVaultAct 1 .withdrawPending) c' ∧
      PercolatorVault.dispatch ACC_MEM_LO raw2.svm = .ok () c'.raw.svm ∧
      (absOfConc c'.raw).userPending = 0 := by
  obtain ⟨t7, h7⟩ := arm_exists
  obtain ⟨t23, h23⟩ := fill_exists
  obtain ⟨_, _, _, _, a5, _, _, a8, _, _, a11, _⟩ := raw0_fields
  obtain ⟨hPos, hGe, _⟩ := st2_ready
  obtain ⟨c', hStep, hZero, _, hDisp⟩ := vault_concrete_wd_step 1 invSt2 hPos hGe (Or.inr raw2_gate)
  exact ⟨t7, t23, c', h7, h23, armW_trigger h7, raw0_closed, raw1_closed, a5, a8, a11, raw1_fields.2.2.2.2,
    raw2_fields.2.2.2.2.2.2.2.1, raw2_gate, AbstractVaultInvExitOpenHdr.post_dispatch_inputs.2.2.2.2, hStep, hDisp,
    hZero⟩

/-- **The exit execution**: an infinite `1`-just execution of the concrete LTS from the gate-closed
    inventory state in which the user fires Op 7, the reducing fill and the compiled Op 3 (the honest
    strategy under `NeedsUnwind`), followed by clock ticks. -/
theorem vault_inventory_exit_trace :
    ∃ tr act, VanGlabbeekJust (VaultConcLts 2000000 1) (fun a => a.actor = 1) 1 tr act ∧
      tr 0 = invSt0 ∧ tr 1 = invSt1 ∧ tr 2 = invSt2 ∧ act 0 = mkVaultAct 1 .requestAmmExit ∧
      act 1 = mkVaultAct 1 .tradeWithMatcher ∧ act 2 = mkVaultAct 1 .withdrawPending ∧
      (absOfConc (tr 3).raw).userPending = 0 := by
  obtain ⟨t7, h7⟩ := arm_exists
  obtain ⟨t23, h23⟩ := fill_exists
  obtain ⟨a1, _, _, _, a5, a6, _, a8, _⟩ := raw0_fields
  obtain ⟨b1, b5, b6, b8, _⟩ := raw1_fields
  obtain ⟨hPos, hGe, hRoom⟩ := st2_ready
  obtain ⟨tr, act, hJ, h0, hA0, hZ⟩ :=
    vault_concrete_just_trace_of_ready 1 invSt2 hPos hGe (Or.inr raw2_gate) hRoom
  have hNo0 : ¬ ((absOfConc raw0).userPending = 0 ∨ (absOfConc raw0).totalIm = 0 ∨
      (absOfConc raw0).slot < (absOfConc raw0).unlockSlot) := by
    rw [a1, a5, a6, a8]
    decide
  have hNo1 : ¬ ((absOfConc raw1).userPending = 0 ∨ (absOfConc raw1).totalIm = 0 ∨
      (absOfConc raw1).slot < (absOfConc raw1).unlockSlot) := by
    rw [b1, b5, b6, b8]
    decide
  have s1 : (VaultConcLts 2000000 1).step invSt1 (mkVaultAct 1 .tradeWithMatcher) (tr 0) :=
    h0 ▸ VaultConcStep.unwind t23 (fun _ => raw_needs.2) h23
  have hJ1 := just_prepend s1 (amm_step_responds (c := invSt1) (Or.inr rfl) hNo1) hJ
  have s0 : (VaultConcLts 2000000 1).step invSt0 (mkVaultAct 1 .requestAmmExit) invSt1 :=
    VaultConcStep.arm t7 (fun _ => raw_needs.1) h7
  have hJ0 := just_prepend (tr := fun t => match t with | 0 => invSt1 | k + 1 => tr k) s0
    (amm_step_responds (c := invSt0) (Or.inl rfl) hNo0) hJ1
  exact ⟨_, _, hJ0, rfl, rfl, h0, rfl, rfl, hA0, hZ⟩

/-- **`vault_concrete_bounded_exit` applies to a gate-closed inventory-bearing vault**: on an actual
    `1`-just execution that starts queued against `totalIm = 10000 > 0` with the open-leg gate closed
    (`NeedsUnwind`) and the AMM exit not armed, and still holds `totalIm > 0` when the compiled Op 3
    runs, the user's pending shares reach `0` within `exitBound`. No hypothesis is left: the execution,
    its states and its steps are all exhibited. -/
theorem vault_inventory_bounded_exit :
    ∃ tr act, VanGlabbeekJust (VaultConcLts 2000000 1) (fun a => a.actor = 1) 1 tr act ∧
      tr 0 = invSt0 ∧ (absOfConc (tr 0).raw).userPending = 960000 ∧ (absOfConc (tr 0).raw).totalIm = 10000 ∧
      (absOfConc (tr 0).raw).armed = false ∧ NeedsUnwind (absOfConc (tr 0).raw) ∧
      act 0 = mkVaultAct 1 .requestAmmExit ∧
      act 1 = mkVaultAct 1 .tradeWithMatcher ∧ act 2 = mkVaultAct 1 .withdrawPending ∧
      (absOfConc (tr 1).raw).armed = true ∧ (absOfConc (tr 2).raw).totalIm = 5000 ∧
      (absOfConc (tr 3).raw).userPending = 0 ∧
      ∃ k, k ≤ exitBound 1 2000000 (vaultMu (absOfConc (tr 0).raw)) (vaultKappa (absOfConc (tr 0).raw)) ∧
        ((tr k).raw.svm.readU64
          (dataPtr (tr k).raw.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat = 0 := by
  obtain ⟨tr, act, hJ, h0, h1, h2, hA0, hA1, hA2, hZ⟩ := vault_inventory_exit_trace
  obtain ⟨_, _, _, _, a5, _, _, a8, _, _, a11, _⟩ := raw0_fields
  exact ⟨tr, act, hJ, h0, h0 ▸ a5, h0 ▸ a8, h0 ▸ a11, h0 ▸ raw_needs.1, hA0, hA1, hA2, h1 ▸ raw1_fields.2.2.2.2,
    h2 ▸ raw2_fields.2.2.2.2.2.2.2.1, hZ, vault_concrete_bounded_exit tr act hJ⟩

end Percolator.Verify.AbstractVaultInvExitWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultInvExitWitness."
