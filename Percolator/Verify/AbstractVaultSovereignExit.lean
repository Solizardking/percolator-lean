import Percolator.Verify.AbstractVaultSovereignConcWd

/-!
Concrete `PercolatorVault` #191 LTS over the unified `VaultConcState` (Issue #195), Op 8 blocking,
`ReadySim` / `RefinesRS` / `RefinesRSAt`, and bounded sovereign exit reflected to `SvmState`,
including matured starts with active AMM inventory (`totalIm > 0`).
- `wd` is fully dispatched: the step is the compiled Op 3 on `svm` and nothing else is assumed.
- `arm` (Op 7), `cancel` (Op 8), `dep` (Op 2) and `unwind` (Core `TradeWithMatcher`) carry the
  compiled `dispatch` witnesses of `AbstractVaultSovereignConcTx`.
- `adv` ticks the clock when the user has exited, when the vault is flat, and during the cooldown
  window of a withdrawal queued against open inventory (`slot < unlockSlot`, see the Model header).
- Not covered: clock ticks AFTER maturity while still queued against inventory, and
  inventory-increasing fills. With the open-leg gate closed, progress rests on the Op 7 and
  reducing-fill obligations carried by `VaultConcInv` (assumed in general, and discharged by compiled
  runs for the concrete fixture of `AbstractVaultInvExitWitness`).
-/

namespace Percolator.Verify.AbstractVaultSovereignExit

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.PercolatorVault
open Percolator.OracleAmmMatcher Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractJustMustExit
open Percolator.Verify.AbstractReadySim Percolator.Verify.AbstractEconPotential
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultSovereignModel
open Percolator.Verify.AbstractVaultSovereignMustExit Percolator.Verify.AbstractVaultSovereignConcState
open Percolator.Verify.AbstractVaultSovereignConcTx Percolator.Verify.AbstractVaultSovereignConcWd

inductive VaultConcStep (K u : Nat) :
    VaultConcState K → SealevelAction Nat Nat VaultIx → VaultConcState K → Prop where
  | adv {c : VaultConcState K} {actor : Nat} (hCap : c.raw.svm.slot.toNat + 1 < UInt64.size)
      (hFlat : (absOfConc c.raw).userPending = 0 ∨ (absOfConc c.raw).totalIm = 0 ∨
        (absOfConc c.raw).slot < (absOfConc c.raw).unlockSlot) :
      VaultConcStep K u c (mkVaultAct actor .advanceSlot) ⟨advRaw c.raw, adv_preserves_inv c.inv hCap hFlat⟩
  | wd {c c' : VaultConcState K} :
      0 < (absOfConc c.raw).userPending → (absOfConc c.raw).unlockSlot ≤ (absOfConc c.raw).slot →
      ((absOfConc c.raw).totalIm = 0 ∨ ConcOp3Open c.raw) →
      PercolatorVault.dispatch c.raw.wdInput c.raw.svm = .ok () c'.raw.svm →
      c'.raw = { c.raw with svm := c'.raw.svm } →
      VaultConcStep K u c (mkVaultAct u .withdrawPending) c'
  | dep {c c' : VaultConcState K} {actor amt : Nat} (t : VaultTx) :
      actor ≠ u → DepW c.raw t amt c'.raw → VaultConcStep K u c (mkVaultAct actor (.deposit amt)) c'
  | cancel {c c' : VaultConcState K} {actor : Nat} (t : VaultTx) :
      actor ≠ u → CancelW c.raw t c'.raw → VaultConcStep K u c (mkVaultAct actor .cancelAmmExit) c'
  | idle {c : VaultConcState K} {actor : Nat} :
      actor ≠ u → VaultConcStep K u c (mkVaultAct actor .idle) c
  | arm {c c' : VaultConcState K} {actor : Nat} (t : VaultTx) :
      (actor = u → NeedsUnwind (absOfConc c.raw)) → ArmW c.raw t c'.raw →
      VaultConcStep K u c (mkVaultAct actor .requestAmmExit) c'
  | unwind {c c' : VaultConcState K} {actor : Nat} (t : CoreTradeTx) :
      (actor = u → NeedsUnwind (absOfConc c.raw)) → UnwindW c.raw t c'.raw →
      VaultConcStep K u c (mkVaultAct actor .tradeWithMatcher) c'

def VaultConcLts (K u : Nat) : SealevelLts (VaultConcState K) Nat Nat VaultIx := ⟨VaultConcStep K u⟩

/-- Whenever `totalPendingShares > 0` on the unified state, no dispatched Op 8 can step: the compiled
    handler rejects with `515` on every transaction view of the vault account. -/
theorem vault_conc_op8_blocked {K u : Nat} {c c' : VaultConcState K} {actor : Nat}
    (hPend : 0 < (absOfConc c.raw).pendingShares) :
    ¬ (VaultConcLts K u).step c (mkVaultAct actor .cancelAmmExit) c' := by
  intro hStep
  cases hStep with
  | cancel t _ h => exact absurd (cancelW_zero_pending h) (by omega)

theorem vault_readySim (K u : Nat) :
    ReadySim (VaultConcLts K u) (VaultAbsLts u) (fun a => a.actor = u) (fun c s => s = absOfConc c.raw) where
  fwd := fun c c' _ a hEq hStep => by
    subst hEq
    cases hStep with
    | adv hCap hFlat =>
      exact ⟨_, .mk (VaultAbsStep.adv (ConcOp3Open (advRaw c.raw)) hCap hFlat), (abs_advRaw hCap).symm⟩
    | wd hPos hGe hReady hDisp hRaw =>
      obtain ⟨v, hDispV, _, hStepA, _⟩ := wd_core u c.inv.base hPos hGe hReady
      rw [hDisp] at hDispV
      cases hDispV
      exact ⟨_, .mk hStepA, congrArg absOfConc hRaw.symm⟩
    | dep t hNe h =>
      exact ⟨_, .mk (VaultAbsStep.dep _ _ (ConcOp3Open c'.raw) hNe h.amtPos h.cap), h.frame.symm⟩
    | cancel t hNe h =>
      refine ⟨_, .mk (VaultAbsStep.cancel (decide (t.post.readU64 (dataPtr t.ammCtx + AmmOff.exitRequestSlot) ≠ 0))
        (ConcOp3Open (commitAmm c.raw t)) hNe (cancelW_zero_pending h)), ?_⟩
      rw [h.commit]
      exact (abs_commitAmm h.amm.sep t).symm
    | idle hNe => exact ⟨_, .mk (VaultAbsStep.idle hNe), rfl⟩
    | arm t hN h =>
      have hA : (absOfConc c.raw).armed = false := by
        change decide (c.raw.exitReq ≠ 0) = false
        rw [h.unarmed]
        rfl
      refine ⟨_, .mk (VaultAbsStep.arm (ConcOp3Open (commitAmm c.raw t)) hA (armW_pending_pos h) hN), ?_⟩
      rw [h.commit, abs_commitAmm h.amm.sep, decide_eq_true h.armedPost]
    | unwind t hN h =>
      exact ⟨_, .mk (VaultAbsStep.unwind _ _ (ConcOp3Open c'.raw) (decide_eq_true h.armed) (unwindW_reduces h) hN),
        h.frame.symm⟩
  bwd_enabled := fun c _ _ hEq hAct ⟨_, hStep⟩ => by
    subst hEq
    cases hStep with
    | adv g hCap hFlat => exact ⟨_, VaultConcStep.adv hCap hFlat⟩
    | wd _ _ _ _ _ _ hPos hGe _ _ _ _ hGate =>
      obtain ⟨v, hDisp, hZero, hStepA, hFr⟩ := wd_core u c.inv.base hPos hGe hGate
      exact ⟨⟨{ c.raw with svm := v }, wd_post_inv c.inv.base hPos hFr hZero hStepA⟩,
        VaultConcStep.wd hPos hGe hGate hDisp rfl⟩
    | dep _ _ _ hNe => exact absurd hAct hNe
    | cancel _ _ hNe => exact absurd hAct hNe
    | idle hNe => exact absurd hAct hNe
    | arm g hA _ hNeed =>
      obtain ⟨t, c', hW, hInv'⟩ := c.inv.armReady (hNeed hAct) hA
      exact ⟨⟨c', hInv'⟩, VaultConcStep.arm t (fun _ => hNeed hAct) hW⟩
    | unwind _ _ g hA _ hNeed =>
      obtain ⟨t, c', hW, hInv'⟩ := c.inv.unwindReady (hNeed hAct) hA
      exact ⟨⟨c', hInv'⟩, VaultConcStep.unwind t (fun _ => hNeed hAct) hW⟩

theorem vault_refinesRS (K u : Nat) :
    RefinesRS (VaultConcLts K u) (VaultAbsLts u) (fun a => a.actor = u) (fun _ => True) (VaultAbsInv K) :=
  ⟨fun c s => s = absOfConc c.raw, vault_readySim K u, fun c _ => ⟨absOfConc c.raw, c.inv.base.1, rfl⟩⟩

theorem vault_refinesRSAt {K u : Nat} (c₀ : VaultConcState K) :
    RefinesRSAt (VaultConcLts K u) (VaultAbsLts u) (fun a => a.actor = u) c₀ (absOfConc c₀.raw) :=
  ⟨fun c s => s = absOfConc c.raw, vault_readySim K u, fun _ hc => ⟨absOfConc c₀.raw, rfl, hc ▸ rfl⟩⟩

theorem vault_concrete_mustExit (K u : Nat) (c : VaultConcState K) :
    MustExit (VaultConcLts K u) u (fun st => vaultMu (absOfConc st.raw))
      (fun st => vaultKappa (absOfConc st.raw)) (fun st => vaultHonestAct u (absOfConc st.raw))
      (fun st =>
        (st.raw.svm.readU64 (dataPtr st.raw.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat = 0) c :=
  readySim_reflects_mustExit (vault_readySim K u) (fun _ => rfl) (fun _ _ _ h1 h2 => h1.trans h2.symm)
    (vault_pending_mustExit u K (absOfConc c.raw) c.inv.base.1)

/-- Bounded sovereign exit on the unified concrete state, from every `VaultConcState` start, flat or
    with `totalIm > 0`: under `J`-justness the user's `pendingWithdrawShares` word in `svm` reaches `0`
    within `exitBound`. Scope: starts may be queued against inventory before maturity (the clock ticks
    through the cooldown window), but traces never tick the clock after maturity while still queued. -/
theorem vault_concrete_bounded_exit {K u J : Nat} (tr : Nat → VaultConcState K)
    (act : Nat → SealevelAction Nat Nat VaultIx)
    (hJust : VanGlabbeekJust (VaultConcLts K u) (fun a => a.actor = u) J tr act) :
    ∃ k, k ≤ exitBound J K (vaultMu (absOfConc (tr 0).raw)) (vaultKappa (absOfConc (tr 0).raw)) ∧
      ((tr k).raw.svm.readU64 (dataPtr (tr k).raw.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat = 0 :=
  readySim_reflects_just_liveness (vault_readySim K u) (fun _ => rfl) (fun _ _ _ h1 h2 => h1.trans h2.symm)
    (fun _ _ _ hI hS => vaultAbsInv_pres _ _ _ hI hS) (fun s hI => hI.2.1 ▸ Nat.sub_le s.depositCap s.vaultNav)
    (vault_pending_mustExit u K) tr act hJust (tr 0).inv.base.1

/-- A dispatched withdrawal credits the owner's SPL balance with exactly the tokens debited from the
    Core vault `custody` balance (both read from the compiled post-state), and never lowers wealth. -/
theorem vault_concrete_wd_credits {K u : Nat} {c c' : VaultConcState K}
    (hStep : (VaultConcLts K u).step c (mkVaultAct u .withdrawPending) c') :
    ((absOfConc c'.raw).coalitionWealth - (absOfConc c.raw).coalitionWealth) +
        (((absOfConc c'.raw).custody : Int) - ((absOfConc c.raw).custody : Int)) = 0 ∧
      (absOfConc c.raw).coalitionWealth ≤ (absOfConc c'.raw).coalitionWealth := by
  obtain ⟨sa', hA, hR⟩ := (vault_readySim K u).fwd c c' _ _ rfl hStep
  subst hR
  cases hA with
  | mk hS => exact vault_wd_credits_wealth hS

/-- Custody no-arbitrage along any concrete trace prefix (wealth is credited on every payout). -/
theorem vault_concrete_no_arbitrage {K u : Nat} {c c' : VaultConcState K}
    {a : SealevelAction Nat Nat VaultIx} (hStep : (VaultConcLts K u).step c a c') :
    NoArbitrageStep (fun st : VaultConcState K => (absOfConc st.raw).coalitionWealth)
      (fun st => ((absOfConc st.raw).custody : Int)) c c' := by
  obtain ⟨sa', hA, hR⟩ := (vault_readySim K u).fwd c c' _ _ rfl hStep
  subst hR
  cases hA with
  | mk hS => exact vault_econ_no_arbitrage _ _ _ hS

end Percolator.Verify.AbstractVaultSovereignExit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignExit."
