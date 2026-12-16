import Percolator.Verify.AbstractVaultSovereignTrace
import Percolator.Verify.AbstractVaultOpenDelayedFinal

/-!
Concrete NON-FLAT witness for the PercolatorVault #191 Sovereign Exit framework (Issue #195).
`vaultOpenConc : VaultConcState 5000` is the slot-100 open-leg fixture as ONE `SvmState`:
`totalIm = 1 > 0` with an active long leg, and the user queued (`userPending = 1`, matured).
- `vault_nonflat_exit_pays`: the real compiled `PercolatorVault.dispatch` Op 3 (open-leg path, linked
  Core Op 7 payment) steps the LTS from `totalIm > 0`, clears the queue and pays the owner one token.
- `vault_nonflat_bounded_exit_applies`: `vault_concrete_bounded_exit` applies to an actual `1`-just
  execution that starts at `vaultOpenConc`, so the theorem is not vacuous for active inventory.
The AMM context is read from `svm` at `openAmmCtx` (`vaultOpen_amm`): account 12 of the Op 3 input,
the serialized matcher-owned AMM context, whose `exitRequestSlot` word is `0`.
Scope: in this state the 5x IM exit gate is open, so no AMM exit is needed (the compiled Op 7 trigger
would reject). The gate-closed route (compiled Op 7 arming step, compiled reducing `TradeWithMatcher`
fill, then the compiled Op 3 with `totalIm > 0`) is exhibited on a separate fixture in
`AbstractVaultInvExitWitness`, where the `VaultConcInv` obligations are discharged by compiled runs.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultSovereignOpenWitness

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractJustMustExit
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultOpenDelayedFixture Percolator.Verify.AbstractVaultOpenDelayedFinal
open Percolator.Verify.AbstractVaultSovereignModel Percolator.Verify.AbstractVaultSovereignOpenDispatch
open Percolator.Verify.AbstractVaultSovereignConcState Percolator.Verify.AbstractVaultSovereignConcTx
open Percolator.Verify.AbstractVaultSovereignExit Percolator.Verify.AbstractVaultSovereignTrace

/-- The AMM context account of the witness `svm`: account 12 of the 14-account Op 3 input (the
    matcher-owned `AmmOff.size` account read by the open-leg exit gate). -/
def openAmmCtx : AccountView := Percolator.Verify.AbstractVaultOpenDelayedData.witnessAcc 12

/-- The unified non-flat state: the slot-100 open-leg fixture with a 14-account Op 3 layout. -/
def vaultOpenRaw : VaultConcRaw where
  svm := s0
  extWealth := 0
  ammCtx := openAmmCtx
  wdInput := ACC_MEM_LO
  wdAccs := a
  wdIx := ix
  wdProgId := progId
  wdN := 14
  wdMkts := mkts

/-- Every open-leg Op 3 premise holds at the fixture (fresh active leg, linked Core read facts). -/
theorem vaultOpen_gate : ConcOp3Open vaultOpenRaw := by
  obtain ⟨hdr, lay, nav, shares, safe, payout⟩ := open_delayed_fixture_dispatch_inputs
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, safe, hdr, by decide +kernel, by decide +kernel,
    lay, nav, open_delayed_fixture_fresh, shares, open_delayed_fixture_balances, open_delayed_fixture_payment,
    fun _ => payout ▸ open_delayed_fixture_core_facts⟩

/-- `armed` is read from `svm`: the AMM `exitRequestSlot` word of the witness is `0`, and that word is
    disjoint from every word `absOfConc` reads (`AmmSep`), so an Op 7 commit would only flip `armed`. -/
theorem vaultOpen_amm : vaultOpenRaw.exitReq = 0 ∧ (absOfConc vaultOpenRaw).armed = false ∧
    AmmSep vaultOpenRaw := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [VaultConcRaw.exitReq, VaultConcRaw.exitReqPtr, vaultOpenRaw, openAmmCtx]
    decide +kernel
  · simp only [absOfConc, VaultConcRaw.exitReq, VaultConcRaw.exitReqPtr, vaultOpenRaw, openAmmCtx]
    decide +kernel
  · simp only [VaultConcRaw.exitReqPtr, vaultOpenRaw, openAmmCtx]
    decide +kernel
  · simp only [absReads, VaultConcRaw.exitReqPtr, vaultOpenRaw, openAmmCtx, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    decide +kernel

/-- `ammCtx` binding of `VaultConcBase`: account 12 is disjoint from the 11 Op 3 accounts and is the
    canonical matcher context (key = portfolio `matcherCtx`, matcher-owned, AMM size and magic). -/
theorem vaultOpen_bound : AmmGeom vaultOpenRaw.ammCtx vaultOpenRaw.wdAccs ∧
    AmmCanon vaultOpenRaw.svm vaultOpenRaw.ammCtx vaultOpenRaw.wdAccs := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · simp only [opSpans, vaultOpenRaw, openAmmCtx, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    decide +kernel
  all_goals decide +kernel

/-- `AmmSelf` (AMM size and `MRET` magic) and `AmmOut`: account 12 lies outside the stack, the Op 3
    prefix words and every Core CPI account footprint, so a compiled Op 3 cannot touch it. -/
theorem vaultOpen_frame : AmmSelf vaultOpenRaw.svm vaultOpenRaw.ammCtx ∧
    AmmOut vaultOpenRaw.svm vaultOpenRaw.ammCtx vaultOpenRaw.wdAccs vaultOpenRaw.wdMkts := by
  refine ⟨Or.inr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [wallSpans, vaultOpenRaw, openAmmCtx, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    decide +kernel
  · simp only [Percolator.Verify.AbstractVaultWithdrawFull.vtViewsTrail, vaultOpenRaw, openAmmCtx, List.cons_append,
      List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    decide +kernel

/-- Regression for the audited redirect: shifting `ammCtx` so that `exitReq` reads the AMM's own
    `MRET` magic word (a nonzero "armed" read) violates `AmmSelf`, so no `VaultConcBase` state has it. -/
theorem vaultOpen_shift_rejected : (vaultOpenRaw.svm.readU64 (dataPtr (openAmmCtx - 320) +
    Percolator.OracleAmmMatcher.AmmOff.exitRequestSlot) ≠ 0) ∧ ¬ AmmSelf vaultOpenRaw.svm (openAmmCtx - 320) :=
  ⟨by decide +kernel, fun h => h.elim (fun h => absurd h.1 (by decide +kernel))
    (fun h => absurd h.1 (by decide +kernel))⟩

private theorem openAbs_fields :
    (absOfConc vaultOpenRaw).slot = 100 ∧ (absOfConc vaultOpenRaw).totalShares = 2000 ∧
    (absOfConc vaultOpenRaw).pendingShares = 1 ∧ (absOfConc vaultOpenRaw).userShares = 100 ∧
    (absOfConc vaultOpenRaw).userPending = 1 ∧ (absOfConc vaultOpenRaw).unlockSlot = 90 ∧
    (absOfConc vaultOpenRaw).depositCap = 5000 ∧ (absOfConc vaultOpenRaw).totalIm = 1 := by
  simp only [absOfConc, vaultOpenRaw]
  decide +kernel

/-- The non-flat witness state (`totalIm = 1 > 0`). Its invariant needs no flat bundle. -/
def vaultOpenConc : VaultConcState 5000 :=
  ⟨vaultOpenRaw, by
    obtain ⟨hSl, hTs, hPs, hUs, hUp, hUn, hDc, hIm⟩ := openAbs_fields
    refine inv_of_base ⟨⟨by omega, hDc, by
      rw [hUn]
      decide, fun _ => ⟨by omega, by omega, by omega⟩⟩,
      fun _ h0 => absurd h0 (by omega), vaultOpen_bound.1, vaultOpen_frame.1,
      fun _ => ⟨Or.inr vaultOpen_bound.2, vaultOpen_frame.2⟩⟩
      (fun hN => hN.2.2 vaultOpen_gate) fun hC => absurd hC.2.2 (by omega)⟩

private theorem vaultOpen_ready :
    0 < (absOfConc vaultOpenConc.raw).totalIm ∧ 0 < (absOfConc vaultOpenConc.raw).userPending ∧
    (absOfConc vaultOpenConc.raw).unlockSlot ≤ (absOfConc vaultOpenConc.raw).slot ∧
    (absOfConc vaultOpenConc.raw).slot + 1 < UInt64.size := by
  obtain ⟨hSl, _, _, _, hUp, hUn, _, hIm⟩ := openAbs_fields
  change 0 < (absOfConc vaultOpenRaw).totalIm ∧ 0 < (absOfConc vaultOpenRaw).userPending ∧
    (absOfConc vaultOpenRaw).unlockSlot ≤ (absOfConc vaultOpenRaw).slot ∧
    (absOfConc vaultOpenRaw).slot + 1 < UInt64.size
  rw [hSl, hUp, hUn, hIm]
  decide

/-- **Non-flat exit**: starting with active AMM inventory (`totalIm > 0`) and a matured queued request,
    the compiled Op 3 steps the concrete LTS, clears the user's queue, and moves exactly one token
    from the Core vault balance (`2000 → 1999`) to the owner's token account (`100 → 101`). -/
theorem vault_nonflat_exit_pays :
    0 < (absOfConc vaultOpenConc.raw).totalIm ∧ 0 < (absOfConc vaultOpenConc.raw).userPending ∧
    ∃ c', VaultConcStep 5000 1 vaultOpenConc (mkVaultAct 1 .withdrawPending) c' ∧
      (absOfConc c'.raw).userPending = 0 ∧
      splBalance vaultOpenConc.raw.svm a.destTok = 100 ∧ splBalance c'.raw.svm a.destTok = 101 ∧
      splBalance vaultOpenConc.raw.svm a.dexVault = 2000 ∧ splBalance c'.raw.svm a.dexVault = 1999 := by
  obtain ⟨hIm, hPos, hGe, _⟩ := vaultOpen_ready
  obtain ⟨c', hc', hZero, _, hDisp⟩ := vault_concrete_wd_step 1 vaultOpenConc hPos hGe (Or.inr vaultOpen_gate)
  obtain ⟨v, run, _, _, _, _, _, _, _, _, _, _, _, hDest, hDexV, _⟩ := open_delayed_vault_dispatch_op3_witness
  have hv : v = c'.raw.svm := (SvmStep.ok.inj (run.symm.trans hDisp)).2
  subst hv
  exact ⟨hIm, hPos, c', hc', hZero, by decide +kernel, hDest, by decide +kernel, hDexV⟩

/-- **Non-flat `VanGlabbeekJust` non-vacuity**: an infinite `1`-just execution from `vaultOpenConc`. -/
theorem vault_nonflat_just_trace_exists :
    ∃ tr act, VanGlabbeekJust (VaultConcLts 5000 1) (fun a => a.actor = 1) 1 tr act ∧
      tr 0 = vaultOpenConc ∧ act 0 = mkVaultAct 1 .withdrawPending := by
  obtain ⟨_, hPos, hGe, hRoom⟩ := vaultOpen_ready
  obtain ⟨tr, act, hJ, h0, hA0, _⟩ :=
    vault_concrete_just_trace_of_ready 1 vaultOpenConc hPos hGe (Or.inr vaultOpen_gate) hRoom
  exact ⟨tr, act, hJ, h0, hA0⟩

/-- **`vault_concrete_bounded_exit` applies with `totalIm > 0`**: on an actual `1`-just execution that
    starts at the non-flat `vaultOpenConc`, the user's pending shares reach `0` within `exitBound`. -/
theorem vault_nonflat_bounded_exit_applies :
    ∃ tr act, VanGlabbeekJust (VaultConcLts 5000 1) (fun a => a.actor = 1) 1 tr act ∧
      tr 0 = vaultOpenConc ∧ act 0 = mkVaultAct 1 .withdrawPending ∧ 0 < (absOfConc (tr 0).raw).totalIm ∧
      ∃ k, k ≤ exitBound 1 5000 (vaultMu (absOfConc (tr 0).raw)) (vaultKappa (absOfConc (tr 0).raw)) ∧
        ((tr k).raw.svm.readU64
          (dataPtr (tr k).raw.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat = 0 := by
  obtain ⟨tr, act, hJ, h0, hA0⟩ := vault_nonflat_just_trace_exists
  exact ⟨tr, act, hJ, h0, hA0, h0 ▸ vaultOpen_ready.1, vault_concrete_bounded_exit tr act hJ⟩

end Percolator.Verify.AbstractVaultSovereignOpenWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignOpenWitness."
