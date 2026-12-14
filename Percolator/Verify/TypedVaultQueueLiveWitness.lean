import Percolator.Verify.TypedVaultQueueLiveWdExec
import Percolator.Verify.TypedVaultQueueLiveAmmWitness
import LeanSVM.Verify.Hygiene

/-!
# Concrete Compiled Non-Vacuity Witnesses for Live-AMM Vault Queue (Issue #152, P1 #1/#2)

Executes genuine compiled `.ok` transactions end-to-end (ZERO `invalidInstructionData`, ZERO
arithmetic-only shortcuts):
1. **`compiled_vault_live_queue_witness`** — Full unbroken compiled sequence on `wChain0 → c1 → c2a → c2 → c3`
   plus LP deposit `vDepDispatch_ok` (`vChain0 → vChainDep`):
   - `VaultShareLedgerInv` on `wChain0` (`totalShares = 2002 = 1002 live + 1000 dead`),
   - Real `.ok` LP Op 2 (`DepositVault`) under `calleeLinkedProgramCpiHandler` (`totalShares: 1502 → 3004`,
     `2000 ≤ vaultCapNav`),
   - Phase 1: Real `.ok` LP A Op 5 (`RequestWithdrawVault`, `req = 500`, `delay = 10 > 0`,
     `exitCap = 249 > 0`) on `wChain0 → c1`,
   - Phase 2a: Real `.ok` `Core.dispatch` Op 5 (`InitPortfolio`, `coreDispatchNonOwner` with `hNoLpMatcherFill`)
     on `c1 → c2a`,
   - Phase 2b: Monotonic `slotTick` (`slot: 10 → 20 ≥ unlockSlot = 20`) on `c2a → c2`,
   - Phase 3: Real `.ok` delayed LP A Op 3 (`WithdrawVault`, `burn = 500`, `delay = 10 > 0`) under
     `calleeLinkedProgramCpiHandler` on `c2 → c3`, instantiating `compiled_lp_a_end_to_end_queued_payout`,
     proving `0 < exitCap ≤ vaultCapNav c2 vPflKey - vaultCapNav c3 vPflKey`, and proving that the same
     withdrawal CANNOT succeed under `rejectCpiHandler` (genuinely executes Core Op 7 CPI).
2. **`compiled_vault_live_amm_trade_witness_reexport`** — Re-exported from `TypedVaultQueueLiveAmmWitness`:
   real `.ok` live-AMM trade (`CompiledVaultLiveQueueStep.coreOracleAmmFill`) executing full
   `Core.dispatch` Op 23 + `oracleAmmCpiHandler` + `handleOracleAmmQuote` on `sampleDbAmm → c'`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueLiveWitness

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedQueueNiMath Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiReadback Percolator.Verify.TypedVaultQueueNiFixture
open Percolator.Verify.TypedVaultQueueNiDepExec Percolator.Verify.TypedVaultQueueNiDepCommit
open Percolator.Verify.TypedVaultQueueLiveMath Percolator.Verify.TypedVaultQueueLiveStep
open Percolator.Verify.TypedVaultQueueLiveStepProof Percolator.Verify.TypedVaultQueueLiveTrace
open Percolator.Verify.TypedVaultQueueStory Percolator.Verify.TypedVaultQueueLiveCfg
open Percolator.Verify.TypedVaultQueueLiveWitnessFixture Percolator.Verify.TypedVaultQueueLiveWdExec
open Percolator.Verify.TypedVaultQueueNiCommit

private theorem serializeTxWithCpi_congr {c1 c2 : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (hSl : c1.slot = c2.slot) (hTs : c1.unixTimestamp = c2.unixTimestamp)
    (hEs : c1.epochStartTimestamp = c2.epochStartTimestamp) (hEp : c1.epoch = c2.epoch)
    (hLs : c1.leaderScheduleEpoch = c2.leaderScheduleEpoch) (hRt : c1.rent = c2.rent)
    (hEq : ∀ m ∈ metas, c1.accts m.key = c2.accts m.key) :
    serializeTxWithCpi c1 metas sg ix progId hCpi = serializeTxWithCpi c2 metas sg ix progId hCpi := by
  have hS := (serializeTx_congr_eq (progId := progId) (ix := ix) (sg := sg)
    hSl hTs hEs hEp hLs hRt hEq).1
  unfold serializeTxWithCpi
  rw [hS]

private theorem serializeTxWithLinkedCpi_congr {c1 c2 : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler}
    {linked : List (List UInt8)} (hSl : c1.slot = c2.slot)
    (hTs : c1.unixTimestamp = c2.unixTimestamp)
    (hEs : c1.epochStartTimestamp = c2.epochStartTimestamp) (hEp : c1.epoch = c2.epoch)
    (hLs : c1.leaderScheduleEpoch = c2.leaderScheduleEpoch) (hRt : c1.rent = c2.rent)
    (hEq : ∀ m ∈ metas, c1.accts m.key = c2.accts m.key) :
    serializeTxWithLinkedCpi c1 metas sg ix progId hCpi linked =
      serializeTxWithLinkedCpi c2 metas sg ix progId hCpi linked := by
  have hS := serializeTxWithCpi_congr (progId := progId) (ix := ix) (sg := sg) (hCpi := hCpi)
    hSl hTs hEs hEp hLs hRt hEq
  unfold serializeTxWithLinkedCpi
  rw [hS]

/-- **End-to-End Compiled Queued-Withdrawal Witness (`compiled_vault_live_queue_witness`):**
Executes real `.ok` compiled steps across the entire lifecycle:
- `VaultShareLedgerInv` holds on `wChain0` (`totalShares = 2002 = 1002 live + 1000 dead`),
- LP Op 2 `DepositVault` under `calleeLinkedProgramCpiHandler` (`vDepDispatch_ok`, `1502 → 3004` shares),
- LP A Op 5 `RequestWithdrawVault` (`req = 500`, `delay = 10 > 0`, `exitCap = 249 > 0`, `wChain0 → c1`),
- Real `.ok` `Core.dispatch` Op 5 `InitPortfolio` (`coreDispatchNonOwner`, `c1 → c2a`),
- `slotTick` (`slot: 10 → 20 ≥ unlockSlot`, `c2a → c2`),
- Real `.ok` delayed LP A Op 3 `WithdrawVault` (`burn = 500`, `delay = 10 > 0`) under
  `calleeLinkedProgramCpiHandler` (`c2 → c3`), instantiating `compiled_lp_a_end_to_end_queued_payout`
  with `0 < exitCap ≤ payout` and proving `rejectCpiHandler` rejects the withdrawal. -/
theorem compiled_vault_live_queue_witness :
    VaultShareLedgerInv vVaultProg vVaultKey wRecKeys DEAD_PV_SHARES.toNat wChain0 ∧
    ∃ (postDep postReq postCore postWd : SvmState),
      PercolatorVault.dispatch ACC_MEM_LO vDepS0 = .ok () postDep ∧
      vaultTotalShares vChainDep vVaultKey = 3004 ∧
      2000 ≤ vaultCapNav vChainDep vPflKey ∧
      PercolatorVault.dispatch ACC_MEM_LO wReqS0 = .ok () postReq ∧
      let c1 := commitTx wChain0 wReqMetas [wLpAOwn] postReq
      Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c1 wCoreMetas [wTrdOwn] wCoreIx vPercProg defaultCpiHandler) =
        .ok () postCore ∧
      let c2a := executeChainTxnWithCpi c1 vPercProg Core.dispatch wCoreMetas [wTrdOwn]
        wCoreIx defaultCpiHandler
      let c2 : Chain := { c2a with slot := 20 }
      CompiledVaultLiveQueueTrace vVaultLpCfg wLpARec wLpAOwn c1 c2 LossBudget.zero ∧
      PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithLinkedCpi c2 wWdMetas [wLpAOwn] wWdIx vVaultProg vDepCpi
          [pubkeyToBytes vPercProg]) = .ok () postWd ∧
      (∀ postRej, PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithCpi c2 wWdMetas [wLpAOwn] wWdIx vVaultProg rejectCpiHandler) ≠
        .ok () postRej) ∧
      let c3 := commitTx c2 wWdMetas [wLpAOwn] postWd
      VaultLiveBound vVaultLpCfg c3 ∧
      wChain0.slot.toNat ≤ c2.slot.toNat ∧
      0 < 500 * vaultCapNav wChain0 vPflKey / vaultTotalShares wChain0 vVaultKey ∧
      (500 * vaultCapNav wChain0 vPflKey / vaultTotalShares wChain0 vVaultKey) ≤
        vaultCapNav c2 vPflKey - vaultCapNav c3 vPflKey := by
  obtain ⟨postDep, hDepOk, _⟩ := vDepDispatch_ok
  obtain ⟨hShDep, hNavDep, _⟩ := vChainDep_facts
  obtain ⟨postReq, hReqOk, hC1V, hC1R⟩ := wReqDispatch_ok
  obtain ⟨postCore, hCoreOk0⟩ := wCoreDispatch_ok
  obtain ⟨postWd, hWdOkFlat⟩ := wWdDispatch_flat_ok
  let c1 := commitTx wChain0 wReqMetas [wLpAOwn] postReq
  have hC1RO : ∀ k, k ≠ vVaultKey → k ≠ wLpARec → c1.accts k = wChain0.accts k := fun k h1 h2 =>
    TypedWithdrawQueueNiAgave.receipt_readOnly_frame wChain0 wReqMetas [wLpAOwn] postReq
      (fun m hm hWr hEq => by
        subst hEq
        simp only [wReqMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
        · cases hWr
        · cases hWr
        · cases hWr)
  have hCoreEq : ∀ m ∈ wCoreMetas, c1.accts m.key = wChain0.accts m.key := by
    intro m hm
    simp only [wCoreMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact hC1RO _ (by decide) (by decide)
    · exact hC1RO _ (by decide) (by decide)
    · exact hC1RO _ (by decide) (by decide)
  have hCoreSer : serializeTxWithCpi c1 wCoreMetas [wTrdOwn] wCoreIx vPercProg defaultCpiHandler =
      wCoreS0 :=
    serializeTxWithCpi_congr rfl rfl rfl rfl rfl rfl hCoreEq
  have hCoreOk : Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c1 wCoreMetas [wTrdOwn] wCoreIx vPercProg defaultCpiHandler) =
      .ok () postCore := hCoreSer.symm ▸ hCoreOk0
  let c2a := executeChainTxnWithCpi c1 vPercProg Core.dispatch wCoreMetas [wTrdOwn]
    wCoreIx defaultCpiHandler
  let c2 : Chain := { c2a with slot := 20 }
  have hC2aRO : ∀ k, k ≠ wTrdPfl → c2a.accts k = c1.accts k := fun k hNe =>
    TypedQueueNiMath.executeChainTxnWithCpi_readOnly_eq c1 vPercProg Core.dispatch wCoreMetas
      [wTrdOwn] wCoreIx defaultCpiHandler (fun m hm hWr hEq => by
        subst hEq
        simp only [wCoreMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · cases hWr
        · exact hNe rfl
        · cases hWr)
  have hLoss0 : vaultCapNav c1 vPflKey - vaultCapNav c2a vPflKey = 0 := by
    have hPflEq : c2a.accts vPflKey = c1.accts vPflKey := hC2aRO _ (by decide)
    unfold vaultCapNav Chain.acctOrEmpty
    rw [hPflEq]
    exact Nat.sub_self _
  have hStepCore : CompiledVaultLiveQueueStep vVaultLpCfg wLpARec wLpAOwn c1 c2a 0 := by
    rw [← hLoss0]
    exact .coreDispatchNonOwner wCoreMetas [wTrdOwn] wCoreIx defaultCpiHandler
      ((serializeTx_congr_eq (c1 := wChain0) (c2 := c1) (progId := vPercProg) rfl rfl rfl rfl rfl rfl
        (fun m hm => (hCoreEq m hm).symm)).2 wCoreBounds0)
      (defaultCpiHandler_satisfies_cpiPolicyAgave vPercProg)
      (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation vPercProg)
      (Or.inl (by decide)) (fun _ => by decide +kernel)
      (fun m hm hWr => by
        simp only [wCoreMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · cases hWr
        · decide
        · cases hWr)
      (fun m hm hWr => by
        simp only [wCoreMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · cases hWr
        · decide
        · cases hWr)
  have hStepTick : CompiledVaultLiveQueueStep vVaultLpCfg wLpARec wLpAOwn c2a c2 0 :=
    .slotTick (by
      have hSl : c2a.slot = 10 :=
        executeChainTxnWithCpi_slot_eq c1 vPercProg Core.dispatch wCoreMetas [wTrdOwn] wCoreIx
          defaultCpiHandler
      change c2a.slot.toNat ≤ (20 : UInt64).toNat
      rw [hSl]
      decide) rfl
  have hTrace : CompiledVaultLiveQueueTrace vVaultLpCfg wLpARec wLpAOwn c1 c2 LossBudget.zero :=
    ((CompiledVaultLiveQueueTrace.refl c1).snocZero hStepCore).snocZero hStepTick
  have hFlatOther (k : Pubkey) (h1 : k ≠ vVaultKey) (h2 : k ≠ wLpARec) :
      wChain2Flat.accts k = wChain0.accts k := by
    change wAcctsAfterReq.find? (fun a => a.key == k) = wAccts.find? (fun a => a.key == k)
    simp only [wAcctsAfterReq, List.cons_append, List.nil_append]
    rw [List.find?_cons_of_neg (by simp [wAcct, beq_iff_eq, h1.symm]),
        List.find?_cons_of_neg (by simp [wAcct, beq_iff_eq, h2.symm])]
  have hWdEq : ∀ m ∈ wWdMetas, c2.accts m.key = wChain2Flat.accts m.key := by
    intro m hm
    change c2a.accts m.key = wChain2Flat.accts m.key
    by_cases hv : m.key = vVaultKey
    · rw [hv]
      exact (hC2aRO _ (by decide)).trans hC1V
    · by_cases hr : m.key = wLpARec
      · rw [hr]
        exact (hC2aRO _ (by decide)).trans hC1R
      · have hNt : m.key ≠ wTrdPfl := by
          simp only [wWdMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals decide
        exact ((hC2aRO _ hNt).trans (hC1RO _ hv hr)).trans (hFlatOther _ hv hr).symm
  have hC2aEq : c2a = commitTx c1 wCoreMetas [wTrdOwn] postCore := by
    unfold c2a executeChainTxnWithCpi
    dsimp only
    rw [hCoreOk]
  have hTs : c2.unixTimestamp = wChain2Flat.unixTimestamp := by
    change c2a.unixTimestamp = 0
    rw [hC2aEq]
    rfl
  have hEs : c2.epochStartTimestamp = wChain2Flat.epochStartTimestamp := by
    change c2a.epochStartTimestamp = 0
    rw [hC2aEq]
    rfl
  have hEp : c2.epoch = wChain2Flat.epoch := by
    change c2a.epoch = 0
    rw [hC2aEq]
    rfl
  have hLs : c2.leaderScheduleEpoch = wChain2Flat.leaderScheduleEpoch := by
    change c2a.leaderScheduleEpoch = 0
    rw [hC2aEq]
    rfl
  have hRt : c2.rent = wChain2Flat.rent := by
    change c2a.rent = wChain2Flat.rent
    rw [hC2aEq]
    rfl
  have hWdSer : serializeTxWithLinkedCpi c2 wWdMetas [wLpAOwn] wWdIx vVaultProg vDepCpi
      [pubkeyToBytes vPercProg] = wWdS0Flat :=
    serializeTxWithLinkedCpi_congr rfl hTs hEs hEp hLs hRt hWdEq
  have hWdOk : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c2 wWdMetas [wLpAOwn] wWdIx vVaultProg vDepCpi
        [pubkeyToBytes vPercProg]) = .ok () postWd := hWdSer.symm ▸ hWdOkFlat
  have hDelay2 : 0 < (byteArrayReadU64 (c2.acctOrEmpty vVaultKey).data
      PvOff.withdrawDelaySlots.toNat).toNat := by
    unfold Chain.acctOrEmpty
    rw [hWdEq ⟨vVaultKey, true⟩ (by decide)]
    decide +kernel
  have hWdBnds : AgaveTxBounds c2 wWdMetas [wLpAOwn] wWdIx :=
    (serializeTx_congr_eq (c1 := wChain2Flat) (c2 := c2) (progId := vVaultProg) rfl hTs.symm hEs.symm
      hEp.symm hLs.symm hRt.symm (fun m hm => (hWdEq m hm).symm)).2 wWdBoundsFlat
  obtain ⟨hLive3, hSl02, _, _, hZero⟩ :=
    compiled_lp_a_end_to_end_queued_payout wLiveBound0 wProtRec0 wReqBounds (by decide)
      (by decide) rfl rfl hReqOk hTrace hWdBnds (by decide) (by decide)
      (fun m0 hm => by
        simp only [wWdMetas, List.head?_cons, Option.some.injEq] at hm
        exact hm ▸ rfl)
      ⟨⟨wLpARec, true⟩, rfl, rfl⟩ hDelay2 hWdOk
  have hWdRejSer : serializeTxWithCpi c2 wWdMetas [wLpAOwn] wWdIx vVaultProg rejectCpiHandler =
      wWdS0Rej :=
    serializeTxWithCpi_congr rfl hTs hEs hEp hLs hRt hWdEq
  have hWdRej : ∀ postRej, PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c2 wWdMetas [wLpAOwn] wWdIx vVaultProg rejectCpiHandler) ≠
      .ok () postRej := hWdRejSer.symm ▸ wWdDispatch_reject_err
  have hCapPos : 0 < 500 * vaultCapNav wChain0 vPflKey / vaultTotalShares wChain0 vVaultKey := by
    have hNav : vaultCapNav wChain0 vPflKey = 1000 := by
      unfold vaultCapNav Chain.acctOrEmpty
      rw [wLookupPfl]
      decide +kernel
    have hSh : vaultTotalShares wChain0 vVaultKey = 2002 := by
      unfold vaultTotalShares Chain.acctOrEmpty
      rw [wLookupVault]
      decide +kernel
    rw [hNav, hSh]
    decide
  have hCapBound : (500 * vaultCapNav wChain0 vPflKey / vaultTotalShares wChain0 vVaultKey) ≤
      vaultCapNav c2 vPflKey - vaultCapNav (commitTx c2 wWdMetas [wLpAOwn] postWd) vPflKey := by
    have hZ := hZero rfl (by decide +kernel)
    have h500 : (byteArrayReadU64 wReqIx 1).toNat = 500 := by decide +kernel
    have hKp : vVaultLpCfg.lpPflKey = vPflKey := rfl
    have hKv : vVaultLpCfg.vaultKey = vVaultKey := rfl
    rw [h500, hKp, hKv] at hZ
    exact hZ
  exact ⟨wLedgerInv0, postDep, postReq, postCore, postWd, hDepOk, hShDep, hNavDep, hReqOk,
    hCoreOk, hTrace, hWdOk, hWdRej, hLive3, hSl02, hCapPos, hCapBound⟩

/-- Re-export of the real compiled live-AMM Core Op 23 + `oracleAmmCpiHandler` trade witness. -/
theorem compiled_vault_live_amm_trade_witness_reexport :
    ∃ (c' : Chain) (post : SvmState) (lossDelta : Nat),
      CompiledVaultLiveQueueStep TypedVaultLpWitnessFixture.sampleVaultLpConfig
        TypedVaultLpWitnessFixture.sampleOtherRecKey TypedVaultLpWitnessFixture.sampleOtherLpOwner
        TypedVaultLpOracleAmmFixture.sampleDbAmm c' lossDelta ∧
      Core.dispatch ACC_MEM_LO TypedVaultLpOracleAmmFixture.ammS0 = .ok () post ∧
      c' = commitTx TypedVaultLpOracleAmmFixture.sampleDbAmm
        TypedVaultLpOracleAmmFixture.ammMetas TypedVaultLpOracleAmmFixture.ammSigners post ∧
      LegitimateTradingLoss TypedVaultLpWitnessFixture.sampleVaultLpConfig
        TypedVaultLpOracleAmmFixture.sampleDbAmm c' :=
  TypedVaultQueueLiveAmmWitness.compiled_vault_live_amm_trade_witness

#print axioms compiled_vault_live_queue_witness
#print axioms compiled_vault_live_amm_trade_witness_reexport

end Percolator.Verify.TypedVaultQueueLiveWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueLiveWitness."
