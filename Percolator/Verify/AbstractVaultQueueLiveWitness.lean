import Percolator.Verify.TypedVaultQueueLiveWdExec
import Percolator.Verify.TypedVaultQueueLiveAmmWitness
import LeanSVM.Verify.Hygiene

/-!
# Concrete Compiled Non-Vacuity Witnesses for Live-AMM Vault Queue (Issue #152)

1. `compiled_vault_live_queue_witness`: unbroken compiled `.ok` sequence on
   `wChain0 -> c1 -> c2a -> c2 -> c3` plus LP deposit `vDepDispatch_ok`, instantiating
   `compiled_lp_a_end_to_end_queued_payout` and proving `rejectCpiHandler` rejects withdrawal.
2. `compiled_vault_live_amm_trade_witness_reexport`: real `.ok` live-AMM Core Op 23 +
   `oracleAmmCpiHandler` trade witness.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultQueueLiveWitness

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedVaultQueueNiCommit
open Percolator.Verify.TypedVaultQueueNiReadback Percolator.Verify.TypedVaultQueueNiFixture
open Percolator.Verify.TypedVaultQueueNiDepExec Percolator.Verify.TypedVaultQueueNiDepCommit
open Percolator.Verify.TypedVaultQueueLiveMath Percolator.Verify.TypedVaultQueueLiveStep
open Percolator.Verify.TypedVaultQueueLiveStepProof Percolator.Verify.TypedVaultQueueLiveTrace
open Percolator.Verify.TypedVaultQueueStory Percolator.Verify.TypedVaultQueueLiveCfg
open Percolator.Verify.TypedVaultQueueLiveWitnessFixture Percolator.Verify.TypedVaultQueueLiveWdExec

private theorem serCpi_congr {c1 c2 : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (hSl : c1.slot = c2.slot) (hTs : c1.unixTimestamp = c2.unixTimestamp)
    (hEs : c1.epochStartTimestamp = c2.epochStartTimestamp) (hEp : c1.epoch = c2.epoch)
    (hLs : c1.leaderScheduleEpoch = c2.leaderScheduleEpoch) (hRt : c1.rent = c2.rent)
    (hEq : ∀ m ∈ metas, c1.accts m.key = c2.accts m.key) :
    serializeTxWithCpi c1 metas sg ix progId hCpi = serializeTxWithCpi c2 metas sg ix progId hCpi := by
  unfold serializeTxWithCpi
  rw [(serializeTx_congr_eq (progId := progId) (ix := ix) (sg := sg) hSl hTs hEs hEp hLs hRt hEq).1]

/-- End-to-end compiled queued-withdrawal witness on `wChain0 -> c1 -> c2a -> c2 -> c3` + LP deposit. -/
theorem compiled_vault_live_queue_witness :
    VaultShareLedgerInv vVaultProg vVaultKey wRecKeys DEAD_PV_SHARES.toNat wChain0 ∧
    ∃ (postDep postReq postCore postWd : SvmState),
      PercolatorVault.dispatch ACC_MEM_LO vDepS0 = .ok () postDep ∧
      vaultTotalShares vChainDep vVaultKey = 3004 ∧ 2000 ≤ vaultCapNav vChainDep vPflKey ∧
      PercolatorVault.dispatch ACC_MEM_LO wReqS0 = .ok () postReq ∧
      let c1 := commitTx wChain0 wReqMetas [wLpAOwn] postReq
      Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c1 wCoreMetas [wTrdOwn] wCoreIx vPercProg defaultCpiHandler) = .ok () postCore ∧
      let c2a := executeChainTxnWithCpi c1 vPercProg Core.dispatch wCoreMetas [wTrdOwn] wCoreIx defaultCpiHandler
      let c2 : Chain := { c2a with slot := 20 }
      CompiledVaultLiveQueueTrace vVaultLpCfg wLpARec wLpAOwn c1 c2 LossBudget.zero ∧
      PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithLinkedCpi c2 wWdMetas [wLpAOwn] wWdIx vVaultProg vDepCpi [pubkeyToBytes vPercProg]) =
        .ok () postWd ∧
      (∀ postRej, PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithCpi c2 wWdMetas [wLpAOwn] wWdIx vVaultProg rejectCpiHandler) ≠ .ok () postRej) ∧
      let c3 := commitTx c2 wWdMetas [wLpAOwn] postWd
      VaultLiveBound vVaultLpCfg c3 ∧ wChain0.slot.toNat ≤ c2.slot.toNat ∧
      0 < 500 * vaultCapNav wChain0 vPflKey / vaultTotalShares wChain0 vVaultKey ∧
      (500 * vaultCapNav wChain0 vPflKey / vaultTotalShares wChain0 vVaultKey) ≤
        vaultCapNav c2 vPflKey - vaultCapNav c3 vPflKey := by
  obtain ⟨postDep, hDepOk, _⟩ := vDepDispatch_ok
  obtain ⟨hShDep, hNavDep, _⟩ := vChainDep_facts
  obtain ⟨postReq, hReqOk, hC1V, hC1R⟩ := wReqDispatch_ok
  obtain ⟨postCore, hCoreOk0⟩ := wCoreDispatch_ok
  obtain ⟨postWd, hWdOkFlat⟩ := wWdDispatch_flat_ok
  let c1 := commitTx wChain0 wReqMetas [wLpAOwn] postReq
  have hC1RO (k : Pubkey) (h1 : k ≠ vVaultKey) (h2 : k ≠ wLpARec) : c1.accts k = wChain0.accts k :=
    TypedWithdrawQueueNiAgave.receipt_readOnly_frame wChain0 wReqMetas [wLpAOwn] postReq fun m hm hWr hEq => by
      subst hEq
      simp only [wReqMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
      all_goals cases hWr
  have hCoreEq : ∀ m ∈ wCoreMetas, c1.accts m.key = wChain0.accts m.key := fun m hm => by
    simp only [wCoreMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    all_goals exact hC1RO _ (by decide) (by decide)
  have hCoreSer : serializeTxWithCpi c1 wCoreMetas [wTrdOwn] wCoreIx vPercProg defaultCpiHandler = wCoreS0 :=
    serCpi_congr rfl rfl rfl rfl rfl rfl hCoreEq
  have hCoreOk : Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c1 wCoreMetas [wTrdOwn] wCoreIx vPercProg defaultCpiHandler) = .ok () postCore :=
    hCoreSer.symm ▸ hCoreOk0
  let c2a := executeChainTxnWithCpi c1 vPercProg Core.dispatch wCoreMetas [wTrdOwn] wCoreIx defaultCpiHandler
  let c2 : Chain := { c2a with slot := 20 }
  have hCoreWr : ∀ m ∈ wCoreMetas, m.isWritable = true → m.key = wTrdPfl := fun m hm hWr => by
    simp only [wCoreMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · cases hWr
    · rfl
    · cases hWr
  have hC2aRO (k : Pubkey) (hNe : k ≠ wTrdPfl) : c2a.accts k = c1.accts k :=
    executeChainTxnWithCpi_readOnly_eq c1 vPercProg Core.dispatch wCoreMetas [wTrdOwn] wCoreIx defaultCpiHandler
      fun m hm hWr hEq => hNe (hEq.symm.trans (hCoreWr m hm hWr))
  have hLoss0 : vaultCapNav c1 vPflKey - vaultCapNav c2a vPflKey = 0 := by
    unfold vaultCapNav Chain.acctOrEmpty
    rw [hC2aRO _ (by decide)]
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
        rw [hCoreWr m hm hWr]
        decide)
      (fun m hm hWr => by
        rw [hCoreWr m hm hWr]
        decide)
  have hTrace : CompiledVaultLiveQueueTrace vVaultLpCfg wLpARec wLpAOwn c1 c2 LossBudget.zero :=
    ((CompiledVaultLiveQueueTrace.refl c1).snocZero hStepCore).snocZero (.slotTick (by
      have hSl : c2a.slot = 10 :=
        executeChainTxnWithCpi_slot_eq c1 vPercProg Core.dispatch wCoreMetas [wTrdOwn] wCoreIx defaultCpiHandler
      change c2a.slot.toNat ≤ (20 : UInt64).toNat
      rw [hSl]
      decide) rfl)
  have hWdEq : ∀ m ∈ wWdMetas, c2.accts m.key = wChain2Flat.accts m.key := fun m hm => by
    change c2a.accts m.key = wChain2Flat.accts m.key
    by_cases hv : m.key = vVaultKey
    · exact hv ▸ (hC2aRO _ (by decide)).trans hC1V
    by_cases hr : m.key = wLpARec
    · exact hr ▸ (hC2aRO _ (by decide)).trans hC1R
    have hNt : m.key ≠ wTrdPfl := by
      simp only [wWdMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide
    have hFO : wChain2Flat.accts m.key = wChain0.accts m.key := by
      change wAcctsAfterReq.find? (fun a => a.key == m.key) = wAccts.find? (fun a => a.key == m.key)
      simp only [wAcctsAfterReq, List.cons_append, List.nil_append]
      rw [List.find?_cons_of_neg (by simp [wAcct, beq_iff_eq, Ne.symm hv]),
          List.find?_cons_of_neg (by simp [wAcct, beq_iff_eq, Ne.symm hr])]
    exact ((hC2aRO _ hNt).trans (hC1RO _ hv hr)).trans hFO.symm
  have hMeta : c2.unixTimestamp = wChain2Flat.unixTimestamp ∧
      c2.epochStartTimestamp = wChain2Flat.epochStartTimestamp ∧ c2.epoch = wChain2Flat.epoch ∧
      c2.leaderScheduleEpoch = wChain2Flat.leaderScheduleEpoch ∧ c2.rent = wChain2Flat.rent := by
    change c2a.unixTimestamp = 0 ∧ c2a.epochStartTimestamp = 0 ∧ c2a.epoch = 0 ∧
      c2a.leaderScheduleEpoch = 0 ∧ c2a.rent = wChain2Flat.rent
    rw [show c2a = commitTx c1 wCoreMetas [wTrdOwn] postCore by
      unfold c2a executeChainTxnWithCpi
      dsimp only
      rw [hCoreOk]]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hWdSer : serializeTxWithLinkedCpi c2 wWdMetas [wLpAOwn] wWdIx vVaultProg vDepCpi
      [pubkeyToBytes vPercProg] = wWdS0Flat := by
    have hS : serializeTxWithCpi c2 wWdMetas [wLpAOwn] wWdIx vVaultProg vDepCpi =
        serializeTxWithCpi wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg vDepCpi :=
      serCpi_congr rfl hMeta.1 hMeta.2.1 hMeta.2.2.1 hMeta.2.2.2.1 hMeta.2.2.2.2 hWdEq
    unfold wWdS0Flat serializeTxWithLinkedCpi
    rw [hS]
  have hWdOk : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c2 wWdMetas [wLpAOwn] wWdIx
      vVaultProg vDepCpi [pubkeyToBytes vPercProg]) = .ok () postWd := hWdSer.symm ▸ hWdOkFlat
  have hDelay2 : 0 < (byteArrayReadU64 (c2.acctOrEmpty vVaultKey).data PvOff.withdrawDelaySlots.toNat).toNat := by
    unfold Chain.acctOrEmpty
    rw [hWdEq ⟨vVaultKey, true⟩ (by decide)]
    decide +kernel
  obtain ⟨hLive3, hSl02, _, _, hZero⟩ := compiled_lp_a_end_to_end_queued_payout wLiveBound0 wProtRec0
    wReqBounds (by decide) (by decide) rfl rfl hReqOk hTrace
    ((serializeTx_congr_eq (c1 := wChain2Flat) (c2 := c2) (progId := vVaultProg) rfl hMeta.1.symm
      hMeta.2.1.symm hMeta.2.2.1.symm hMeta.2.2.2.1.symm hMeta.2.2.2.2.symm
      (fun m hm => (hWdEq m hm).symm)).2 wWdBoundsFlat) (by decide) (by decide)
    (fun m0 hm => by
      simp only [wWdMetas, List.head?_cons, Option.some.injEq] at hm
      exact hm ▸ rfl) ⟨⟨wLpARec, true⟩, rfl, rfl⟩ hDelay2 hWdOk
  have hWdRejSer : serializeTxWithCpi c2 wWdMetas [wLpAOwn] wWdIx vVaultProg rejectCpiHandler = wWdS0Rej :=
    serCpi_congr rfl hMeta.1 hMeta.2.1 hMeta.2.2.1 hMeta.2.2.2.1 hMeta.2.2.2.2 hWdEq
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
  exact ⟨wLedgerInv0, postDep, postReq, postCore, postWd, hDepOk, hShDep, hNavDep, hReqOk, hCoreOk, hTrace,
    hWdOk, hWdRejSer.symm ▸ wWdDispatch_reject_err, hLive3, hSl02, hCapPos,
    by have hZ := hZero rfl (by decide +kernel)
       have h500 : (byteArrayReadU64 wReqIx 1).toNat = 500 := by decide +kernel
       have hKp : vVaultLpCfg.lpPflKey = vPflKey := rfl
       have hKv : vVaultLpCfg.vaultKey = vVaultKey := rfl
       rw [h500, hKp, hKv] at hZ
       exact hZ⟩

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

end Percolator.Verify.AbstractVaultQueueLiveWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueLiveWitness."
