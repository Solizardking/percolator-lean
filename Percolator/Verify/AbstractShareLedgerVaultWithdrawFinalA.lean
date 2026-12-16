import Percolator.Verify.AbstractShareLedgerVaultTakeoverCommitE
import Percolator.Verify.AbstractShareLedgerVaultDepositG
import Percolator.Verify.AbstractShareLedgerVaultWithdrawCommitB
/-!
Positive-payout preservation from explicit withdrawal-stage facts, using the original-slot
CPI readback theorems. The trace relation records compiled transactions with their immutable
transaction layouts. A concrete compiled cancellation changes the pending aggregate from one
to zero while preserving the share ledger and exactly 1000 dead shares.
The unrestricted withdrawal-handler composition, all-opcode step preservation and full trace
ledger preservation are not yet proved in this module.
-/
namespace Percolator.Verify.AbstractShareLedgerVaultWithdrawFinal
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractShareLedgerVaultWithdraw Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
open LeanSVM.Verify.TxCommitFrame
/-- Withdrawal marshaling retains the callback and the linked-program configuration. -/
theorem withdraw_transfer_config (perc trail : AccountView) (accs amount vk count : Ptr) (bump : UInt8) :
    TakeoverConfig (cpiVaultTransfer7 perc accs IxOp.withdrawCollateral amount vk bump 1 trail count) := by
  unfold cpiVaultTransfer7
  iterate 8 refine TakeoverConfig.bind (TakeoverConfig.pureM SvmPeel.PureOp.pureM) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.alloc _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store8 _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store64 _ _ _) (fun _ => ?_)
  iterate 7 refine TakeoverConfig.bind (TakeoverConfig.write_meta _ _ _ _) (fun _ => ?_)
  iterate 7 refine TakeoverConfig.bind (TakeoverConfig.info _ _) (fun _ => ?_)
  apply TakeoverConfig.ite (0 < count)
  · intro _
    refine TakeoverConfig.bind (takeover_trail_config _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
    exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
  · intro _
    refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
    exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
/-- A single original-slot call preserves the ledger already written by withdrawal bookkeeping. -/
theorem withdraw_call_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {s pre t : SvmState} {call : CpiCallArgs}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId pre.cpiHandler)
    (step : OriginalSlotCall (txSlotLayout c metas signers ix progId hCpi bounds) call pre t)
    (cap : (txSlotLayout c metas signers ix progId hCpi bounds).Capacity s)
    (scratch : MemStackOr s pre (fun _ => False))
    (reject : defaultCpiHandler pre.mem (call.inv pre) = (1, pre.mem))
    (inv : VaultShareLedgerInv progId vault keys dead (commitTx c metas signers s)) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  let L := txSlotLayout c metas signers ix progId hCpi bounds
  have capPre := originalSlot_capacity_of_stack_frame scratch cap
  have ownedSlot (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool)
      (owner : readPubkey s (L.ownerPtr i) = progId) :
      TakeoverAccountEq (readChainAcctFromSlot s key (L.slotPtr i) exec)
        (readChainAcctFromSlot t key (L.slotPtr i) exec) := by
    have before := takeover_stack_readback i key exec cap scratch
    have keep := takeover_one_cpi_owned_readback i key exec env step capPre (before.1.trans owner)
    exact TakeoverAccountEq.of_data (keep.1.trans before.1) (keep.2.trans before.2)
  have assignedSlot (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool)
      (before : readPubkey s (L.ownerPtr i) ≠ progId)
      (after : readPubkey t (L.ownerPtr i) = progId) :
      byteArrayReadU32 (readChainAcctFromSlot t key (L.slotPtr i) exec).data 0 = 0 := by
    have keep := takeover_stack_readback i key exec cap scratch
    apply takeover_one_cpi_assigned_zero i key exec env step capPre reject _ after
    intro owned
    exact before (keep.1.symm.trans owned)
  apply takeover_ledger_of_account_fields (c := commitTx c metas signers s)
  · intro key a old owner
    by_cases writable : metaIsWritable metas key = true
    · obtain ⟨j, hj, keyEq, nd, lookup⟩ := commitTx_writable_slot c metas signers s writable
      let i : OriginalSlotIndex (txAccSpecs c metas signers) := ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, nd⟩
      have same : readChainAcctFromSlot s key (L.slotPtr i) (c.acctOrEmpty key).executable = a :=
        Option.some.inj (lookup.symm.trans old)
      have initial : readPubkey s (L.ownerPtr i) = progId := by
        change (readChainAcctFromSlot s key (L.slotPtr i) (c.acctOrEmpty key).executable).owner = progId
        rw [same, owner]
      have eq := ownedSlot i key (c.acctOrEmpty key).executable initial
      rw [same] at eq
      exact ⟨_, commitTx_writable_at_slot c metas signers t writable hj keyEq nd, eq⟩
    · have readonly := Bool.eq_false_iff.mpr writable
      rw [commitTx_readOnly_eq c metas signers s readonly] at old
      exact ⟨a, (commitTx_readOnly_eq c metas signers t readonly).trans old, TakeoverAccountEq.of_data rfl rfl⟩
  · intro key b post owner
    by_cases writable : metaIsWritable metas key = true
    · obtain ⟨j, hj, keyEq, nd, lookup⟩ := commitTx_writable_slot c metas signers t writable
      let i : OriginalSlotIndex (txAccSpecs c metas signers) := ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, nd⟩
      have same : readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable = b :=
        Option.some.inj (lookup.symm.trans post)
      by_cases initial : readPubkey s (L.ownerPtr i) = progId
      · left
        have eq := ownedSlot i key (c.acctOrEmpty key).executable initial
        rw [same] at eq
        exact ⟨_, commitTx_writable_at_slot c metas signers s writable hj keyEq nd, initial, eq⟩
      · right
        have final : readPubkey t (L.ownerPtr i) = progId := by
          change (readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable).owner = progId
          rw [same, owner]
        have zero := assignedSlot i key (c.acctOrEmpty key).executable initial final
        rwa [same] at zero
    · have readonly := Bool.eq_false_iff.mpr writable
      rw [commitTx_readOnly_eq c metas signers t readonly] at post
      exact Or.inl ⟨b, (commitTx_readOnly_eq c metas signers s readonly).trans post, owner,
        TakeoverAccountEq.of_data rfl rfl⟩
  · exact inv
/-- A single original-slot call keeps the owner and the data of every account owned by the calling program
    (up to the takeover counter bytes 280 to 296 of a vault). -/
theorem withdraw_call_commit_owned {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {s pre t : SvmState} {call : CpiCallArgs} (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveStrict progId pre.cpiHandler)
    (step : OriginalSlotCall (txSlotLayout c metas signers ix progId hCpi bounds) call pre t)
    (cap : (txSlotLayout c metas signers ix progId hCpi bounds).Capacity s)
    (scratch : MemStackOr s pre (fun _ => False)) :
    ∀ key acc, (commitTx c metas signers s).accts key = some acc → acc.owner = progId →
      ∃ acc', (commitTx c metas signers t).accts key = some acc' ∧ TakeoverAccountEq acc acc' := by
  let L := txSlotLayout c metas signers ix progId hCpi bounds
  have capPre := originalSlot_capacity_of_stack_frame scratch cap
  intro key a old owner
  by_cases writable : metaIsWritable metas key = true
  · obtain ⟨j, hj, keyEq, nd, lookup⟩ := commitTx_writable_slot c metas signers s writable
    let i : OriginalSlotIndex (txAccSpecs c metas signers) := ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, nd⟩
    have same : readChainAcctFromSlot s key (L.slotPtr i) (c.acctOrEmpty key).executable = a :=
      Option.some.inj (lookup.symm.trans old)
    have initial : readPubkey s (L.ownerPtr i) = progId := by
      change (readChainAcctFromSlot s key (L.slotPtr i) (c.acctOrEmpty key).executable).owner = progId
      rw [same, owner]
    have before := takeover_stack_readback i key (c.acctOrEmpty key).executable cap scratch
    have keep := takeover_one_cpi_owned_readback i key (c.acctOrEmpty key).executable env step capPre
      (before.1.trans initial)
    have eq : TakeoverAccountEq (readChainAcctFromSlot s key (L.slotPtr i) (c.acctOrEmpty key).executable)
        (readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable) :=
      TakeoverAccountEq.of_data (keep.1.trans before.1) (keep.2.trans before.2)
    rw [same] at eq
    exact ⟨_, commitTx_writable_at_slot c metas signers t writable hj keyEq nd, eq⟩
  · have readonly := Bool.eq_false_iff.mpr writable
    rw [commitTx_readOnly_eq c metas signers s readonly] at old
    exact ⟨a, (commitTx_readOnly_eq c metas signers t readonly).trans old, TakeoverAccountEq.of_data rfl rfl⟩
theorem withdraw_default_rejects_portfolio {mem : Ptr → UInt8} {inv : CpiInvocation}
    (length : inv.dataLen = 9) (opcode : mem inv.dataPtr = IxOp.withdrawCollateral) (pflNot165 : ∀ dex pfl rest,
      resolveDefaultCpiInfos mem inv = some (dex :: pfl :: rest) → pfl.dataLen ≠ 165) :
    defaultCpiHandler mem inv = (1, mem) := by
  unfold defaultCpiHandler
  cases hRes : resolveDefaultCpiInfos mem inv with
  | none => rfl
  | some resolved =>
    extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer
      opSys amtSys newTxAlloc opSpl amtSpl decSpl authType newOpt lenOk
    cases isSystem
    · simp -zeta only [Bool.false_eq_true, ite_false]
      cases isSplTokenV1
      · rfl
      · simp -zeta [opSpl, opcode, IxOp.withdrawCollateral, length]
        cases resolved with
        | nil => rfl
        | cons dex rest =>
          cases rest with
          | nil => rfl
          | cons pfl tail =>
            cases tail with
            | nil => rfl
            | cons auth tail => simp -zeta [validTokSize, pflNot165 dex pfl _ hRes]
    · simp -zeta only [ite_true, length, UInt64.reduceLT, ite_false]
      repeat' split
      all_goals rfl
end Percolator.Verify.AbstractShareLedgerVaultWithdrawFinal
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultWithdrawFinal."
