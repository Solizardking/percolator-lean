import Percolator.Verify.AbstractExactVaultSpecModel
import LeanSVM.Verify.ChainLiveness

/-! # Exact Vault Spec Keystone: `commitTx` Record Readback (Issue #171)

The chain side of the record views. `vaultOfData` / `receiptOfData` decode committed account data.
`serialize_vaultRec` / `serialize_receiptRec` say the record a handler reads at entry is the decoded chain
account, and `commit_vaultRec` / `commit_receiptRec` say the decoded committed account is the record of the
handler's final state. `commit_vault_model` / `commit_receipt_model` compose both with any exact handler
spec `read t = f (read s)` into `decoded post account = f (decoded pre account)`, with no byte argument. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecCommit
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel LeanSVM.Verify.ChainLiveness

/-- The vault record stored in account data. -/
def vaultOfData (d : ByteArray) : VaultRec where
  magic := byteArrayReadU32 d 0
  pdaBump := byteArrayRead d 4
  allowedCount := byteArrayRead d 5
  percProg := byteArrayReadPubkey d 8
  dex := byteArrayReadPubkey d 40
  vaultPortfolio := byteArrayReadPubkey d 72
  vaultFeeTok := byteArrayReadPubkey d 104
  lockupSlots := byteArrayReadU64 d 136
  depositCap := byteArrayReadU64 d 144
  totalShares := byteArrayReadU64 d 152
  minDeposit := byteArrayReadU64 d 160
  allowedMatcherProg := byteArrayReadPubkey d 168
  allowedMarkets := [byteArrayReadU64 d 200, byteArrayReadU64 d 208, byteArrayReadU64 d 216,
    byteArrayReadU64 d 224, byteArrayReadU64 d 232, byteArrayReadU64 d 240, byteArrayReadU64 d 248,
    byteArrayReadU64 d 256]
  withdrawDelaySlots := byteArrayReadU64 d 264
  totalDeposited := byteArrayReadU64 d 272
  totalTakeoverFees := byteArrayReadU64 d 280
  totalTakeoverCount := byteArrayReadU64 d 288
  totalPendingShares := byteArrayReadU64 d 296

/-- The receipt record stored in account data. -/
def receiptOfData (d : ByteArray) : ReceiptRec where
  magic := byteArrayReadU32 d 0
  vault := byteArrayReadPubkey d 8
  owner := byteArrayReadPubkey d 40
  shares := byteArrayReadU64 d 72
  lastDepositSlot := byteArrayReadU64 d 80
  pendingWithdrawShares := byteArrayReadU64 d 88
  withdrawUnlockSlot := byteArrayReadU64 d 96
  startSlot := byteArrayReadU64 d 104
  withdrawRequestSlot := byteArrayReadU64 d 112
  exitCapPayout := byteArrayReadU64 d 120
  minShares := byteArrayReadU64 d 128
  cumShareSlots := byteArrayReadU64 d 136
  lastAccrualSlot := byteArrayReadU64 d 144

section Readback
variable (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
  (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
  (hnd : ((txAccSpecs c metas signers)[j]'(by
    rw [txAccSpecs_length]
    exact hj)).isDup = false)
include hB hnd

/-- Entry: the vault record of the serialized state is the decoded chain account. -/
theorem serialize_vaultRec {acct : ChainAcct} (hAcct : c.accts (metas[j]'hj).key = some acct)
    (size : acct.data.size = PvOff.size.toNat) :
    VaultRec.read (serializeTx c metas signers ix progId)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = vaultOfData acct.data := by
  have le := Nat.le_of_eq size.symm
  simp only [VaultRec.read, vaultOfData, VaultRec.mk.injEq, List.cons.injEq, and_true]
  and_intros
  all_goals first
    | exact serializeTx_slot_readU64_at c metas signers ix progId hB hj hnd hAcct _ (Nat.le_trans (by decide) le)
    | exact serializeTx_slot_readPubkey_at c metas signers ix progId hB hj hnd hAcct _ (Nat.le_trans (by decide) le)
    | exact serializeTx_slot_readU32_at c metas signers ix progId hB hj hnd hAcct _ (Nat.le_trans (by decide) le)
    | exact serializeTx_slot_readU8_at c metas signers ix progId hB hj hnd hAcct _ (Nat.lt_of_lt_of_le (by decide) le)

/-- Entry: the receipt record of the serialized state is the decoded chain account. -/
theorem serialize_receiptRec {acct : ChainAcct} (hAcct : c.accts (metas[j]'hj).key = some acct)
    (size : acct.data.size = PvRecOff.size.toNat) :
    ReceiptRec.read (serializeTx c metas signers ix progId)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = receiptOfData acct.data := by
  have le := Nat.le_of_eq size.symm
  simp only [ReceiptRec.read, receiptOfData, ReceiptRec.mk.injEq]
  and_intros
  all_goals first
    | exact serializeTx_slot_readU64_at c metas signers ix progId hB hj hnd hAcct _ (Nat.le_trans (by decide) le)
    | exact serializeTx_slot_readPubkey_at c metas signers ix progId hB hj hnd hAcct _ (Nat.le_trans (by decide) le)
    | exact serializeTx_slot_readU32_at c metas signers ix progId hB hj hnd hAcct _ (Nat.le_trans (by decide) le)

variable (t : SvmState) {k : Pubkey} {old : ChainAcct} (hOld : c.accts k = some old)
  (hkj : (metas[j]'hj).key = k) (hWrt : metaIsWritable metas k = true)
  (hOwn : ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x →
    t.mem x = (serializeTx c metas signers ix progId).mem x)
  (hLen : ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x →
    t.mem x = (serializeTx c metas signers ix progId).mem x)
include hOld hkj hWrt hOwn hLen

/-- Exit: the decoded committed vault account is the vault record of the final state `t`. -/
theorem commit_vaultRec (size : old.data.size = PvOff.size.toNat) :
    ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = old.owner ∧
      vaultOfData a'.data =
        VaultRec.read t (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) := by
  obtain ⟨a', look, own, _, _, r8, _, r32, r64, rk⟩ :=
    commitTx_writable_slot_read c metas signers ix progId t k old hB hOld j hj hkj hnd hWrt hOwn hLen
  refine ⟨a', look, own, ?_⟩
  have le := Nat.le_of_eq size.symm
  simp only [VaultRec.read, vaultOfData, VaultRec.mk.injEq, List.cons.injEq, and_true]
  and_intros
  all_goals first
    | exact r64 _ (Nat.le_trans (by decide) le)
    | exact rk _ (Nat.le_trans (by decide) le)
    | exact r32 _ (Nat.le_trans (by decide) le)
    | exact r8 _ (Nat.lt_of_lt_of_le (by decide) le)

/-- Exit: the decoded committed receipt account is the receipt record of the final state `t`. -/
theorem commit_receiptRec (size : old.data.size = PvRecOff.size.toNat) :
    ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = old.owner ∧
      receiptOfData a'.data =
        ReceiptRec.read t (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) := by
  obtain ⟨a', look, own, _, _, _, _, r32, r64, rk⟩ :=
    commitTx_writable_slot_read c metas signers ix progId t k old hB hOld j hj hkj hnd hWrt hOwn hLen
  refine ⟨a', look, own, ?_⟩
  have le := Nat.le_of_eq size.symm
  simp only [ReceiptRec.read, receiptOfData, ReceiptRec.mk.injEq]
  and_intros
  all_goals first
    | exact r64 _ (Nat.le_trans (by decide) le)
    | exact rk _ (Nat.le_trans (by decide) le)
    | exact r32 _ (Nat.le_trans (by decide) le)

/-- **Record-level commit readback.** An exact vault spec `read t = f (read s)` on the serialized entry
    state commits to `decoded post account = f (decoded pre account)`. -/
theorem commit_vault_model (size : old.data.size = PvOff.size.toNat) (f : VaultRec → VaultRec)
    (exact : VaultRec.read t (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) =
      f (VaultRec.read (serializeTx c metas signers ix progId)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)))) :
    ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = old.owner ∧
      vaultOfData a'.data = f (vaultOfData old.data) := by
  obtain ⟨a', look, own, rec⟩ := commit_vaultRec c metas signers ix progId hB hj hnd t hOld hkj hWrt hOwn hLen size
  exact ⟨a', look, own, rec.trans (exact.trans
    (congrArg f (serialize_vaultRec c metas signers ix progId hB hj hnd (hkj ▸ hOld) size)))⟩

/-- **Record-level commit readback** for a receipt account. -/
theorem commit_receipt_model (size : old.data.size = PvRecOff.size.toNat) (f : ReceiptRec → ReceiptRec)
    (exact : ReceiptRec.read t (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) =
      f (ReceiptRec.read (serializeTx c metas signers ix progId)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)))) :
    ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = old.owner ∧
      receiptOfData a'.data = f (receiptOfData old.data) := by
  obtain ⟨a', look, own, rec⟩ :=
    commit_receiptRec c metas signers ix progId hB hj hnd t hOld hkj hWrt hOwn hLen size
  exact ⟨a', look, own, rec.trans (exact.trans
    (congrArg f (serialize_receiptRec c metas signers ix progId hB hj hnd (hkj ▸ hOld) size)))⟩

end Readback

end Percolator.Verify.AbstractExactVaultSpecCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecCommit."
