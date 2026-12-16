import Percolator.Verify.AbstractVaultSettleBook
import Percolator.Verify.AbstractSameSlotPoolVaultWdCpi
import LeanSVM.Verify.Hygiene

/-!
# Vault Op 9 clears the settled request on the COMMITTED post-state (Issue #198)

`vault_settle_commit_clears_request` and its dispatch form `vault_compiled_settle_clears_request` read the
chain after a successful `SettleMaturedWithdrawVault`, for zero-payout AND paying runs, in the strict modeled
CPI environment `CpiAgaveTxStrict` of the share-ledger trace (the environment of
`VaultCompiledStepNoSelf.execute`):

* the receipt (account 1) had a positive queued request,
* its committed `pendingWithdrawShares` is `0`,
* the vault's committed `totalPendingShares` dropped by exactly that request.

No `CoreCpiKeeps` premise is used. For a paying run the Core CPI frame over the vault and the receipt is
derived: both accounts are owned by the vault program, and one checked original-slot call keeps the data of
every caller-owned account (`withdraw_payment_effects`).
-/

namespace Percolator.Verify.AbstractVaultSettleClear

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractShareLedgerVaultWithdraw Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
open Percolator.Verify.AbstractShareLedgerVaultWithdrawFinal Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractShareLedgerVaultTrace Percolator.Verify.AbstractSameSlotPoolTypes
open Percolator.Verify.AbstractSameSlotPoolVaultWdPre Percolator.Verify.AbstractSameSlotPoolVaultWdBookHelper
open Percolator.Verify.AbstractSameSlotPoolVaultWdCpi
open Percolator.Verify.AbstractVaultSettleStage Percolator.Verify.AbstractVaultSettleBook

/-- The settled request is cleared on the committed chain: `vault` is account 0 and `rec` account 1. -/
def SettleCleared (c post : Chain) (metas : List TxAccMeta) : Prop :=
  ∃ vault rec, (metas[0]?).map TxAccMeta.key = some vault ∧ (metas[1]?).map TxAccMeta.key = some rec ∧
    0 < vaultPendingOf c rec ∧ vaultPendingOf post rec = 0 ∧
    vaultTotalPendingShares post vault = vaultTotalPendingShares c vault - vaultPendingOf c rec

/-- **Op 9 clears the request on the committed post-state (Issue #198)**: see the module comment. -/
theorem vault_settle_commit_clears_request {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (run : handleSettleMaturedWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    SettleCleared c (commitTx c metas signers post) metas := by
  obtain ⟨a, entry, slot, clocked, hRecOwn, _, hClk, hNav⟩ := settle_entry run
  obtain ⟨b, pb⟩ := wd_pre_bundle_min bounds entry hRecOwn
  obtain ⟨hsp0, hslot0, hhand0, hlink0⟩ := stc_fields c metas signers ix progId hCpi
  obtain ⟨cap, payout, mk, nm, u, st⟩ := settle_staged (hCpi := hCpi) bounds pb
    (serializeTxWithCpi_mem c metas signers ix progId hCpi) hsp0 hslot0 hClk hNav
  have hBind : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
       b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10] := by
    simp only [pb.ev, pb.er, pb.eo, pb.ed, pb.edx, pb.epfl, pb.eauth, pb.emt, pb.edv, pb.etp, pb.epr]
  have hlt : 1 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
  have preRec : vaultPendingOf c (b.key 1) =
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat :=
    congrArg UInt64.toNat (slot_pre_readU64 b (pb.nd 1) (s := b.sPre) rfl PvRecOff.pendingWithdrawShares (by
      rw [pb.recSz]
      decide)).symm
  have preTot : vaultTotalPendingShares c (b.key 0) =
      (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat :=
    congrArg UInt64.toNat (slot_pre_readU64 b (pb.nd 0) (s := b.sPre) rfl PvOff.totalPendingShares (by
      rw [pb.poolSz]
      decide)).symm
  have headers := (withdraw_pre_cpi_facts b pb.nd st.frame).1
  have rb0 := readback_of_fields pb.poolWr (headers 0).1 (headers 0).2
  have rb1 := readback_of_fields pb.recWr (headers 1).1 (headers 1).2
  have midRec : vaultPendingOf (commitTx c metas signers u) (b.key 1) = 0 :=
    (congrArg UInt64.toNat (slot_post_readU64 b (pb.nd 1) rb1 (fun _ _ => rfl)
      PvRecOff.pendingWithdrawShares (by
        rw [pb.recSz]
        decide))).trans st.pending
  have midTot : vaultTotalPendingShares (commitTx c metas signers u) (b.key 0) =
      vaultTotalPendingShares c (b.key 0) - vaultPendingOf c (b.key 1) := by
    rw [preRec, preTot, ← st.pendTotal]
    exact congrArg UInt64.toNat (slot_post_readU64 b (pb.nd 0) rb0 (fun _ _ => rfl)
      PvOff.totalPendingShares (by
        rw [pb.poolSz]
        decide))
  refine ⟨b.key 0, b.key 1, congrArg (Option.map TxAccMeta.key) (List.getElem?_eq_getElem (by omega)),
    congrArg (Option.map TxAccMeta.key) (List.getElem?_eq_getElem hlt), preRec ▸ st.pendPos, ?_, ?_⟩
  all_goals
    by_cases hp0 : payout = 0
    · have run0 := st.cpiRun
      rw [hp0] at run0
      rw [vault_withdraw_zero_cpi_state run0]
      first
      | exact midRec
      | exact midTot
    · have positive : payout > 0 :=
        UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hp0 (UInt64.toNat_inj.mp h))
      have handler : u.cpiHandler = hCpi := st.cfg.1.trans hhand0
      obtain ⟨trailing, trails, trailLength, trailPath, trailSlots⟩ :=
        withdraw_trail_checked (hCpi := hCpi) b pb.nd hBind st.frame st.fitCount st.trailEq st.room st.hi
          positive st.cpiRun
      have owned := (withdraw_payment_effects b pb.nd hBind handler (st.cfg.2.2.trans hlink0) st.room st.hi
        trailing trailLength trailPath trailSlots (wd_entry_lengths (hCpi := hCpi) pb.nd st.frame)
        (fun bad => absurd (bad ▸ st.pflLen) (by decide)) env st.frame positive st.cpiRun).2
      first
      | obtain ⟨acc', lookup, eq⟩ := owned (b.key 1) _ rb1.lookup (rb1.owner_eq.trans pb.recOwn)
        have size : ((commitTx c metas signers u).acctOrEmpty (b.key 1)).data.size = 152 := by
          rw [rb1.data_eq, readByteArray_size]
          exact pb.recSz
        unfold vaultPendingOf at midRec ⊢
        rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, eq.word _ (by
          rw [size]
          decide) (Or.inl (by decide))]
        exact midRec
      | obtain ⟨acc', lookup, eq⟩ := owned (b.key 0) _ rb0.lookup (rb0.owner_eq.trans pb.poolOwn)
        have size : ((commitTx c metas signers u).acctOrEmpty (b.key 0)).data.size = 304 := by
          rw [rb0.data_eq, readByteArray_size]
          exact pb.poolSz
        unfold vaultTotalPendingShares at midTot ⊢
        rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, eq.word _ (by
          rw [size]
          decide) (Or.inr (by decide))]
        exact midTot

/-- **Compiled Op 9 step (Issue #198)**: an Op 9 step of the share-ledger relation
    (`VaultCompiledStepNoSelf.execute` with opcode 9) either rolls back the whole chain or commits a state
    whose settled receipt has `pendingWithdrawShares = 0` and whose vault `totalPendingShares` dropped by
    exactly the settled request. -/
theorem vault_compiled_settle_clears_request {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 9) :
    executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c ∨
      SettleCleared c (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) metas := by
  have parsed :=
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  cases dispatched : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => exact Or.inl (by simp only [executeChainTxnWithCpi, dispatched])
  | ok result state =>
    cases result
    have cleared := vault_settle_commit_clears_request bounds env (vault_dispatch_settle_run parsed read dispatched)
    exact Or.inr (by simpa only [executeChainTxnWithCpi, dispatched] using cleared)

end Percolator.Verify.AbstractVaultSettleClear

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSettleClear."
