import Percolator.Verify.AbstractShareLedgerVaultWithdrawCommitA
namespace Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
open LeanSVM LeanSVM.Verify Percolator Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVaultWithdraw
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open LeanSVM.Verify.TxCommitFrame Percolator.PercolatorVault
/-- Shared arithmetic and queue validation including runtime CPI configuration. -/
theorem withdraw_b1_execution_config_core
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {ix : LeanSVM.ByteSlice}
    {slot cap mk nm : UInt64} {s t : SvmState} (vspan : SpanValid a.vault.dataPtr PvOff.size)
    (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (disjoint : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (room : 32 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwB1 a ix slot cap mk nm s = .ok () t) :
    ∃ (payout : UInt64) (u : SvmState),
      MemStackOr s u (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
        inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x) ∧ MathSpecs.StackStep s u 16 ∧
      s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.receipt.dataPtr + PvRecOff.shares) ∧
      s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.vault.dataPtr + PvOff.totalShares) ∧
      u.readU64 (a.vault.dataPtr + PvOff.totalShares) =
        s.readU64 (a.vault.dataPtr + PvOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
      Percolator.Verify.AbstractVaultWithdrawExists.hwB2 a (s.readU64 (ix.ptr + 1))
        (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)) payout mk nm u = .ok () t ∧
      u.cpiHandler = s.cpiHandler ∧ u.linkedCalleeProgs = s.linkedCalleeProgs := by
  have mulCfg {x y d q : UInt64} {s1 s2 : SvmState} (r : Math.mulDiv64 x y d s1 = .ok q s2) :
      s2.cpiHandler = s1.cpiHandler ∧ s2.linkedCalleeProgs = s1.linkedCalleeProgs := by
    rcases MathSpecs.mulDiv64_state_eq x y d q s1 s2 r with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  unfold Percolator.Verify.AbstractVaultWithdrawExists.hwB1
    Percolator.Verify.AbstractVaultWithdrawExists.hwB1b pvQueuedPayout pvExitCapLimit accruePvReceipt at run
  svm_symexec +split run
  all_goals
    refine ⟨_, _, ?_, ?_, ?_, ?_, ?_, run, ?_⟩
    · svm_frame_close
    · first
      | exact hstack.mono (by decide)
      | exact MathSpecs.StackStep.refl _ _
    · exact hreq.1.1.2
    · exact UInt64.le_trans hreq.1.1.2 hreq.1.2
    · svm_pres_close
    · try have cfg1 := mulCfg hmulDiv
      try have cfg2 := mulCfg hmulDiv_3
      simp_all only [writeU64_cpiHandler, write64_linked, and_self]
/-- Exact ledger fields after withdrawal bookkeeping and before the optional payment. -/
structure WithdrawLedgerFields {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 11) (burn : Nat) (t : SvmState) : Prop where
  poolWritable : WritableSlot b 0
  recWritable : WritableSlot b 1
  poolOwner : (b.acct 0).owner = progId
  recOwner : (b.acct 1).owner = progId
  poolSize : (b.acct 0).data.size = PvOff.size.toNat
  recSize : (b.acct 1).data.size = PvRecOff.size.toNat
  oldMagic : b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC
  oldBinding : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0
  covered : burn ≤ (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat
  poolMagic : t.readU32 (b.dataPtr 0 + PvOff.magic) = MAGIC_PVAULT
  total : (t.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
    (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat - burn
  pendingTotal : (t.readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat =
    (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat -
      min burn (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat
  shares : (t.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat =
    (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - burn
  pending : (t.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat =
    (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat - burn
  retained : (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - burn ≠ 0 →
    t.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC ∧ readPubkey t (b.dataPtr 1 + PvRecOff.vault) = b.key 0
  closed : (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - burn = 0 →
    t.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_CLOSED
theorem withdraw_clean_receipt_iff_shared {progId vault k : Pubkey} {c c' : Chain}
    {dirty : Pubkey → Prop} (frame : AgaveAuto.AccountFrame c c' dirty) (clean : ¬ dirty k) :
    VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k := by
  constructor
  · rintro ⟨a', post, owner, size, magic, binding⟩
    cases old : c.accts k with
    | none =>
      have zero := (frame.absent k clean old a' post).2
      change a'.data.size = PvRecOff.size.toNat at size
      rw [zero] at size
      contradiction
    | some a =>
      obtain ⟨b, hb, ho, hd, _⟩ := frame.present k a clean old
      have eq := Option.some.inj (post.symm.trans hb)
      subst b
      exact ⟨a, old, ho ▸ owner, hd ▸ size, hd ▸ magic, hd ▸ binding⟩
  · rintro ⟨a, old, owner, size, magic, binding⟩
    obtain ⟨b, post, ho, hd, _⟩ := frame.present k a clean old
    exact ⟨b, post, ho.trans owner, hd ▸ size, hd ▸ magic, hd ▸ binding⟩
/-- The widened rent-refund frame suffices for the exact committed ledger update. -/
theorem withdraw_bookkeeping_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {keys : List Pubkey} {dead burn : Nat} {t : SvmState} (b : TxSlotBundle c metas signers ix progId 11)
    (nd : ∀ i, b.nonDup i = true) (inv : VaultShareLedgerInv progId vault keys dead c)
    (fields : WithdrawLedgerFields b burn t) (frame : MemStackOr b.sPre t (withdrawFootprint b)) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) := by
  obtain ⟨headers, accounts⟩ := withdraw_pre_cpi_facts b nd frame
  have pool := readback_of_fields fields.poolWritable (headers 0).1 (headers 0).2
  have receiptRead := readback_of_fields fields.recWritable (headers 1).1 (headers 1).2
  apply vault_withdraw_commit_preserves b inv pool receiptRead fields.poolOwner fields.recOwner
    fields.poolSize fields.recSize fields.oldMagic fields.oldBinding fields.covered fields.poolMagic
    fields.total fields.pendingTotal fields.shares fields.pending fields.retained fields.closed
  · intro k notPool notRec
    exact withdraw_clean_receipt_iff_shared accounts (not_or.mpr ⟨notPool, notRec⟩)
  · intro k a notPool notRec old _
    obtain ⟨a', post, owner, data, _⟩ := accounts.present k a (not_or.mpr ⟨notPool, notRec⟩) old
    exact ⟨a', post, owner, data⟩
/-- The zero-payout continuation commits bookkeeping without an intervening CPI. -/
theorem withdraw_zero_payout_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {keys : List Pubkey} {dead burn : Nat} {s t : SvmState}
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {mk nm : UInt64}
    (b : TxSlotBundle c metas signers ix progId 11) (nd : ∀ i, b.nonDup i = true)
    (inv : VaultShareLedgerInv progId vault keys dead c) (fields : WithdrawLedgerFields b burn s)
    (frame : MemStackOr b.sPre s (withdrawFootprint b))
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwCpi a 0 mk nm s = .ok () t) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) := by
  obtain rfl := vault_withdraw_zero_cpi_state run
  exact withdraw_bookkeeping_preserves b nd inv fields frame
/-- A positive payout prepares seven account pointers, executes its transfer, and checks the exit gate. -/
theorem withdraw_pos_payout_execution {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {payout mk nm : UInt64}
    {s t : SvmState} (positive : payout > 0) (room : 56 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwCpi a payout mk nm s = .ok () t) :
    ∃ (accs : Ptr) (bump : UInt8) (u : SvmState),
      MemStackOr s u (fun _ => False) ∧ MathSpecs.StackStep s u 56 ∧
      ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => u.readU64 (accs + k)) =
        [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg] ∧
      cpiVaultTransfer7 a.percProg accs IxOp.withdrawCollateral payout a.vault.keyPtr bump 1 mk nm u =
        .ok () t ∧ u.cpiHandler = s.cpiHandler ∧
      u.linkedCalleeProgs = s.linkedCalleeProgs := by
  have writeLinked (q : SvmState) (p value : UInt64) :
      (q.writeU64 p value).linkedCalleeProgs = q.linkedCalleeProgs := rfl
  unfold Percolator.Verify.AbstractVaultWithdrawExists.hwCpi at run
  simp only [positive, ite_true] at run
  svm_symexec run
  obtain ⟨_, after, transfer, gate⟩ := (bind_ok_iff ..).mp run
  obtain rfl := vault_withdraw_exit_gate_state gate
  refine ⟨_, _, _, ?_, hstack, ?_, transfer, ?_, ?_⟩
  · svm_frame_close
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals svm_pres_close
  · simp only [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁, SymExec.withStackSp, writeU64_cpiHandler]
  · simp only [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁, SymExec.withStackSp, writeLinked]
end Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit."
