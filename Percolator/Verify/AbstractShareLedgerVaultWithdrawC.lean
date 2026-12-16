import Percolator.Verify.AbstractShareLedgerVaultWithdrawB
namespace Percolator.Verify.AbstractShareLedgerVaultWithdraw
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractShareLedgerVaultOps LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
/-- Original-slot readback transfers the burn and queue equations through `commitTx`. -/
theorem vault_withdraw_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {keys : List Pubkey} {dead burn : Nat} {t : SvmState} (b : TxSlotBundle c metas signers ix progId 11)
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (pool : TxCommitFrame.SlotReadback b t 0) (rec : TxCommitFrame.SlotReadback b t 1)
    (poolOwner : (b.acct 0).owner = progId) (recOwner : (b.acct 1).owner = progId)
    (poolSize : (b.acct 0).data.size = PvOff.size.toNat) (recSize : (b.acct 1).data.size = PvRecOff.size.toNat)
    (oldMagic : b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC)
    (oldBinding : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0)
    (covered : burn ≤ (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat)
    (poolMagic : t.readU32 (b.dataPtr 0 + PvOff.magic) = MAGIC_PVAULT)
    (total : (t.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
      (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat - burn)
    (pendingTotal : (t.readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat =
      (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat -
        min burn (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat)
    (shares : (t.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat =
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - burn)
    (pending : (t.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat =
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat - burn)
    (retained : (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - burn ≠ 0 →
      t.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC ∧ readPubkey t (b.dataPtr 1 + PvRecOff.vault) = b.key 0)
    (closed : (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - burn = 0 →
      t.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_CLOSED) (identity : ∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
      (VaultRecBound progId vault (commitTx c metas signers t) k ↔ VaultRecBound progId vault c k))
    (owned : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = progId →
      ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) := by
  have f0 := ConstructiveChainAuto.slotFacts b (by decide : 0 < 11) pool.writable.1
  have f1 := ConstructiveChainAuto.slotFacts b (by decide : 1 < 11) rec.writable.1
  have s0 : (b.acct ⟨0, by decide⟩).data.size = PvOff.size.toNat := poolSize
  have s1 : (b.acct ⟨1, by decide⟩).data.size = PvRecOff.size.toNat := recSize
  have post32 (i : Fin 11) (rb : TxCommitFrame.SlotReadback b t i) (off : UInt64)
      (fit : off.toNat + 4 ≤ (b.acct i).data.size) :
      byteArrayReadU32 ((commitTx c metas signers t).acctOrEmpty (b.key i)).data off.toNat =
        t.readU32 (b.dataPtr i.val + off) := by
    rw [rb.data_eq, byteArrayReadU32_readByteArray _ _ _ _ fit (Nat.le_trans (by omega) rb.span_valid.2),
      UInt64.ofNat_toNat]
  have post64 (i : Fin 11) (rb : TxCommitFrame.SlotReadback b t i) (off : UInt64)
      (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
      byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty (b.key i)).data off.toNat =
        t.readU64 (b.dataPtr i.val + off) := by
    rw [rb.data_eq, byteArrayReadU64_readByteArray _ _ _ _ fit (Nat.le_trans (by omega) rb.span_valid.2),
      UInt64.ofNat_toNat]
  have postKey : byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty (b.key 1)).data
      PvRecOff.vault.toNat = readPubkey t (b.dataPtr 1 + PvRecOff.vault) := by
    rw [rec.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _ (recSize.symm ▸ by decide)
      (Nat.le_trans (by omega) rec.span_valid.2), UInt64.ofNat_toNat]
    rfl
  have oldLookup : c.accts (b.key 1) = some (b.acct 1) :=
    SlotFrameAuto.present_of_data_size_pos (recSize.symm ▸ by decide)
  have oldRec : VaultRecBound progId (b.key 0) c (b.key 1) :=
    ⟨b.acct 1, oldLookup, recOwner, recSize,
      (f1.readU32 PvRecOff.magic (s1.symm ▸ by decide)).symm.trans oldMagic,
      (f1.readPubkey PvRecOff.vault (s1.symm ▸ by decide)).symm.trans oldBinding⟩
  have oldShares := f1.readU64 PvRecOff.shares (s1.symm ▸ by decide)
  have oldPending := f1.readU64 PvRecOff.pendingWithdrawShares (s1.symm ▸ by decide)
  have oldTotal := f0.readU64 PvOff.totalShares (s0.symm ▸ by decide)
  have oldQueue := f0.readU64 PvOff.totalPendingShares (s0.symm ▸ by decide)
  change b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) = _ at oldShares
  change b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) = _ at oldPending
  change b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) = _ at oldTotal
  change b.sPre.readU64 (b.dataPtr 0 + PvOff.totalPendingShares) = _ at oldQueue
  rw [oldShares] at covered shares retained closed
  rw [oldPending] at pending pendingTotal
  rw [oldTotal] at total
  rw [oldQueue] at pendingTotal
  apply vault_withdraw_ledger_cases (target := b.key 0) (rec := b.key 1) (burn := burn) inv
    (Nat.le_of_eq poolSize.symm) (pool.data_size_eq ▸ poolSize ▸ Nat.le_refl _)
    oldRec covered
  · intro _
    exact ⟨_, pool.lookup, pool.owner_eq.trans poolOwner, pool.data_size_eq.trans poolSize,
      (post32 0 pool PvOff.magic (poolSize.symm ▸ by decide)).trans poolMagic⟩
  · unfold vaultTotalShares
    rw [post64 0 pool PvOff.totalShares (poolSize.symm ▸ by decide)]
    exact total
  · unfold vaultTotalPendingShares vaultPendingOf
    rw [post64 0 pool PvOff.totalPendingShares (poolSize.symm ▸ by decide)]
    exact pendingTotal
  · unfold vaultSharesOf
    rw [post64 1 rec PvRecOff.shares (recSize.symm ▸ by decide)]
    exact shares
  · unfold vaultPendingOf
    rw [post64 1 rec PvRecOff.pendingWithdrawShares (recSize.symm ▸ by decide)]
    exact pending
  · exact identity
  · exact owned
  · intro nonempty
    obtain ⟨magic, binding⟩ := retained nonempty
    exact ⟨_, rec.lookup, rec.owner_eq.trans recOwner, rec.data_size_eq.trans recSize,
      (post32 1 rec PvRecOff.magic (recSize.symm ▸ by decide)).trans magic, postKey.trans binding⟩
  · intro empty
    exact (post32 1 rec PvRecOff.magic (recSize.symm ▸ by decide)).trans (closed empty)
/-- Exit-gate validation has no state effects, including when its checked addition succeeds. -/
theorem vault_withdraw_exit_gate_state
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {payout : UInt64} {s t : SvmState}
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwGate a payout s = .ok () t) : t = s := by
  unfold Percolator.Verify.AbstractVaultWithdrawExists.hwGate pvRequireExitGate at run
  svm_symexec run
  exact hpost
/-- The zero-payout tail performs no CPI and leaves the state unchanged. -/
theorem vault_withdraw_zero_cpi_state
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {mk nm : UInt64} {s t : SvmState}
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwCpi a 0 mk nm s = .ok () t) : t = s := by
  unfold Percolator.Verify.AbstractVaultWithdrawExists.hwCpi at run
  simp only [show ¬ (0 : UInt64) > 0 from by decide, ite_false] at run
  exact vault_withdraw_exit_gate_state run
/-- Compiled execution either rolls back or commits the exact successful withdrawal-handler state. -/
theorem vault_compiled_withdraw_cases {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 3) :
    executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c ∨
      ∃ t, handleWithdrawVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t ∧
        executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = commitTx c metas signers t :=
  withdraw_compiled_cases_core bounds nonempty opcode
open Percolator.Verify.AbstractShareLedgerVaultTakeover
private theorem bind_det {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s₁ t : SvmState} {r₁ : α} {r₂ : β}
    (hm : m s = .ok r₁ s₁) (h : (m >>= f) s = .ok r₂ t) : f r₁ s₁ = .ok r₂ t := by
  obtain ⟨_, _, h1, h2⟩ := (bind_ok_iff ..).mp h
  rw [hm] at h1
  cases h1
  exact h2
def withdrawBaseViews (s : SvmState) (accs : Ptr) : List AccountView :=
  [0, 8, 16, 24, 32, 40, 48].map (fun k => s.readU64 (accs + k))
def withdrawBaseEntries (s : SvmState) (accs : Ptr) : List MetaEntry :=
  [(s.readU64 (accs + 0), 1, 0), (s.readU64 (accs + 8), 1, 0),
    (s.readU64 (accs + 16), 0, 1), (s.readU64 (accs + 24), 1, 0),
    (s.readU64 (accs + 32), 0, 0), (s.readU64 (accs + 40), 1, 0), (s.readU64 (accs + 48), 0, 0)]
private theorem metas7_bind {β : Type} {f : Unit → SolanaM β} {p : Ptr}
    {a0 a1 a2 a3 a4 a5 a6 : AccountView} {s t : SvmState} {r : β}
    (h : (writeMeta p a0 1 0 >>= fun _ => writeMeta (p + 16) a1 1 0 >>= fun _ =>
      writeMeta (p + 32) a2 0 1 >>= fun _ => writeMeta (p + 48) a3 1 0 >>= fun _ =>
      writeMeta (p + 64) a4 0 0 >>= fun _ => writeMeta (p + 80) a5 1 0 >>= fun _ =>
      writeMeta (p + 96) a6 0 0 >>= f) s = .ok r t) : (writeMetasList p [(a0, 1, 0), (a1, 1, 0), (a2, 0, 1), (a3, 1, 0),
      (a4, 0, 0), (a5, 1, 0), (a6, 0, 0)] >>= f) s = .ok r t := by
  simp only [writeMetasList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff] at h ⊢
  obtain ⟨_, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, _, s6, h6, _, s7, h7, hf⟩ := h
  exact ⟨_, _, ⟨(), s1, h1, (), s2, h2, (), s3, h3, (), s4, h4, (), s5, h5, (), s6, h6, (), s7, h7, trivial, rfl⟩, hf⟩
private theorem infos7_bind {β : Type} {f : Unit → SolanaM β} {p : Ptr}
    {a0 a1 a2 a3 a4 a5 a6 : AccountView} {s t : SvmState} {r : β}
    (h : (writeAccountInfo p a0 >>= fun _ => writeAccountInfo (p + 56) a1 >>= fun _ =>
      writeAccountInfo (p + 112) a2 >>= fun _ => writeAccountInfo (p + 168) a3 >>= fun _ =>
      writeAccountInfo (p + 224) a4 >>= fun _ => writeAccountInfo (p + 280) a5 >>= fun _ =>
      writeAccountInfo (p + 336) a6 >>= f) s = .ok r t) :
    (writeInfosList p [a0, a1, a2, a3, a4, a5, a6] >>= f) s = .ok r t := by
  simp only [writeInfosList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff] at h ⊢
  obtain ⟨_, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, _, s6, h6, _, s7, h7, hf⟩ := h
  exact ⟨_, _, ⟨(), s1, h1, (), s2, h2, (), s3, h3, (), s4, h4, (), s5, h5, (), s6, h6, (), s7, h7, trivial, rfl⟩, hf⟩
theorem withdraw_transfer7_prefix_cfg
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), AccWindow (s.readU64 (accs + k)))
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral qty vk bump 1 trail count s = .ok () t) : ∃ buf s17,
      count.toNat ≤ 8 ∧ CpiScratchBudget s 1208 buf ∧ CpiScratchFrame buf s.stackSp s s17 ∧ CpiStaging.CfgKept s s17 ∧
      MetasReady s17 (buf + 40) (withdrawBaseEntries s accs) ∧ InfosReady s s17 (buf + 280) (withdrawBaseViews s accs) ∧
      BytesReady s17 (buf + 1120) ([IxOp.withdrawCollateral] ++ u64ToLeBytes qty) ∧
      (do
        if 0 < count then appendTrailReadonlyLoop trail ((buf + 40) + 112) ((buf + 280) + 392) 0 count
        writeInstruction buf perc.keyPtr (buf + 40) (7 + count) (buf + 1120) 9
        let seed ← writePvPdaSeeds (buf + 1136) vk bump
        let rc ← sysInvokeSignedC buf (buf + 280) (7 + count) seed 1
        SolanaM.require (rc == 0) rc) s17 = .ok () t := by
  unfold cpiVaultTransfer7 at run
  obtain ⟨_, z, req, run⟩ := (bind_ok_iff ..).mp run
  have required := (require_ok_iff ..).mp req
  have bound : count.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true required.1)
  have same : z = s := required.2
  subst z
  iterate 7 rw [Percolator.Verify.AbstractVaultWithdrawCpi.bind_loadU64_eq] at run
  let buf := s.stackSp - 1208
  have h1208 : (1208 : UInt64).toNat = 1208 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h280 : (280 : UInt64).toNat = 280 := rfl
  have h1120 : (1120 : UInt64).toNat = 1120 := rfl
  obtain ⟨hAlloc, bg, sc0⟩ := CpiScratchBudget.alloc_frame (s := s) (reserve := 1208) rfl
    ⟨by omega, hi⟩ (UInt64.lt_iff_toNat_lt.mpr (by omega))
  have run := bind_det hAlloc run
  obtain ⟨s2, hOp, sc2, brIx2, _⟩ := bg.op_u64_seq sc0 1120 IxOp.withdrawCollateral qty (by decide)
  obtain ⟨sM, hM⟩ := writeMetasList_ok (withdrawBaseEntries s accs) (buf + 40) s2
  obtain ⟨sI, hI⟩ := writeInfosList_ok (withdrawBaseViews s accs) (buf + 280) sM
  have run := bind_det hOp (by simpa only [bind_assoc, u64_add_assoc, UInt64.reduceAdd] using run)
  have run := bind_det hM (metas7_bind (by simpa only [u64_add_assoc, UInt64.reduceAdd, bind_assoc] using run))
  have run := bind_det hI (infos7_bind (by simpa only [u64_add_assoc, UInt64.reduceAdd, bind_assoc] using run))
  have baseWindows : ∀ a ∈ withdrawBaseViews s accs, AccWindow a := fun a ha => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact windows k hk
  have mFit := bg.fit (k := 40) (w := 16 * (withdrawBaseEntries s accs).length) (by simp [withdrawBaseEntries])
  have iFit := bg.fit (k := 280) (w := 56 * (withdrawBaseViews s accs).length) (by simp [withdrawBaseViews])
  have scM := sc2.step_writeMetasList mFit hM
  have scI := scM.step_writeInfosList iFit hi baseWindows hI
  have mReady := MetasReady.of_write (Nat.le_trans mFit.2 hi) hM
  have iSpec := writeInfosList_accMem_spec (Nat.le_trans iFit.2 hi) baseWindows (scM.agreeAccMem hi) hI
  have mLen : (withdrawBaseEntries s accs).length = 7 := by simp [withdrawBaseEntries]
  have iLen : (withdrawBaseViews s accs).length = 7 := by simp [withdrawBaseViews]
  have mReadyI := mReady.preserve iSpec.2.2.2.2.2.2.2 (fun x hx hy => by
    unfold inSpanNat at hx hy
    rw [bg.off_toNat (k := 40) (by decide), h40, mLen] at hx
    rw [bg.off_toNat (k := 280) (by decide), h280, iLen] at hy
    omega)
  have mOut := (writeMetasList_ok_spec _ _ _ _ (Nat.lt_of_le_of_lt mFit.2 s.stackSp.toNat_lt) hM).2.2.2.2.2.2
  have payloadI := brIx2.preserveSpan2 bg (k2 := 40) (k3 := 280) (w1 := 9) (w2 := 16 * 7)
    (w3 := 56 * 7) (by decide) (by decide) (by decide) (by simp [u64ToLeBytes])
    (Or.inr (by decide)) (Or.inr (by decide)) (mLen ▸ mOut) (iLen ▸ iSpec.2.2.2.2.2.2.2)
  have hOpCfg : CpiStaging.CfgKept s s2 := by
    obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp hOp
    have h1' : CpiStaging.CfgKept { s with stackSp := buf } s1 := by
      cases h1
      exact ⟨rfl, rfl, rfl⟩
    exact (CpiStaging.CfgKept.storeU64 h2).trans (h1'.trans ⟨rfl, rfl, rfl⟩)
  have cfgI := (CpiStaging.CfgKept.writeInfosList _ _ hI).trans
    ((CpiStaging.CfgKept.writeMetasList _ _ hM).trans hOpCfg)
  exact ⟨buf, sI, bound, bg, scI, cfgI, mReadyI, ⟨Nat.le_trans iFit.2 hi, iSpec.2.2.2.2.2.2.1⟩,
    payloadI, by simpa only [u64_add_assoc, UInt64.reduceAdd,
      show ((1 : UInt8) != 0) = true from rfl, ite_true, gt_iff_lt] using run⟩
end Percolator.Verify.AbstractShareLedgerVaultWithdraw
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultWithdraw."
