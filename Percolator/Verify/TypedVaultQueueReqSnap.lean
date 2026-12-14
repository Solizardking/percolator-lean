import Percolator.Verify.TypedVaultQueueReqNav
import LeanSVM.Verify.Hygiene

/-!
Phase 1 (`RequestWithdrawVault`, Op 5) compiled snapshot theorem (Issue #152, Deliverable 3A).
Proves `VaultLiveBound`, `vaultTotalShares`, `vaultCapNav`, `slot`, `ProtectedVaultReceipt`,
`pendingWithdrawShares`, `withdrawRequestSlot`, `withdrawUnlockSlot`, and `exitCapPayout`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueReqSnap

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedVaultAmmRewards Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedVaultQueueLiveMath
open Percolator.Verify.TypedVaultQueueLiveQueueOp Percolator.Verify.TypedVaultQueueCpiWdKeys
open Percolator.Verify.TypedVaultQueueReqAux Percolator.Verify.TypedVaultQueueReqNav

/-- **Phase 1 Snapshot Theorem (`vault_request_withdraw_snapshot`):**
Compiled `PercolatorVault.dispatch` Op 5 (`RequestWithdrawVault`) by LP A preserves
`VaultLiveBound`, `vaultTotalShares`, `vaultCapNav`, and `slot`, and commits LP A's exact
`pendingWithdrawShares`, `withdrawRequestSlot`, `withdrawUnlockSlot`, and `exitCapPayout`. -/
theorem vault_request_withdraw_snapshot {cfg : VaultLpConfig} {rKey lpOwner : Pubkey}
    {c0 : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c0 metas sg ix) (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 5)
    (hK0 : (metas[0]?).map TxAccMeta.key = some cfg.vaultKey)
    (hK1 : (metas[1]?).map TxAccMeta.key = some rKey)
    (hLive0 : VaultLiveBound cfg c0)
    (hRec0 : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c0)
    (hRun : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c0 metas sg ix cfg.vaultProgId hCpi) = .ok () post) :
    let c1 := commitTx c0 metas sg post
    let req := byteArrayReadU64 ix 1
    VaultLiveBound cfg c1 ∧
    vaultTotalShares c1 cfg.vaultKey = vaultTotalShares c0 cfg.vaultKey ∧
    vaultCapNav c1 cfg.lpPflKey = vaultCapNav c0 cfg.lpPflKey ∧
    c1.slot = c0.slot ∧
    0 < req.toNat ∧
    ∃ rec1, c1.accts rKey = some rec1 ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c1 ∧
      byteArrayReadU64 rec1.data PvRecOff.pendingWithdrawShares.toNat = req ∧
      byteArrayReadU64 rec1.data PvRecOff.withdrawRequestSlot.toNat = c0.slot ∧
      (byteArrayReadU64 rec1.data PvRecOff.withdrawUnlockSlot.toNat).toNat =
        c0.slot.toNat +
          (byteArrayReadU64 (c0.acctOrEmpty cfg.vaultKey).data PvOff.withdrawDelaySlots.toNat).toNat ∧
      (byteArrayReadU64 rec1.data PvRecOff.exitCapPayout.toNat).toNat =
        req.toNat * vaultCapNav c0 cfg.lpPflKey / vaultTotalShares c0 cfg.vaultKey := by
  let s0 := serializeTxWithCpi c0 metas sg ix cfg.vaultProgId hCpi
  have hQBound := vault_queue_dispatch_preserves_bound (hCpi := hCpi) bounds
    (Or.inr (Or.inl hOp)) hLive0
  have hExecEq : executeChainTxnWithCpi c0 cfg.vaultProgId PercolatorVault.dispatch metas sg ix hCpi =
      commitTx c0 metas sg post := by
    unfold executeChainTxnWithCpi
    simp only [hRun]
  rw [hExecEq] at hQBound
  have valid := serializeTxWithCpi_valid_input_of_bounds c0 metas sg ix cfg.vaultProgId hCpi bounds
  have hOpRead := ChainLiveness.serializeTx_ix_readU8 c0 metas sg ix cfg.vaultProgId bounds 0 hIx
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hOp] at hOpRead
  have hReqRun : handleRequestWithdrawVault ACC_MEM_LO s0 = .ok () post :=
    vault_dispatch_request_run valid.parseIxOnly_valid hOpRead hRun
  have hRoom : 272 ≤ s0.stackSp.toNat := by
    change 272 ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨n, vault, receipt, owner, pfl, perc, ixS, pid, hP, c1, c2, c3, c4, hCnt, hMks,
    hRWr, _, _, _, _, _, hRMag, _, hEff⟩ := vault_request_effect hRoom (Nat.le_refl _) hReqRun
  obtain ⟨n', vault', ixS', pid', receipt', owner', pfl', perc', mCtx, sC, pre, navOut,
    totCap, navDep, hP', c1', c2', c3', c4', _, hReqPos, _, _, hClk, hCtx, hNav, hSnap⟩ :=
    compiled_pv_requestWithdraw_locks_timer_and_cap (by
      change 200 < STACK_MEM_HI.toNat
      decide) (Nat.le_refl _) hReqRun
  rw [hP] at hP'
  cases hP'
  rw [c1] at c1'
  cases c1'
  rw [c2] at c2'
  cases c2'
  rw [c3] at c3'
  cases c3'
  rw [c4] at c4'
  cases c4'
  rw [valid.parseIxOnly_valid] at hP
  cases hP
  have hLen5 : 5 ≤ (txAccSpecs c0 metas sg).length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at hCnt
    exact hCnt
  rw [valid.nextCursor_at (by omega)] at c1
  cases c1
  rw [valid.nextCursor_at (by omega)] at c2
  cases c2
  rw [valid.nextCursor_at (by omega)] at c3
  cases c3
  rw [valid.nextCursor_at (by omega)] at c4
  cases c4
  let b : TxSlotBundle c0 metas sg ix cfg.vaultProgId 5 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using hLen5
    hNonDup := fun i _ => by
      apply nonDup_of_marker_on_validInput valid
      apply hMks
      have hc : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
      rcases hc with h | h | h | h | h
      all_goals simp [h] }
  have hBK0 : b.key 0 = cfg.vaultKey := bundle_key_of_meta b 0 hK0
  have hBK1 : b.key 1 = rKey := bundle_key_of_meta b 1 hK1
  have hIxGe9 : 9 ≤ ix.size := by
    have h9 := req_ix_len_ge_9 valid.parseIxOnly_valid hReqRun
    have hIxLt64 : ix.size < 2 ^ 64 := by
      have := bounds.2.2
      omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt64] at h9
    exact h9
  let ixPtr := afterAccsPtr ACC_MEM_LO (txAccSpecs c0 metas sg) + 8
  have hReqEq : s0.readU64 (ixPtr + 1) = byteArrayReadU64 ix 1 := by
    rw [serializeTxWithCpi_readU64 c0 metas sg ix cfg.vaultProgId hCpi (ixPtr + 1)]
    exact serializeTx_ix_readU64 bounds (AccMemUnchanged.refl _ _ _) (off := 1) hIxGe9
  have hSpClk := withdraw_clk_frame (s0 := s0) rfl hClk
  have hStackHiVal : 512 ≤ STACK_MEM_HI.toNat := by decide
  obtain ⟨hCtxFr, hCtxSt⟩ := pvNavCtx_frame (by omega) hSpClk.2.1 hCtx
  have hPreLo : STACK_MEM_HI.toNat - 64 ≤ pre.stackSp.toNat := by
    have := hCtxSt.1
    omega
  have hPreRoom : 192 ≤ pre.stackSp.toNat ∧ pre.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    ⟨by omega, by have := hCtxSt.2
                  omega⟩
  obtain ⟨_, hNavSt⟩ := vault_nav_stack hPreRoom.1 hPreRoom.2 hNav
  have hNavSp8 : 8 ≤ navOut.stackSp.toNat := by
    have := hNavSt.1
    omega
  have hAccEq : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → pre.mem x = s0.mem x := fun x hx => by
    have hStHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact (hCtxFr.1 x (Or.elim · (by omega) False.elim)).trans
      (hSpClk.2.2 x (Or.elim · (by omega) False.elim))
  obtain ⟨va, hva, _, hVSz, _⟩ := hLive0.1.1
  obtain ⟨ra, hra, _, hRSz, _, _⟩ := hRec0.1
  have hRSz' : ra.data.size = PvRecOff.size.toNat := hRSz
  have hI0 := b.slot_info (i := 0) rfl
  have hI1 := b.slot_info (i := 1) rfl
  simp only [Fin.val_zero] at hI0
  simp only [Fin.val_one] at hI1
  have hA0 : b.acct 0 = va := by
    simp only [TxSlotBundle.acct, hBK0, AgaveAuto.acctOrEmpty_eq_of_lookup hva]
  have hA1 : b.acct 1 = ra := by
    simp only [TxSlotBundle.acct, hBK1, AgaveAuto.acctOrEmpty_eq_of_lookup hra]
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  have hVSpan : SpanValid (b.dataPtr 0) PvOff.size := by
    have hDP : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
    have hStHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact ⟨by omega, by rw [hA0, hVSz] at hI0
                        omega⟩
  have hRSpan : SpanValid (b.dataPtr 1) PvRecOff.size := by
    have hDP : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
    have hStHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact ⟨by omega, by rw [hA1, hRSz'] at hI1
                        omega⟩
  have hDisj01 : spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size :=
    b.lift_disj_data (by decide : (0 : Fin 5) ≠ 1) rfl rfl
      (by rw [hA0, hVSz]
          exact Nat.le_refl _)
      (by rw [hA1, hRSz']
          exact Nat.le_refl _)
  have hHdrHi : STACK_MEM_HI.toNat ≤ (b.slotPtr 0 + ABI.accIsWritableOffset).toNat := by
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hWrOff : ABI.accIsWritableOffset.toNat = 2 := by decide
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  obtain ⟨_, hFr, _, _⟩ := hEff hVSpan hRSpan hDisj01 hHdrHi
  have hLt0 : 0 < metas.length := Nat.lt_of_lt_of_le (by decide : 0 < 5) b.hLen
  have hva0 : c0.accts (metas[0]'hLt0).key = some va := by
    have hEq : (metas[0]'hLt0).key = cfg.vaultKey := hBK0
    rwa [hEq]
  have hTotCapEq : totCap.toNat = vaultCapNav c0 cfg.lpPflKey :=
    req_totCap_eq b rfl rfl hBK0 hLive0 hPreRoom hAccEq hNav
  obtain ⟨hRec1Lk, hRec1Prot, hR64⟩ :=
    req_slot1_readback b rfl rfl hBK0 hBK1 hLive0 hRec0 hRWr hRMag hFr
  obtain ⟨hPendW, hReqSlW, hUnlW, hCap0W, hCapPosW⟩ := hSnap hRSpan hVSpan
  have hDelS0 : s0.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots) =
      byteArrayReadU64 (c0.acctOrEmpty cfg.vaultKey).data PvOff.withdrawDelaySlots.toNat := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hva,
      serializeTxWithCpi_readU64 c0 metas sg ix cfg.vaultProgId hCpi
        (b.dataPtr 0 + PvOff.withdrawDelaySlots)]
    exact ChainLiveness.serializeTx_slot_readU64_at c0 metas sg ix cfg.vaultProgId bounds
      hLt0 (b.hNonDup 0 rfl) hva0 PvOff.withdrawDelaySlots (by rw [hVSz]
                                                               decide)
  have hTotS0 : (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat =
      vaultTotalShares c0 cfg.vaultKey := by
    unfold vaultTotalShares
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hva,
      serializeTxWithCpi_readU64 c0 metas sg ix cfg.vaultProgId hCpi
        (b.dataPtr 0 + PvOff.totalShares)]
    exact congrArg UInt64.toNat (ChainLiveness.serializeTx_slot_readU64_at c0 metas sg ix
      cfg.vaultProgId bounds hLt0 (b.hNonDup 0 rfl) hva0 PvOff.totalShares
      (by rw [hVSz]
          decide))
  refine ⟨hQBound.1, hQBound.2.1, hQBound.2.2, rfl, hReqEq ▸ hReqPos,
    (commitTx c0 metas sg post).acctOrEmpty rKey, hRec1Lk, hRec1Prot, ?_, ?_, ?_, ?_⟩
  · rw [hR64 PvRecOff.pendingWithdrawShares (by decide)]
    exact hPendW.trans hReqEq
  · rw [hR64 PvRecOff.withdrawRequestSlot (by decide)]
    exact hReqSlW
  · rw [hR64 PvRecOff.withdrawUnlockSlot (by decide)]
    have hU : (post.readU64 (b.dataPtr 1 + PvRecOff.withdrawUnlockSlot)).toNat =
        c0.slot.toNat + (s0.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots)).toNat := hUnlW
    rw [hU, hDelS0]
  · rw [hR64 PvRecOff.exitCapPayout (by decide)]
    by_cases hTC0 : totCap = 0
    · have h0 : (post.readU64 (b.dataPtr 1 + PvRecOff.exitCapPayout)).toNat = 0 := hCap0W hTC0
      rw [h0, ← hTotCapEq, hTC0, UInt64.toNat_zero, Nat.mul_zero, Nat.zero_div]
    · have hP : (post.readU64 (b.dataPtr 1 + PvRecOff.exitCapPayout)).toNat =
          (s0.readU64 (ixPtr + 1)).toNat * totCap.toNat /
            (s0.readU64 (b.dataPtr 0 + PvOff.totalShares)).toNat := hCapPosW hTC0 hNavSp8
      rw [hP, hReqEq, hTotCapEq, hTotS0]

#print axioms vault_request_withdraw_snapshot

end Percolator.Verify.TypedVaultQueueReqSnap

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueReqSnap."
