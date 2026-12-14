import Percolator.Verify.TypedVaultQueueLiveQueueOp
import Percolator.Verify.TypedVaultAmmRewards
import LeanSVM.Verify.Hygiene

/-!
Helper lemmas and slot-1 receipt commit readback for Phase 1 `RequestWithdrawVault` (Issue #152).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueReqAux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedVaultAmmRewards Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultQueueLiveMath

theorem pvNavCtx_frame {n perc ctx : Ptr} {s u : SvmState}
    (hRm : 24 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCtx : pvNavCtx n perc s = .ok ctx u) :
    SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 24 := by
  unfold pvNavCtx withNavCtx at hCtx
  split at hCtx
  all_goals
    svm_symexec hCtx
    exact ⟨by svm_frame_close, hstack.mono (by decide)⟩

theorem req_ix_len_ge_9 {input : Ptr} {s t : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (hParse : Input.parseIxOnly input s = .ok (n, vault, ix, pid) s)
    (hRun : handleRequestWithdrawVault input s = .ok () t) : 9 ≤ ix.len.toNat := by
  unfold handleRequestWithdrawVault at hRun
  obtain ⟨_, u1, h1, hTail⟩ := (bind_ok_iff ..).mp hRun
  rw [hParse] at h1
  cases h1
  obtain ⟨_, u2, h2, _⟩ := (bind_ok_iff ..).mp hTail
  have hReq := (require_ok_iff ..).mp h2 |>.1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq
  exact UInt64.le_iff_toNat_le.mp hReq.2

theorem readU64_eq_of_accMem {s1 s2 : SvmState} {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + 8 ≤ UInt64.size)
    (hEq : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → s2.mem x = s1.mem x) :
    s2.readU64 p = s1.readU64 p :=
  readU64_eq_of_memEqRange hHi (fun x hx => hEq x (by
    unfold inSpan at hx
    omega))

theorem readPubkey_eq_of_accMem {s1 s2 : SvmState} {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + 32 ≤ UInt64.size)
    (hEq : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → s2.mem x = s1.mem x) :
    readPubkey s2 p = readPubkey s1 p :=
  readPubkey_eq_of_memEqRange hHi (fun x hx => hEq x (by
    unfold inSpan at hx
    omega))

theorem bundle_key_of_meta {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid k : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas sg ix pid n) (i : Fin n)
    (hM : (metas[i.val]?).map TxAccMeta.key = some k) : b.key i = k := by
  have hLt : i.val < metas.length := Nat.lt_of_lt_of_le i.isLt b.hLen
  rw [List.getElem?_eq_getElem hLt, Option.map_some, Option.some.injEq] at hM
  exact hM

/-- Read back slot 1 (`rKey`) after `handleRequestWithdrawVault`: proves `rKey` remains a
`ProtectedVaultReceipt` and provides `byteArrayReadU64` readback for all receipt fields. -/
theorem req_slot1_readback {cfg : VaultLpConfig} {rKey lpOwner : Pubkey}
    {c0 : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (b : TxSlotBundle c0 metas sg ix cfg.vaultProgId 5)
    (nd0 : b.nonDup 0 = true) (nd1 : b.nonDup 1 = true)
    (hBK0 : b.key 0 = cfg.vaultKey) (hBK1 : b.key 1 = rKey)
    (hLive0 : VaultLiveBound cfg c0)
    (hRec0 : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c0)
    (hRWr : (serializeTxWithCpi c0 metas sg ix cfg.vaultProgId hCpi).readU8
      (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0)
    (hRMag : (serializeTxWithCpi c0 metas sg ix cfg.vaultProgId hCpi).readU32
      (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC)
    (hFr : MemStackOr (serializeTxWithCpi c0 metas sg ix cfg.vaultProgId hCpi) post
      (fun x => inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8 x ∨
        inSpan (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) 64 x)) :
    let c1 := commitTx c0 metas sg post
    c1.accts rKey = some (c1.acctOrEmpty rKey) ∧
    ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c1 ∧
    (∀ (off : UInt64), off.toNat + 8 ≤ PvRecOff.size.toNat →
      byteArrayReadU64 (c1.acctOrEmpty rKey).data off.toNat =
        post.readU64 (b.dataPtr 1 + off)) := by
  let s0 := serializeTxWithCpi c0 metas sg ix cfg.vaultProgId hCpi
  obtain ⟨va, hva, _, hVSz, _⟩ := hLive0.1.1
  obtain ⟨ra, hra, rOwn, hRSz, _, hRVltC⟩ := hRec0.1
  have hI0 := b.slot_info nd0
  have hI1 := b.slot_info nd1
  simp only [Fin.val_zero] at hI0
  simp only [Fin.val_one] at hI1
  have hA0 : b.acct 0 = va := by
    simp only [TxSlotBundle.acct, hBK0, AgaveAuto.acctOrEmpty_eq_of_lookup hva]
  have hA1 : b.acct 1 = ra := by
    simp only [TxSlotBundle.acct, hBK1, AgaveAuto.acctOrEmpty_eq_of_lookup hra]
  have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hDP1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
  have hStHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hDisjSlot := slotDisjoint (b := b) (i := 0) (j := 1) (by decide) nd0 nd1
  unfold SlotDisjoint at hDisjSlot
  simp only [Fin.val_zero, Fin.val_one] at hDisjSlot
  have hPend0 : (b.dataPtr 0 + PvOff.totalPendingShares).toNat = (b.slotPtr 0).toNat + 88 + 296 := by
    rw [u64_add_toNat_noWrap (by
      have : PvOff.totalPendingShares.toNat = 296 := by decide
      rw [hA0, hVSz] at hI0
      have : PvOff.size.toNat = 304 := by decide
      omega), hDP0]
    rfl
  have hRSz' : ra.data.size = PvRecOff.size.toNat := hRSz
  have hRPend1 : (b.dataPtr 1 + PvRecOff.pendingWithdrawShares).toNat =
      (b.slotPtr 1).toNat + 88 + PvRecOff.pendingWithdrawShares.toNat := by
    rw [u64_add_toNat_noWrap (by
      have : PvRecOff.pendingWithdrawShares.toNat + 64 ≤ PvRecOff.size.toNat := by decide
      rw [hA1, hRSz'] at hI1
      omega)]
    exact congrArg (· + PvRecOff.pendingWithdrawShares.toNat) hDP1
  have hCleanSlot1 : ∀ (x : Ptr), (b.slotPtr 1).toNat ≤ x.toNat →
      x.toNat < (b.slotPtr 1).toNat + 88 + PvRecOff.pendingWithdrawShares.toNat →
      post.mem x = s0.mem x := by
    intro x hLo hHi
    exact hFr x (by
      rintro (hSt | hV | hR)
      · omega
      · unfold inSpan at hV
        rw [hPend0] at hV
        rw [hA0, hVSz, hA1, hRSz'] at hDisjSlot
        have : PvOff.size.toNat = 304 := by decide
        have : PvRecOff.pendingWithdrawShares.toNat ≤ PvRecOff.size.toNat := by decide
        have : (8 : UInt64).toNat = 8 := rfl
        rcases hDisjSlot with h01 | h10
        · omega
        · omega
      · unfold inSpan at hR
        rw [hRPend1] at hR
        omega)
  have hWr1 : WritableSlot b 1 := ⟨nd1, (b.slot_info nd1).2.2.2.2.2.2.2.2.1.mp (by
    change (serializeTx c0 metas sg ix cfg.vaultProgId).mem _ ≠ 0 at hRWr
    exact hRWr)⟩
  have hHdr1 : AccMemUnchanged b.sPre post (b.slotPtr 1) 88 := by
    intro x hx
    unfold inSpan at hx
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hEq := hCleanSlot1 x hx.1 (by omega)
    have hEq2 : post.mem x = b.sPre.mem x := by
      simpa only [TxSlotBundle.sPre, s0, serializeTxWithCpi_mem] using hEq
    exact hEq2.symm
  have rb1 := (TxCommitFrame.readback_of_header hWr1 hHdr1).1
  have hRec1Lk : (commitTx c0 metas sg post).accts rKey =
      some ((commitTx c0 metas sg post).acctOrEmpty rKey) := hBK1 ▸ rb1.lookup
  have hRec1Own : ((commitTx c0 metas sg post).acctOrEmpty rKey).owner = cfg.vaultProgId := by
    rw [← hBK1, rb1.owner_eq, hA1, rOwn]
  have hRec1Sz : ((commitTx c0 metas sg post).acctOrEmpty rKey).data.size = PvRecOff.size.toNat := by
    rw [← hBK1, rb1.data_size_eq, hA1, hRSz']
  have hSpan1Lt : (b.dataPtr 1).toNat + PvRecOff.size.toNat < 2 ^ 64 := by
    have hU : UInt64.size = 2 ^ 64 := rfl
    have h := rb1.span_valid.2
    rw [hA1, hRSz'] at h
    simp only [Fin.val_one] at h
    omega
  have hRClean : ∀ (off width : UInt64), off.toNat + width.toNat ≤ PvRecOff.pendingWithdrawShares.toNat →
      ∀ x, inSpan (b.dataPtr 1 + off) width x → post.mem x = s0.mem x := by
    intro off width hOff x hx
    unfold inSpan at hx
    have hAdd1 : (b.dataPtr 1 + off).toNat = (b.slotPtr 1).toNat + 88 + off.toNat := by
      have : PvRecOff.pendingWithdrawShares.toNat ≤ PvRecOff.size.toNat := by decide
      rw [u64_add_toNat_noWrap (by omega)]
      exact congrArg (· + off.toNat) hDP1
    rw [hAdd1] at hx
    exact hCleanSlot1 x (by omega) (by omega)
  have hMag1 : byteArrayReadU32 ((commitTx c0 metas sg post).acctOrEmpty rKey).data 0 = MAGIC_PVREC := by
    rw [← hBK1, rb1.data_eq, byteArrayReadU32_readByteArray _ _ _ _
      (by rw [hA1, hRSz']
          decide) (by rw [hA1, hRSz']
                      simp only [Fin.val_one]
                      exact hSpan1Lt)]
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have hP : PvRecOff.size.toNat = 152 := by decide
    have hU : UInt64.size = 2 ^ 64 := rfl
    have hEq := readU32_eq_of_memEqRange (by
      have h := u64_add_toNat_noWrap (a := b.dataPtr 1) (b := 0) (by omega)
      omega) (hRClean 0 4 (by decide))
    simpa only [Fin.val_one, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hEq.trans hRMag
  have hReadPk1 : ∀ (off : UInt64), off.toNat + 32 ≤ PvRecOff.pendingWithdrawShares.toNat →
      byteArrayReadPubkey ((commitTx c0 metas sg post).acctOrEmpty rKey).data off.toNat =
        byteArrayReadPubkey ra.data off.toNat := by
    intro off hOff
    have hFit : off.toNat + 32 ≤ PvRecOff.size.toNat := by
      have : PvRecOff.pendingWithdrawShares.toNat ≤ PvRecOff.size.toNat := by decide
      omega
    rw [← hBK1, rb1.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _
      (by rw [hA1, hRSz']
          exact hFit) (by rw [hA1, hRSz']
                          simp only [Fin.val_one]
                          exact hSpan1Lt)]
    have hAdd : (b.dataPtr 1 + off).toNat + 32 ≤ UInt64.size := by
      have hU : UInt64.size = 2 ^ 64 := rfl
      have := u64_add_toNat_noWrap (a := b.dataPtr 1) (b := off) (by omega)
      omega
    have hEq := readPubkey_eq_of_memEqRange hAdd (hRClean off 32 (by
      have : (32 : UInt64).toNat = 32 := rfl
      omega))
    simp only [Fin.val_one, UInt64.ofNat_toNat]
    rw [hEq, show readPubkey s0 (b.dataPtr 1 + off) = readPubkey b.sPre (b.dataPtr 1 + off) from
      serializeTxWithCpi_readPubkey ..]
    exact ChainLiveness.serializeTx_slot_readPubkey_at c0 metas sg ix cfg.vaultProgId b.hB
      (Nat.lt_of_lt_of_le (by decide : 1 < 5) b.hLen) (b.hNonDup 1 nd1) (hBK1 ▸ hra) off
      (by rw [hRSz']
          exact hFit)
  have hVlt1 : byteArrayReadPubkey ((commitTx c0 metas sg post).acctOrEmpty rKey).data
      PvRecOff.vault.toNat = cfg.vaultKey :=
    (hReadPk1 PvRecOff.vault (by decide)).trans hRVltC
  have hOwn1 : byteArrayReadPubkey ((commitTx c0 metas sg post).acctOrEmpty rKey).data
      PvRecOff.owner.toNat = lpOwner := by
    obtain ⟨r2, hr2, _, hROwnC⟩ := hRec0.2
    cases Option.some.inj (hra.symm.trans hr2)
    exact (hReadPk1 PvRecOff.owner (by decide)).trans hROwnC
  refine ⟨hRec1Lk, ⟨⟨_, hRec1Lk, hRec1Own, hRec1Sz, hMag1, hVlt1⟩,
    ⟨_, hRec1Lk, by rw [hRec1Sz]
                    decide, hOwn1⟩⟩, fun off hOff => ?_⟩
  rw [← hBK1, rb1.data_eq,
    byteArrayReadU64_readByteArray _ _ _ _ (by rw [hA1, hRSz']
                                               exact hOff) (by simp only [Fin.val_one]
                                                               omega)]
  simp only [Fin.val_one, UInt64.ofNat_toNat]

#print axioms pvNavCtx_frame
#print axioms req_slot1_readback

end Percolator.Verify.TypedVaultQueueReqAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueReqAux."
