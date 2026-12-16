import Percolator.Verify.TypedGovExecHelp
import Percolator.Verify.AbstractGovUnlockMidReads

/-!
# Constructive Fresh `lockPrefix` Helpers (`magic = 0 → GOV_ESCROW_MAGIC`)

Provides `lockMetas`, `lockIx`, `LockMidMeta`, `checkSplMint_bundle`, `checkSplAccount_on_pda`,
and `freshLock_writes_exec` for constructive execution of `GovernanceModule.lockPrefix`.
-/

namespace Percolator.Verify.AbstractGovFreshLockPrefix

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxBuilderAuto
open Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrims
open Percolator.Verify.TypedGovExecHelp

/-- Canonical 7-account meta list for `LockVoteCoins` (op 1). -/
def lockMetas (cfg : GovRealmCfg) (escrowKey ownerKey ownerTokKey : Pubkey) : List TxAccMeta :=
  mkMetas [
    (cfg.realmKey, false),
    (escrowKey, true),
    (ownerKey, false),
    (ownerTokKey, true),
    (cfg.mintKey, false),
    (cfg.vaultKey, true),
    (splTokenProgId, false)
  ]

/-- Canonical 9-byte instruction data `[1, amount : u64]` for `LockVoteCoins`. -/
def lockIx (amount : UInt64) : ByteArray := mkIxU8U64 1 amount

/-- Runtime metadata preserved across `derivePda` and fresh `VoteEscrow` initialization. -/
structure LockMidMeta (s0 mid : SvmState) : Prop where
  stackSp : mid.stackSp = STACK_MEM_HI - 104
  cpiHandler : mid.cpiHandler = defaultCpiHandler
  txDataAllocated : mid.txDataAllocated = 0
  callerProgramId : mid.callerProgramId = s0.callerProgramId
  callerSlotPrivileges : mid.callerSlotPrivileges = s0.callerSlotPrivileges
  cpiBaselineMem : mid.cpiBaselineMem = none
  linkedCalleeProgs : mid.linkedCalleeProgs = []

theorem checkSplMint_bundle {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {mIdx tIdx : Fin n} (ndm : b.nonDup mIdx = true) (ndt : b.nonDup tIdx = true)
    (hOwn : (b.acct mIdx).owner = b.key tIdx) (hSz : (b.acct mIdx).data.size = 82)
    (hInit : byteArrayRead (b.acct mIdx).data 45 = 1)
    (hNoFrz : byteArrayReadU32 (b.acct mIdx).data 46 = 0) :
    checkSplMint (b.slotPtr mIdx.val) (b.slotPtr tIdx.val) b.sPre = .ok () b.sPre := by
  have hB45 : b.sPre.readU8 (b.dataPtr mIdx.val + 45) = 1 :=
    (bundle_readDataU8 b ndm (off := 45) (by omega)).trans hInit
  have hU46 : b.sPre.readU32 (b.dataPtr mIdx.val + 46) = 0 :=
    (bundle_readDataU32 b ndm (off := 46) (by omega)).trans hNoFrz
  unfold checkSplMint
  apply bind_step (requireNonDup_bundle b ndm GErr.aliased)
  apply bind_step ((pubkeyEq_ok_iff _ _ true _ _).mpr
    ⟨by simp [(slotHeader b ndm).owner, (slotHeader b ndt).key, hOwn], rfl⟩)
  apply req_step rfl
  apply bind_step (slotHeader b ndm).dataLen
  apply req_step (by simp [hSz])
  apply bind_step (rfl : loadU8 (b.dataPtr mIdx.val) 45 b.sPre = .ok _ b.sPre)
  apply req_step (by simp [hB45])
  apply bind_step (rfl : loadU32 (b.dataPtr mIdx.val) 46 b.sPre = .ok _ b.sPre)
  simp [SolanaM.require, SolanaM.pure, hU46]

theorem checkSplAccount_on_pda {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {vIdx tIdx mIdx : Fin n} (ndv : b.nonDup vIdx = true) (ndt : b.nonDup tIdx = true)
    (ndm : b.nonDup mIdx = true) {s : SvmState} {authPtr : UInt64} {authKey : Pubkey}
    (hFr : MemStackOr b.sPre s (fun _ => False))
    (hOwn : (b.acct vIdx).owner = b.key tIdx) (hSz : (b.acct vIdx).data.size = 165)
    (hMint : byteArrayReadPubkey (b.acct vIdx).data 0 = b.key mIdx)
    (hInit : byteArrayRead (b.acct vIdx).data 108 = 1)
    (hAuth : byteArrayReadPubkey (b.acct vIdx).data 32 = authKey)
    (hNoDel : byteArrayReadU32 (b.acct vIdx).data 72 = 0)
    (hNoCls : byteArrayReadU32 (b.acct vIdx).data 129 = 0)
    (hAuthPtr : readPubkey s authPtr = authKey) :
    checkSplAccount (b.slotPtr vIdx.val) (b.slotPtr tIdx.val)
      (AccountView.keyPtr (b.slotPtr mIdx.val)) authPtr s = .ok () s := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hU : ∀ {base sz : UInt64}, SpanValid base sz → AccMemUnchanged b.sPre s base sz :=
    fun hv => hFr.accMemUnchanged hv fun _ _ => id
  have hKey : ∀ {i : Fin n}, b.nonDup i = true →
      readPubkey s (AccountView.keyPtr (b.slotPtr i.val)) = b.key i := fun nd =>
    (readPubkey_eq_of_memEqRange (Nat.le_of_lt (keyPtr_bounds b nd).2)
      (hU ⟨Nat.le_trans hSt (keyPtr_bounds b nd).1, (keyPtr_bounds b nd).2⟩)).symm.trans (slotHeader b nd).key
  have hIv := b.slot_info ndv
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hSpH : SpanValid (b.slotPtr vIdx.val) 88 := ⟨by omega, by omega⟩
  have hSpD : SpanValid (b.dataPtr vIdx.val) 165 := dataPtr_spanValid b ndv hSz
  have hVO : readPubkey s (AccountView.ownerPtr (b.slotPtr vIdx.val)) = b.key tIdx :=
    ((hU hSpH).readPubkey hSpH (off := ABI.accOwnerOffset) (by decide)).symm.trans
      ((slotHeader b ndv).owner.trans hOwn)
  have hDup : s.readU8 (b.slotPtr vIdx.val) = ABI.nonDupMarker :=
    (hFr _ fun h => h.elim (by omega) id).trans hIv.2.2.1
  have hLen : s.readU64 (b.slotPtr vIdx.val + ABI.accDataLenOffset) = 165 :=
    ((hU hSpH).readU64 hSpH (off := ABI.accDataLenOffset) (by decide)).symm.trans
      (by simpa [hSz] using hIv.2.2.2.2.2.2.1)
  have hD0 : readPubkey s (b.dataPtr vIdx.val) = b.key mIdx := by
    simpa [u64_add_0] using ((hU hSpD).readPubkey hSpD (off := 0) (by decide)).symm.trans
      ((bundle_readDataPubkey b ndv (off := 0) (by omega)).trans hMint)
  have hB108 : s.readU8 (b.dataPtr vIdx.val + 108) = 1 :=
    ((hU hSpD).readU8 hSpD (off := 108) (by decide)).symm.trans
      ((bundle_readDataU8 b ndv (off := 108) (by omega)).trans hInit)
  have hD32 : readPubkey s (b.dataPtr vIdx.val + 32) = authKey :=
    ((hU hSpD).readPubkey hSpD (off := 32) (by decide)).symm.trans
      ((bundle_readDataPubkey b ndv (off := 32) (by omega)).trans hAuth)
  have hU72 : s.readU32 (b.dataPtr vIdx.val + 72) = 0 :=
    ((hU hSpD).readU32 hSpD (off := 72) (by decide)).symm.trans
      ((bundle_readDataU32 b ndv (off := 72) (by omega)).trans hNoDel)
  have hU129 : s.readU32 (b.dataPtr vIdx.val + 129) = 0 :=
    ((hU hSpD).readU32 hSpD (off := 129) (by decide)).symm.trans
      ((bundle_readDataU32 b ndv (off := 129) (by omega)).trans hNoCls)
  have hUserOk : checkUserSplAccount (b.slotPtr vIdx.val) (b.slotPtr tIdx.val)
      (AccountView.keyPtr (b.slotPtr mIdx.val)) s = .ok () s := by
    unfold checkUserSplAccount
    apply bind_step (show AccountView.requireNonDup (b.slotPtr vIdx.val) GErr.aliased s = .ok () s by
      unfold AccountView.requireNonDup SolanaM.require rawLoadU8
      simp [Bind.bind, SolanaM.bind, SolanaM.pure, hDup])
    apply bind_step ((pubkeyEq_ok_iff _ _ true s s).mpr ⟨by simp [hVO, hKey ndt], rfl⟩)
    apply req_step rfl
    apply bind_step (show AccountView.dataLen (b.slotPtr vIdx.val) s = .ok 165 s from
      congrArg (SvmStep.ok · s) hLen)
    apply req_step rfl
    apply bind_step ((pubkeyEq_ok_iff _ _ true s s).mpr ⟨(decide_eq_true (hD0.trans (hKey ndm).symm)).symm, rfl⟩)
    apply req_step rfl
    apply bind_step (rfl : loadU8 (b.dataPtr vIdx.val) 108 s = .ok _ s)
    simp [SolanaM.require, SolanaM.pure, hB108]
  unfold checkSplAccount
  apply bind_step hUserOk
  apply bind_step ((pubkeyEq_ok_iff _ _ true s s).mpr ⟨(decide_eq_true (hD32.trans hAuthPtr.symm)).symm, rfl⟩)
  apply req_step rfl
  apply bind_step (rfl : loadU32 (b.dataPtr vIdx.val) 72 s = .ok _ s)
  apply req_step (by simp [hU72])
  apply bind_step (rfl : loadU32 (b.dataPtr vIdx.val) 129 s = .ok _ s)
  simp [SolanaM.require, SolanaM.pure, hU129]

theorem freshLock_writes_exec {sPre sPda : SvmState} {d1 k0 k2 amt : UInt64}
    {realmKey ownerKey : Pubkey}
    (hSp1 : SpanValid d1 VoteEscrow.size)
    (hD10 : spansDisjoint d1 VoteEscrow.size k0 32)
    (hD12 : spansDisjoint d1 VoteEscrow.size k2 32)
    (hk0Lo : STACK_MEM_HI.toNat ≤ k0.toNat) (hk0Fit : k0.toNat + 32 ≤ 2 ^ 64)
    (hk2Lo : STACK_MEM_HI.toNat ≤ k2.toNat) (hk2Fit : k2.toNat + 32 ≤ 2 ^ 64)
    (hk0 : readPubkey sPre k0 = realmKey) (hk2 : readPubkey sPre k2 = ownerKey)
    (hFrPda : MemStackOr sPre sPda (fun _ => False)) :
    ∃ s1 s2 s3 s4 mid,
      VoteEscrow.set_magic d1 GOV_ESCROW_MAGIC sPda = .ok () s1 ∧
      VoteEscrow.copy_realm d1 k0 s1 = .ok () s2 ∧
      VoteEscrow.copy_owner d1 k2 s2 = .ok () s3 ∧
      VoteEscrow.set_unlockSlot d1 0 s3 = .ok () s4 ∧
      VoteEscrow.set_amount d1 amt s4 = .ok () mid ∧
      mid.stackSp = sPda.stackSp ∧ mid.cpiHandler = sPda.cpiHandler ∧
      mid.txDataAllocated = sPda.txDataAllocated ∧ mid.callerProgramId = sPda.callerProgramId ∧
      mid.callerSlotPrivileges = sPda.callerSlotPrivileges ∧
      mid.cpiBaselineMem = sPda.cpiBaselineMem ∧ mid.linkedCalleeProgs = sPda.linkedCalleeProgs ∧
      MemStackOr sPre mid (inSpan d1 VoteEscrow.size) ∧
      VoteEscrow.read mid d1 =
        { magic := GOV_ESCROW_MAGIC, realm := realmKey, owner := ownerKey, amount := amt, unlockSlot := 0 } := by
  have h88 : VoteEscrow.size.toNat = 88 := rfl
  have h8 : VoteEscrow.realmOff.toNat = 8 := rfl
  have h40 : VoteEscrow.ownerOff.toNat = 40 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hS := hSp1.2
  have haR := u64_add_toNat_noWrap (a := d1) (b := VoteEscrow.realmOff) (by omega)
  have haO := u64_add_toNat_noWrap (a := d1) (b := VoteEscrow.ownerOff) (by omega)
  have hDisjR : spansDisjoint (d1 + VoteEscrow.realmOff) 32 k0 32 := by
    unfold spansDisjoint at hD10 ⊢
    omega
  have hDisjO : spansDisjoint (d1 + VoteEscrow.ownerOff) 32 k2 32 := by
    unfold spansDisjoint at hD12 ⊢
    omega
  let s1 := sPda.writeU32 (d1 + VoteEscrow.magicOff) GOV_ESCROW_MAGIC
  let s2 := writePubkey s1 (d1 + VoteEscrow.realmOff) (readPubkey s1 k0)
  let s3 := writePubkey s2 (d1 + VoteEscrow.ownerOff) (readPubkey s2 k2)
  let s4 := s3.writeU64 (d1 + VoteEscrow.unlockSlotOff) 0
  let mid := s4.writeU64 (d1 + VoteEscrow.amountOff) amt
  have hs2 : VoteEscrow.copy_realm d1 k0 s1 = .ok () s2 :=
    (pubkeyCopy_ok_iff _ _ _ _ hDisjR (by omega) hk0Fit).mpr rfl
  have hs3 : VoteEscrow.copy_owner d1 k2 s2 = .ok () s3 :=
    (pubkeyCopy_ok_iff _ _ _ _ hDisjO (by omega) hk2Fit).mpr rfl
  have hFr1 : MemStackOr sPre s1 (inSpan d1 VoteEscrow.size) :=
    memStackOr_trans_same (hFrPda.weaken fun _ => False.elim) (memStackOr_writeU32_in hSp1 (by decide))
  have hFr2 : MemStackOr sPre s2 (inSpan d1 VoteEscrow.size) :=
    memStackOr_trans_same hFr1 (memStackOr_writePubkey_in hSp1 (by decide))
  have hFr5 : MemStackOr sPre mid (inSpan d1 VoteEscrow.size) :=
    memStackOr_trans_same hFr2 (memStackOr_trans_same (memStackOr_writePubkey_in hSp1 (by decide))
      (memStackOr_trans_same (memStackOr_writeU64_in hSp1 (by decide)) (memStackOr_writeU64_in hSp1 (by decide))))
  have hKey : ∀ {st : SvmState} {k : UInt64}, MemStackOr sPre st (inSpan d1 VoteEscrow.size) →
      STACK_MEM_HI.toNat ≤ k.toNat → k.toNat + 32 ≤ 2 ^ 64 → spansDisjoint d1 VoteEscrow.size k 32 →
      readPubkey st k = readPubkey sPre k := fun hfr hLo hFit hDj =>
    readPubkey_eq_of_mem_agree hFit fun x hx => hfr x fun hBad => by
      unfold spansDisjoint at hDj
      unfold inSpanNat at hx
      rcases hBad with h | ⟨h1, h2⟩
      all_goals omega
  have hR1 : VoteEscrow.read s1 d1 = { VoteEscrow.read sPda d1 with magic := GOV_ESCROW_MAGIC } :=
    VoteEscrow.set_magic_read d1 GOV_ESCROW_MAGIC hSp1
      (show VoteEscrow.set_magic d1 GOV_ESCROW_MAGIC sPda = .ok () s1 from rfl)
  have hR2 := (VoteEscrow.read_after_copy_realm d1 k0 s1 s2 hSp1 hDisjR hk0Fit hs2).1
  have hR3 := (VoteEscrow.read_after_copy_owner d1 k2 s2 s3 hSp1 hDisjO hk2Fit hs3).1
  have hR4 : VoteEscrow.read s4 d1 = { VoteEscrow.read s3 d1 with unlockSlot := 0 } :=
    VoteEscrow.set_unlockSlot_read d1 0 hSp1 (show VoteEscrow.set_unlockSlot d1 0 s3 = .ok () s4 from rfl)
  have hR5 : VoteEscrow.read mid d1 = { VoteEscrow.read s4 d1 with amount := amt } :=
    VoteEscrow.set_amount_read d1 amt hSp1 (show VoteEscrow.set_amount d1 amt s4 = .ok () mid from rfl)
  refine ⟨s1, s2, s3, s4, mid, rfl, hs2, hs3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hFr5, ?_⟩
  rw [hR5, hR4, hR3, hR2, hR1, hKey hFr2 hk2Lo hk2Fit hD12, hKey hFr1 hk0Lo hk0Fit hD10, hk0, hk2]

end Percolator.Verify.AbstractGovFreshLockPrefix

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovFreshLockPrefix."
