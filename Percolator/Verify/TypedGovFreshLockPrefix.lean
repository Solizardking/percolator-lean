import Percolator.Verify.TypedGovExecHelp
import Percolator.Verify.AbstractGovUnlockMidReads

/-!
# Constructive Fresh `lockPrefix` Helpers (`magic = 0 → GOV_ESCROW_MAGIC`)

Provides `lockMetas`, `lockIx`, `LockMidMeta`, `checkSplMint_bundle`, `checkSplAccount_on_pda`,
and `freshLock_writes_exec` for constructive execution of `GovernanceModule.lockPrefix`.
-/

namespace Percolator.Verify.TypedGovFreshLockPrefix

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrims
open Percolator.Verify.TypedGovPdaBuf Percolator.Verify.TypedGovPdaExec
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
  have hm := slotHeader b ndm
  have ht := slotHeader b ndt
  have hPk : pubkeyEq (AccountView.ownerPtr (b.slotPtr mIdx.val))
      (AccountView.keyPtr (b.slotPtr tIdx.val)) b.sPre = .ok true b.sPre :=
    (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨by simp [hm.owner, ht.key, hOwn], rfl⟩
  have hB45 : b.sPre.readU8 (b.dataPtr mIdx.val + 45) = 1 :=
    (bundle_readDataU8 b ndm (off := 45) (by omega)).trans hInit
  have hU46 : b.sPre.readU32 (b.dataPtr mIdx.val + 46) = 0 :=
    (bundle_readDataU32 b ndm (off := 46) (by omega)).trans hNoFrz
  unfold checkSplMint
  apply bind_step (requireNonDup_bundle b ndm GErr.aliased)
  apply bind_step hPk
  apply req_step rfl
  apply bind_step hm.dataLen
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
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = b.sPre.mem x := fun x hx =>
    hFr x fun hBad => hBad.elim (fun hLt => by omega) False.elim
  have hPkEq : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      readPubkey s p = readPubkey b.sPre p := fun p hlo hhi =>
    readPubkey_eq_of_mem_agree hhi fun x hx => hMem x (by
      unfold inSpanNat at hx
      omega)
  have hU64Eq : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      s.readU64 p = b.sPre.readU64 p := fun p hlo hhi =>
    readU64_eq_of_memEqRange hhi fun x hx => hMem x (by
      unfold inSpan at hx
      omega)
  have hU32Eq : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 →
      s.readU32 p = b.sPre.readU32 p := fun p hlo hhi =>
    readU32_eq_of_memEqRange hhi fun x hx => hMem x (by
      unfold inSpan at hx
      omega)
  have hIv := b.slot_info ndv
  have hLoV := hIv.1
  have hHiV := hIv.2.1
  have hDv : (b.dataPtr vIdx.val).toNat = (b.slotPtr vIdx.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hVO : readPubkey s (AccountView.ownerPtr (b.slotPtr vIdx.val)) = b.key tIdx := by
    have h40 : (AccountView.ownerPtr (b.slotPtr vIdx.val)).toNat = (b.slotPtr vIdx.val).toNat + 40 := by
      rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by
        rw [show ABI.accOwnerOffset.toNat = 40 from rfl]
        omega), show ABI.accOwnerOffset.toNat = 40 from rfl]
    exact (hPkEq _ (by omega) (by omega)).trans ((slotHeader b ndv).owner.trans hOwn)
  have hTK : readPubkey s (AccountView.keyPtr (b.slotPtr tIdx.val)) = b.key tIdx :=
    (hPkEq _ (keyPtr_bounds b ndt).1 (by
      have := (keyPtr_bounds b ndt).2
      omega)).trans (slotHeader b ndt).key
  have hMK : readPubkey s (AccountView.keyPtr (b.slotPtr mIdx.val)) = b.key mIdx :=
    (hPkEq _ (keyPtr_bounds b ndm).1 (by
      have := (keyPtr_bounds b ndm).2
      omega)).trans (slotHeader b ndm).key
  have hDup : s.readU8 (b.slotPtr vIdx.val) = ABI.nonDupMarker :=
    (hMem _ hLoV).trans hIv.2.2.1
  have hLen : s.readU64 (b.slotPtr vIdx.val + ABI.accDataLenOffset) = 165 := by
    have h80 : (b.slotPtr vIdx.val + ABI.accDataLenOffset).toNat = (b.slotPtr vIdx.val).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by
        rw [show ABI.accDataLenOffset.toNat = 80 from rfl]
        omega), show ABI.accDataLenOffset.toNat = 80 from rfl]
    exact (hU64Eq _ (by omega) (by omega)).trans (by simpa [hSz] using hIv.2.2.2.2.2.2.1)
  have hD0 : readPubkey s (b.dataPtr vIdx.val) = b.key mIdx :=
    (hPkEq _ (by omega) (by omega)).trans
      (by simpa [u64_add_0] using (bundle_readDataPubkey b ndv (off := 0) (by omega)).trans hMint)
  have hB108 : s.readU8 (b.dataPtr vIdx.val + 108) = 1 := by
    have h108 : (108 : UInt64).toNat = 108 := rfl
    have hA := u64_add_toNat_noWrap (a := b.dataPtr vIdx.val) (b := 108) (by omega)
    exact (hMem _ (by omega)).trans ((bundle_readDataU8 b ndv (off := 108) (by omega)).trans hInit)
  have hD32 : readPubkey s (b.dataPtr vIdx.val + 32) = authKey := by
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hA := u64_add_toNat_noWrap (a := b.dataPtr vIdx.val) (b := 32) (by omega)
    exact (hPkEq _ (by omega) (by omega)).trans ((bundle_readDataPubkey b ndv (off := 32) (by omega)).trans hAuth)
  have hU72 : s.readU32 (b.dataPtr vIdx.val + 72) = 0 := by
    have h72 : (72 : UInt64).toNat = 72 := rfl
    have hA := u64_add_toNat_noWrap (a := b.dataPtr vIdx.val) (b := 72) (by omega)
    exact (hU32Eq _ (by omega) (by omega)).trans ((bundle_readDataU32 b ndv (off := 72) (by omega)).trans hNoDel)
  have hU129 : s.readU32 (b.dataPtr vIdx.val + 129) = 0 := by
    have h129 : (129 : UInt64).toNat = 129 := rfl
    have hA := u64_add_toNat_noWrap (a := b.dataPtr vIdx.val) (b := 129) (by omega)
    exact (hU32Eq _ (by omega) (by omega)).trans ((bundle_readDataU32 b ndv (off := 129) (by omega)).trans hNoCls)
  have hUserOk : checkUserSplAccount (b.slotPtr vIdx.val) (b.slotPtr tIdx.val)
      (AccountView.keyPtr (b.slotPtr mIdx.val)) s = .ok () s := by
    unfold checkUserSplAccount
    apply bind_step (show AccountView.requireNonDup (b.slotPtr vIdx.val) GErr.aliased s = .ok () s by
      unfold AccountView.requireNonDup SolanaM.require rawLoadU8
      simp [Bind.bind, SolanaM.bind, SolanaM.pure, hDup])
    apply bind_step ((pubkeyEq_ok_iff _ _ true s s).mpr ⟨by simp [hVO, hTK], rfl⟩)
    apply req_step rfl
    apply bind_step (show AccountView.dataLen (b.slotPtr vIdx.val) s = .ok 165 s from
      congrArg (SvmStep.ok · s) hLen)
    apply req_step rfl
    apply bind_step ((pubkeyEq_ok_iff _ _ true s s).mpr ⟨(decide_eq_true (hD0.trans hMK.symm)).symm, rfl⟩)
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
    (hk0 : readPubkey sPda k0 = realmKey) (hk2 : readPubkey sPda k2 = ownerKey)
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
  let s1 := sPda.writeU32 (d1 + VoteEscrow.magicOff) GOV_ESCROW_MAGIC
  obtain ⟨s2, hs2⟩ := pubkeyCopy_ok (d1 + VoteEscrow.realmOff) k0 s1
  obtain ⟨s3, hs3⟩ := pubkeyCopy_ok (d1 + VoteEscrow.ownerOff) k2 s2
  let s4 := s3.writeU64 (d1 + VoteEscrow.unlockSlotOff) 0
  let mid := s4.writeU64 (d1 + VoteEscrow.amountOff) amt
  have hIn : ∀ {off src : UInt64} {st st' : SvmState}, off.toNat + 32 ≤ 88 →
      pubkeyCopy (d1 + off) src st = .ok () st' → MemStackOr st st' (inSpan d1 VoteEscrow.size) := by
    intro off src st st' hfit hcopy
    have ha := u64_add_toNat_noWrap (a := d1) (b := off) (by omega)
    exact pubkeyCopy_memStackOr_sub (fun x hx => by
      unfold inSpan at hx ⊢
      rw [ha, h32] at hx
      omega) (by omega) hcopy
  have hFr1 : MemStackOr sPda s1 (inSpan d1 VoteEscrow.size) := memStackOr_writeU32_in hSp1 (by decide)
  have hFr2 : MemStackOr s1 s2 (inSpan d1 VoteEscrow.size) := hIn (by decide) hs2
  have hFr3 : MemStackOr s2 s3 (inSpan d1 VoteEscrow.size) := hIn (by decide) hs3
  have hFr4 : MemStackOr s3 s4 (inSpan d1 VoteEscrow.size) := memStackOr_writeU64_in hSp1 (by decide)
  have hFr5 : MemStackOr s4 mid (inSpan d1 VoteEscrow.size) := memStackOr_writeU64_in hSp1 (by decide)
  have hFrAll : MemStackOr sPre mid (inSpan d1 VoteEscrow.size) :=
    memStackOr_trans_same (hFrPda.weaken fun _ => False.elim)
      (memStackOr_trans_same hFr1 (memStackOr_trans_same hFr2
        (memStackOr_trans_same hFr3 (memStackOr_trans_same hFr4 hFr5))))
  have haR := u64_add_toNat_noWrap (a := d1) (b := VoteEscrow.realmOff) (by omega)
  have haO := u64_add_toNat_noWrap (a := d1) (b := VoteEscrow.ownerOff) (by omega)
  have hDisjR : spansDisjoint (d1 + VoteEscrow.realmOff) 32 k0 32 := by
    unfold spansDisjoint at hD10 ⊢
    rw [haR, h32]
    omega
  have hDisjO : spansDisjoint (d1 + VoteEscrow.ownerOff) 32 k2 32 := by
    unfold spansDisjoint at hD12 ⊢
    rw [haO, h32]
    omega
  have hs2Eq := (pubkeyCopy_ok_iff (d1 + VoteEscrow.realmOff) k0 s1 s2 hDisjR (by omega) hk0Fit).mp hs2
  have hs3Eq := (pubkeyCopy_ok_iff (d1 + VoteEscrow.ownerOff) k2 s2 s3 hDisjO (by omega) hk2Fit).mp hs3
  have hk0s1 : readPubkey s1 k0 = realmKey :=
    (readPubkey_eq_of_mem_agree hk0Fit fun x hx => hFr1 x fun hBad => hBad.elim
      (fun hSt => by
        unfold inSpanNat at hx
        omega)
      (fun hIn1 => by
        unfold spansDisjoint at hD10
        unfold inSpanNat at hx
        unfold inSpan at hIn1
        omega)).trans hk0
  have hk2s2 : readPubkey s2 k2 = ownerKey :=
    (readPubkey_eq_of_mem_agree hk2Fit fun x hx => (memStackOr_trans_same hFr1 hFr2) x fun hBad => hBad.elim
      (fun hSt => by
        unfold inSpanNat at hx
        omega)
      (fun hIn1 => by
        unfold spansDisjoint at hD12
        unfold inSpanNat at hx
        unfold inSpan at hIn1
        omega)).trans hk2
  have hR1 : VoteEscrow.read s1 d1 = { VoteEscrow.read sPda d1 with magic := GOV_ESCROW_MAGIC } :=
    VoteEscrow.set_magic_read d1 GOV_ESCROW_MAGIC hSp1
      (show VoteEscrow.set_magic d1 GOV_ESCROW_MAGIC sPda = .ok () s1 from rfl)
  have hR2 : VoteEscrow.read s2 d1 = { VoteEscrow.read s1 d1 with realm := realmKey } :=
    hk0s1 ▸ (VoteEscrow.read_after_copy_realm d1 k0 s1 s2 hSp1 hDisjR hk0Fit hs2).1
  have hR3 : VoteEscrow.read s3 d1 = { VoteEscrow.read s2 d1 with owner := ownerKey } :=
    hk2s2 ▸ (VoteEscrow.read_after_copy_owner d1 k2 s2 s3 hSp1 hDisjO hk2Fit hs3).1
  have hR4 : VoteEscrow.read s4 d1 = { VoteEscrow.read s3 d1 with unlockSlot := 0 } :=
    VoteEscrow.set_unlockSlot_read d1 0 hSp1 (show VoteEscrow.set_unlockSlot d1 0 s3 = .ok () s4 from rfl)
  have hR5 : VoteEscrow.read mid d1 = { VoteEscrow.read s4 d1 with amount := amt } :=
    VoteEscrow.set_amount_read d1 amt hSp1 (show VoteEscrow.set_amount d1 amt s4 = .ok () mid from rfl)
  have hM : mid.stackSp = sPda.stackSp ∧ mid.cpiHandler = sPda.cpiHandler ∧
      mid.txDataAllocated = sPda.txDataAllocated ∧ mid.callerProgramId = sPda.callerProgramId ∧
      mid.callerSlotPrivileges = sPda.callerSlotPrivileges ∧
      mid.cpiBaselineMem = sPda.cpiBaselineMem ∧ mid.linkedCalleeProgs = sPda.linkedCalleeProgs := by
    dsimp only [mid, s4]
    rw [hs3Eq, hs2Eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨s1, s2, s3, s4, mid, rfl, hs2, hs3, rfl, rfl,
    hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1, hM.2.2.2.2.2.2,
    hFrAll, ?_⟩
  rw [hR5, hR4, hR3, hR2, hR1]

end Percolator.Verify.TypedGovFreshLockPrefix

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovFreshLockPrefix."
