import Percolator.Verify.AbstractShareLedgerOpsG
namespace Percolator.Verify.AbstractShareLedgerOps
open LeanSVM LeanSVM.Verify Percolator Percolator.Verify.AbstractShareLedgerTrace
open Percolator.InsuranceModule Percolator.PercolatorVault
theorem external_cpi_assigned_zero_shared {progId : Pubkey} {call : CpiCallArgs}
    {s t : SvmState} {info : CpiAccountInfo} (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (notToken : ¬ isSplTokenV1Inv s.mem (call.inv s))
    (notSystem : ¬ isSystemProgInv s.mem (call.inv s)) (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true) (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (dataFit : info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (before : readPubkey s info.ownerPtr ≠ progId) (after : readPubkey t info.ownerPtr = progId) : byteArrayReadU32
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) 0 = 0 := by
  have header := cpi_owned_header_shared ok member writable owned ownerFit lengthFit
  have zero := env.assignZero s.mem (call.inv s) (CpiInvokeAuto.proposal call s)
    notSystem notToken ok.success (env.noSelf _ _ _ ok.success) info member before
    (header.1.symm.trans after)
  have lengths := List.all_eq_true.mp ok.dataLens info member
  simp only [writable, owned, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at lengths
  have bound : memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8) ≤
      cpiWritebackDataLen info.dataLen (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16)) := by
    rw [← lengths.1.1.2]
    have addBound : memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16) ≤
        info.dataLen + MAX_PERMITTED_DATA_INCREASE := by
      rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (by omega)]
      exact lengths.1.2
    by_cases grow : memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16) > info.dataLen
    · simp only [cpiWritebackDataLen, cpiCappedDataLen, grow, ite_true, addBound, lengths.2]
      exact UInt64.le_refl _
    · simp only [cpiWritebackDataLen, cpiCappedDataLen, grow, ite_false, lengths.1.1.1.2, ite_true]
      apply UInt64.le_iff_toNat_le.mpr
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at grow
      omega
  have readZero (j : Nat) : byteArrayRead
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) j = 0 := by
    by_cases fit : j < (t.readU64 (info.lamportsPtr + 8)).toNat
    · have jFit : j < (memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8)).toNat :=
        header.2 ▸ fit
      have j64 : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by
        change j < 2 ^ 64
        have := (memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8)).toNat_lt
        omega)
      have inside : info.dataPtr + UInt64.ofNat j - info.dataPtr <
          cpiWritebackDataLen info.dataLen (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16)) := by
        rw [UInt64.add_comm info.dataPtr, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt, j64]
        exact Nat.lt_of_lt_of_le jFit (UInt64.le_iff_toNat_le.mp bound)
      rw [byteArrayRead_readByteArray _ _ _ _ fit]
      exact (cpi_owned_writeback_pt ok member writable owned (Or.inr (Or.inr inside))).trans (zero j jFit)
    · simp [byteArrayRead, readByteArray_size, fit]
  simp only [byteArrayReadU32, readZero]
  rfl
theorem external_cpi_commit_zero_shared {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo} (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (notToken : ¬ isSplTokenV1Inv s.mem (call.inv s))
    (notSystem : ¬ isSystemProgInv s.mem (call.inv s)) (nd : b.nonDup j = true) (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val) (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (hdr : AccMemUnchanged b.sPre s (b.slotPtr j.val) 88) (foreign : (b.acct j).owner ≠ progId)
    {a : ChainAcct} (lookup : (commitTx c metas signers t).accts (b.key j) = some a) (owner : a.owner = progId) :
    byteArrayReadU32 a.data 0 = 0 := by
  by_cases wr : metaIsWritable metas (b.key j) = true
  · rw [commitTx_writable_at_slot c metas signers t wr
      (Nat.lt_of_lt_of_le j.isLt b.hLen) rfl (b.hNonDup j nd)] at lookup
    cases lookup
    have infoHdr := b.slot_hdr_info_of_unchanged nd hdr
    have slot := (b.slot_info nd).2.1
    have hdrEnd : (b.slotPtr j.val).toNat + 88 < 2 ^ 64 := by omega
    have dataNat : info.dataLen.toNat = (b.acct j).data.size :=
      dataLen ▸ UInt64.toNat_ofNat_of_lt' (by
        change (b.acct j).data.size < 2 ^ 64
        omega)
    have op := ownerPtr ▸ FrameAuto.ownerPtr_noWrap hdrEnd
    have lp : (info.lamportsPtr + 8).toNat = (b.slotPtr j.val).toNat + 80 := by
      rw [lamportsPtr, u64_add_assoc]
      exact FrameAuto.dataLenOffset_noWrap hdrEnd
    have dp : info.dataPtr.toNat = (b.slotPtr j.val).toNat + 88 := dataPtr ▸ FrameAuto.dataPtr_noWrap hdrEnd
    have before : readPubkey s info.ownerPtr ≠ progId := by
      rw [ownerPtr]
      change accOwner s (b.slotPtr j.val) ≠ progId
      rw [infoHdr.2.1]
      exact foreign
    have zero := external_cpi_assigned_zero_shared env ok notToken notSystem member writable owned
      (by
        change info.ownerPtr.toNat + 32 ≤ 2 ^ 64
        rw [op]
        change (b.slotPtr j.val).toNat + 40 + 32 ≤ 2 ^ 64
        omega)
      (by
        rw [lp]
        omega)
      (by
        rw [dp, dataNat]
        exact slot)
      before (ownerPtr ▸ owner)
    simpa only [readChainAcctFromSlot, dataPtr, lamportsPtr, u64_add_assoc,
      show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl,
      TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs] using zero
  · rw [commitTx_readOnly_eq c metas signers t (Bool.eq_false_iff.mpr wr)] at lookup
    have oldForeign : (c.acctOrEmpty (b.key j)).owner ≠ progId := foreign
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup] at oldForeign
    exact (oldForeign owner).elim
end Percolator.Verify.AbstractShareLedgerOps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerOps."
