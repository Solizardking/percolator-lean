import Percolator.Verify.TypedVaultQueueLiveMath
import Percolator.Verify.TypedVaultQueueNiReadback
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.Hygiene

/-!
Shared commit-level readback & privilege helpers for `AuthenticCpi`-derived Op 2 (`DepositVault`)
and Op 3 (`WithdrawVault`) theorems:
1. `writableSlot_of_cpiCallerPriv`: derives `WritableSlot b i` directly from `cpiCallerPrivileges`.
2. `openPortfolio_of_slot_cap_delta`: lifts slot-level capital update + preservation of all
   non-capital bytes to `isLiveVaultPfl`, `OpenPortfolioAt`, and exact `vaultCapNav`.
3. `vaultConfigPinned_of_slot0_readback`: lifts slot-0 `percProg`/`vaultPortfolio` preservation
   to `VaultConfigPinned` on `commitTx`.
-/

namespace Percolator.Verify.TypedVaultQueueCpiCommitAux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedVaultQueueNiReadback
open Percolator.Verify.TypedVaultQueueLiveMath

/-- Derives `WritableSlot b i` directly from `cpiCallerPrivileges` on `b.sPre.callerSlotPrivileges`. -/
theorem writableSlot_of_cpiCallerPriv {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat} {s : SvmState} {p : Ptr}
    (b : TxSlotBundle c metas sg ix progId n) (i : Fin n) (hNd : b.nonDup i = true)
    (hMem : s.mem (b.slotPtr i.val + ABI.accIsWritableOffset) =
      b.sPre.mem (b.slotPtr i.val + ABI.accIsWritableOffset))
    (hPriv : (cpiCallerPrivileges b.sPre.callerSlotPrivileges s.mem
      (expectedCpiInfo s p (b.slotPtr i.val))).2 = true) :
    WritableSlot b i := by
  have hLt : i.val < metas.length := Nat.lt_of_lt_of_le i.isLt b.hLen
  have hIff := SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas sg ix progId b.hB
    (sMid := b.sPre) rfl hLt (b.hNonDup i hNd)
  have hHi := (b.slot_info hNd).2.1
  have h72 : (b.slotPtr i.val + ABI.accLamportsOffset).toNat = (b.slotPtr i.val).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have h70 : b.slotPtr i.val + ABI.accLamportsOffset - 70 = b.slotPtr i.val + ABI.accIsWritableOffset := by
    have h70n : (70 : UInt64).toNat = 70 := rfl
    have hLe70 : (70 : UInt64) ≤ b.slotPtr i.val + ABI.accLamportsOffset :=
      UInt64.le_iff_toNat_le.mpr (by rw [h72, h70n]
                                     omega)
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ hLe70, h72, h70n]
    have h2 : (b.slotPtr i.val + ABI.accIsWritableOffset).toNat = (b.slotPtr i.val).toNat + 2 :=
      u64_add_ofNat_toNat_noWrap (k := 2) (by omega)
    rw [h2]
    omega
  have hAcc : SplTokenSpecs.accCallerWritable b.sPre (b.slotPtr i.val) = true := by
    unfold SplTokenSpecs.accCallerWritable
    unfold cpiCallerPrivileges at hPriv
    dsimp only [expectedCpiInfo] at hPriv
    cases h1 : b.sPre.callerSlotPrivileges (b.slotPtr i.val + ABI.accLamportsOffset)
    · rw [h1] at hPriv
      cases h2 : b.sPre.callerSlotPrivileges (AccountView.keyPtr (b.slotPtr i.val))
      · rw [h2, h70, hMem] at hPriv
        exact hPriv
      · rw [h2] at hPriv
        exact hPriv
    · rw [h1] at hPriv
      exact hPriv
  exact ⟨hNd, hIff.mp hAcc⟩

private theorem readByteArray_readPubkey_eq {s : SvmState} {base off : Ptr} {len : Nat}
    (hFit : off.toNat + 32 ≤ len) (hNW : base.toNat + len < 2 ^ 64) :
    byteArrayReadPubkey (readByteArray s base len) off.toNat = readPubkey s (base + off) := by
  have hW (k : Nat) (hk : k < 4) :
      byteArrayReadU64 (readByteArray s base len) (off.toNat + 8 * k) =
        s.readU64 (base + off + UInt64.ofNat (8 * k)) := by
    have h1 := byteArrayReadU64_readByteArray s base len (off.toNat + 8 * k) (by omega) (by omega)
    rw [h1, u64_add_assoc, show off + UInt64.ofNat (8 * k) = UInt64.ofNat (off.toNat + 8 * k) from by
      rw [UInt64.ofNat_add, UInt64.ofNat_toNat]]
  unfold byteArrayReadPubkey readPubkey
  have h0 := hW 0 (by decide)
  have h1 := hW 1 (by decide)
  have h2 := hW 2 (by decide)
  have h3 := hW 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
  rw [h0, h1, h2, h3]
  rfl

/-- Lifts a capital-only update on a writable portfolio slot to committed `isLiveVaultPfl`,
`OpenPortfolioAt`, and exact `vaultCapNav`. -/
theorem openPortfolio_of_slot_cap_delta {cfg : VaultLpConfig} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {n : Nat} {post : SvmState}
    (b : TxSlotBundle c metas sg ix cfg.vaultProgId n) (i : Fin n)
    (hWr : WritableSlot b i) (hK : b.key i = cfg.lpPflKey)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hOwn : readPubkey post (b.slotPtr i.val + ABI.accOwnerOffset) = cfg.w.progId)
    (hLen : post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = PflOff.size)
    (hOther : ∀ off : Nat, off < PflOff.size.toNat →
      (off < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ off) →
      post.mem (b.dataPtr i.val + UInt64.ofNat off) = b.sPre.mem (b.dataPtr i.val + UInt64.ofNat off)) :
    let c' := commitTx c metas sg post
    isLiveVaultPfl cfg.w.progId c' cfg.lpPflKey ∧
    OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey ∧
    vaultCapNav c' cfg.lpPflKey =
      (post.readU64 (b.dataPtr i.val + PflOff.capital)).toNat +
      (b.sPre.readU64 (b.dataPtr i.val + PflOff.totalLockedMm)).toNat := by
  obtain ⟨aPre, haPre, hIsPfl, hDexPre, hOwnPre⟩ := hOpen
  have hAcct : b.acct i = aPre := by
    simp only [TxSlotBundle.acct, hK, AgaveAuto.acctOrEmpty_eq_of_lookup haPre]
  have hSzPre : aPre.data.size = PflOff.size.toNat := hIsPfl.2.1
  have hRb : SlotReadback b post i := readback_of_fields hWr
    (by rw [hAcct, hIsPfl.1]
        exact hOwn)
    (by rw [hAcct, hSzPre]
        exact congrArg UInt64.toNat hLen)
  have hHi := (b.slot_info hWr.1).2.1
  have hDP : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hNW : (b.dataPtr i.val).toNat + PflOff.size.toNat < 2 ^ 64 := by
    rw [hDP]
    have : (b.acct i).data.size = PflOff.size.toNat := by rw [hAcct, hSzPre]
    omega
  have hEqRange (off : UInt64) (w : Nat) (hFit : off.toNat + w ≤ PflOff.size.toNat)
      (hDisj : off.toNat + w ≤ PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ off.toNat) :
      ∀ x : Ptr, inSpan (b.dataPtr i.val + off) (UInt64.ofNat w) x → post.mem x = b.sPre.mem x := by
    intro x hx
    have hAdd : (b.dataPtr i.val + off).toNat = (b.dataPtr i.val).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hW64 : (UInt64.ofNat w).toNat = w := UInt64.toNat_ofNat_of_lt' (by
      change w < 2 ^ 64
      omega)
    unfold inSpan at hx
    rw [hAdd, hW64] at hx
    let k := x.toNat - (b.dataPtr i.val).toNat
    have hxEq : x = b.dataPtr i.val + UInt64.ofNat k := UInt64.toNat_inj.mp (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)
    rw [hxEq]
    exact hOther k (by omega) (by omega)
  have hPreByte (off : Nat) (hOff : off < PflOff.size.toNat) :
      b.sPre.mem (b.dataPtr i.val + UInt64.ofNat off) = byteArrayRead aPre.data off := by
    have h := (b.slot_info hWr.1).2.2.2.2.2.2.2.2.2 off (by rw [hAcct, hSzPre]
                                                            exact hOff)
    rwa [hAcct] at h
  have hRdMag : post.readU32 (b.dataPtr i.val) = MAGIC_PORTFOLIO := by
    have hEq : post.readU32 (b.dataPtr i.val) = b.sPre.readU32 (b.dataPtr i.val) := by
      apply readU32_eq_of_memEqRange (by
        have : PflOff.size.toNat = 976 := rfl
        omega)
      intro x hx
      have h0 := hEqRange 0 4 (by decide) (by decide) x
      rw [u64_add_0] at h0
      exact h0 hx
    have hAcct' : c.acctOrEmpty (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key = aPre := by
      change b.acct i = aPre
      exact hAcct
    have hMagPre : byteArrayReadU32 aPre.data 0 = MAGIC_PORTFOLIO := hIsPfl.2.2
    have hPre := serializeTx_slot_readU32 c metas sg ix cfg.vaultProgId b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hWr.1) 0 (by
        rw [hAcct', hSzPre]
        decide)
    rw [hAcct', hMagPre] at hPre
    have hPre' : b.sPre.readU32 (b.dataPtr i.val) = MAGIC_PORTFOLIO := by
      simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, TxSlotBundle.sPre,
        TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs] using hPre
    exact hEq.trans hPre'
  have hPostData : ((commitTx c metas sg post).acctOrEmpty cfg.lpPflKey).data =
      readByteArray post (b.dataPtr i.val) PflOff.size.toNat := by
    have hD := hRb.data_eq
    rw [hK, hAcct, hSzPre] at hD
    exact hD
  have hLivePre : isLiveVaultPfl cfg.w.progId c cfg.lpPflKey := ⟨aPre, haPre, hIsPfl.1, hSzPre, hIsPfl.2.2⟩
  have hP := slotReadback_isLiveVaultPfl hRb hK hLivePre hRdMag
  obtain ⟨aPost, haPost, hOwnPost, hSzPost, hMagPost⟩ := hP.1
  have hPostAcc : (commitTx c metas sg post).acctOrEmpty cfg.lpPflKey = aPost :=
    AgaveAuto.acctOrEmpty_eq_of_lookup haPost
  have hPkEq (off : UInt64) (hFit : off.toNat + 32 ≤ PflOff.size.toNat)
      (hDisj : off.toNat + 32 ≤ PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ off.toNat) :
      byteArrayReadPubkey aPost.data off.toNat = byteArrayReadPubkey aPre.data off.toNat := by
    have hAdd : (b.dataPtr i.val + off).toNat = (b.dataPtr i.val).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hP1 : byteArrayReadPubkey aPost.data off.toNat = readPubkey post (b.dataPtr i.val + off) := by
      rw [← hPostAcc, hPostData]
      exact readByteArray_readPubkey_eq hFit hNW
    have hP2 : readPubkey post (b.dataPtr i.val + off) = readPubkey b.sPre (b.dataPtr i.val + off) :=
      readPubkey_eq_of_memEqRange (by omega) (hEqRange off 32 hFit hDisj)
    have hP3 : readPubkey b.sPre (b.dataPtr i.val + off) = byteArrayReadPubkey aPre.data off.toNat := by
      have hArr : readByteArray b.sPre (b.dataPtr i.val) PflOff.size.toNat = aPre.data := by
        apply byteArray_ext_of_read_eq (by rw [readByteArray_size, hSzPre])
        intro k hk
        rw [readByteArray_size] at hk
        rw [byteArrayRead_readByteArray _ _ _ _ hk]
        exact hPreByte k hk
      rw [← hArr]
      exact (readByteArray_readPubkey_eq hFit hNW).symm
    exact hP1.trans (hP2.trans hP3)
  have hLockEq : post.readU64 (b.dataPtr i.val + PflOff.totalLockedMm) =
      b.sPre.readU64 (b.dataPtr i.val + PflOff.totalLockedMm) := by
    have hL96 : PflOff.totalLockedMm.toNat + 8 ≤ PflOff.size.toNat := by decide
    have hAdd : (b.dataPtr i.val + PflOff.totalLockedMm).toNat =
        (b.dataPtr i.val).toNat + PflOff.totalLockedMm.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega)
      (hEqRange PflOff.totalLockedMm 8 (by decide) (by decide))
  refine ⟨⟨aPost, haPost, hOwnPost, hSzPost, hMagPost⟩,
    ⟨aPost, haPost, ⟨hOwnPost, hSzPost, hMagPost⟩,
      (hPkEq PortfolioHeader.dexOff (by decide) (by decide)).trans hDexPre,
      (hPkEq PortfolioHeader.ownerOff (by decide) (by decide)).trans hOwnPre⟩, ?_⟩
  rw [hP.2]
  unfold vaultNavNat
  change (post.readU64 (b.dataPtr i.val + PflOff.capital)).toNat +
      (post.readU64 (b.dataPtr i.val + PflOff.totalLockedMm)).toNat = _
  rw [hLockEq]

/-- Lifts slot-0 `percProg` & `vaultPortfolio` preservation to committed `VaultConfigPinned`. -/
theorem vaultConfigPinned_of_slot0_readback {cfg : VaultLpConfig} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {n : Nat} {post : SvmState}
    (b : TxSlotBundle c metas sg ix cfg.vaultProgId n) (hn : 0 < n)
    (hRb0 : SlotReadback b post ⟨0, hn⟩) (hK0 : b.key ⟨0, hn⟩ = cfg.vaultKey)
    (hLive0 : isLiveVault cfg.vaultProgId c cfg.vaultKey) (hPin : VaultConfigPinned cfg c)
    (hPerc : readPubkey post (b.dataPtr 0 + PvOff.percProg) =
      readPubkey b.sPre (b.dataPtr 0 + PvOff.percProg))
    (hPfl : readPubkey post (b.dataPtr 0 + PvOff.vaultPortfolio) =
      readPubkey b.sPre (b.dataPtr 0 + PvOff.vaultPortfolio)) :
    VaultConfigPinned cfg (commitTx c metas sg post) := by
  obtain ⟨a0, ha0, _, hSz0, _⟩ := hLive0
  have hAcct0 : b.acct ⟨0, hn⟩ = a0 := by
    simp only [TxSlotBundle.acct, hK0, AgaveAuto.acctOrEmpty_eq_of_lookup ha0]
  have hHi : (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, hn⟩).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    (b.slot_info hRb0.writable.1).2.1
  have hDP : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hNW : (b.dataPtr 0).toNat + PvOff.size.toNat < 2 ^ 64 := by
    rw [hDP]
    have : (b.acct ⟨0, hn⟩).data.size = PvOff.size.toNat := by rw [hAcct0, hSz0]
    omega
  have hData0 : ((commitTx c metas sg post).acctOrEmpty cfg.vaultKey).data =
      readByteArray post (b.dataPtr 0) PvOff.size.toNat := by
    have hD := hRb0.data_eq
    rw [hK0, hAcct0, hSz0] at hD
    exact hD
  have hPreArr : readByteArray b.sPre (b.dataPtr 0) PvOff.size.toNat = a0.data := by
    apply byteArray_ext_of_read_eq (by rw [readByteArray_size, hSz0])
    intro k hk
    rw [readByteArray_size] at hk
    rw [byteArrayRead_readByteArray _ _ _ _ hk]
    have h := (b.slot_info hRb0.writable.1).2.2.2.2.2.2.2.2.2 k (by rw [hAcct0, hSz0]
                                                                    exact hk)
    rwa [hAcct0] at h
  have hField (off : UInt64) (hFit : off.toNat + 32 ≤ PvOff.size.toNat)
      (hEq : readPubkey post (b.dataPtr 0 + off) = readPubkey b.sPre (b.dataPtr 0 + off)) :
      byteArrayReadPubkey ((commitTx c metas sg post).acctOrEmpty cfg.vaultKey).data off.toNat =
        byteArrayReadPubkey (c.acctOrEmpty cfg.vaultKey).data off.toNat := by
    rw [hData0, readByteArray_readPubkey_eq hFit hNW, hEq,
      ← readByteArray_readPubkey_eq hFit hNW, hPreArr, AgaveAuto.acctOrEmpty_eq_of_lookup ha0]
  exact ⟨(hField PvOff.percProg (by decide) hPerc).trans hPin.1,
    (hField PvOff.vaultPortfolio (by decide) hPfl).trans hPin.2⟩

#print axioms writableSlot_of_cpiCallerPriv
#print axioms openPortfolio_of_slot_cap_delta
#print axioms vaultConfigPinned_of_slot0_readback

end Percolator.Verify.TypedVaultQueueCpiCommitAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiCommitAux."
