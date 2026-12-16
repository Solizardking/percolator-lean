import Percolator.Verify.AbstractVaultQueueCpiTakeoverPre
import LeanSVM.Verify.Hygiene

/-!
Commit-level readback helpers for Op 4 (`handleVaultTakeoverLiquidate`):
1. `openPortfolio_of_slot_fields`: lifts slot-9 `OpenPortfolioAt` fields to `commitTx`.
2. `vault_slot0_takeover_readback`: lifts slot-0 preservation outside `[272, 288)` to
   `isLiveVault`, `VaultConfigPinned`, and unchanged `vaultTotalShares`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultQueueCpiTakeoverReadback

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.AbstractVaultLpDelta Percolator.Verify.AbstractVaultQueueNiSteps
open Percolator.Verify.AbstractVaultQueueNiReadback Percolator.Verify.AbstractVaultQueueLiveMath
open Percolator.Verify.AbstractVaultQueueCpiCommitAux

/-- Lifts slot-9 `OpenPortfolioAt` fields directly to committed `isLiveVaultPfl` and `OpenPortfolioAt`. -/
theorem openPortfolio_of_slot_fields {cfg : VaultLpConfig} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {n : Nat} {post : SvmState}
    (b : TxSlotBundle c metas sg ix cfg.vaultProgId n) (i : Fin n)
    (hNd : b.nonDup i = true) (hK : b.key i = cfg.lpPflKey)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hOwn : readPubkey post (b.slotPtr i.val + ABI.accOwnerOffset) = cfg.w.progId)
    (hLen : post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = PflOff.size)
    (hMag : post.readU32 (b.dataPtr i.val + PflOff.magic) = b.sPre.readU32 (b.dataPtr i.val + PflOff.magic))
    (hDex : readPubkey post (b.dataPtr i.val + PflOff.dex) = readPubkey b.sPre (b.dataPtr i.val + PflOff.dex))
    (hOwner : readPubkey post (b.dataPtr i.val + PflOff.owner) = readPubkey b.sPre (b.dataPtr i.val + PflOff.owner)) :
    let c' := commitTx c metas sg post
    isLiveVaultPfl cfg.w.progId c' cfg.lpPflKey ∧
    OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey := by
  cases hWrM : metaIsWritable metas (b.key i) with
  | false =>
    have hRO : (commitTx c metas sg post).accts cfg.lpPflKey = c.accts cfg.lpPflKey :=
      commitTx_readOnly_eq c metas sg post (hK ▸ hWrM)
    obtain ⟨a, ha, hi, hd, ho⟩ := hOpen
    exact ⟨⟨a, hRO.trans ha, hi⟩, ⟨a, hRO.trans ha, hi, hd, ho⟩⟩
  | true =>
    obtain ⟨aPre, haPre, hIsPfl, hDexPre, hOwnPre⟩ := hOpen
    have hWr : WritableSlot b i := ⟨hNd, hWrM⟩
    have hAcct : b.acct i = aPre := by
      simp only [TxSlotBundle.acct, hK, AgaveAuto.acctOrEmpty_eq_of_lookup haPre]
    have hSzPre : aPre.data.size = PflOff.size.toNat := hIsPfl.2.1
    have hRb : SlotReadback b post i := readback_of_fields hWr
      (by rw [hAcct, hIsPfl.1]
          exact hOwn)
      (by rw [hAcct, hSzPre]
          exact congrArg UInt64.toNat hLen)
    have hHi := (b.slot_info hNd).2.1
    have hDP : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have hNW : (b.dataPtr i.val).toNat + PflOff.size.toNat < 2 ^ 64 := by
      rw [hDP]
      have : (b.acct i).data.size = PflOff.size.toNat := by rw [hAcct, hSzPre]
      omega
    let aPost := (commitTx c metas sg post).acctOrEmpty cfg.lpPflKey
    have hLk : (commitTx c metas sg post).accts cfg.lpPflKey = some aPost := by
      simpa only [hK] using hRb.lookup
    have hOwnPost : aPost.owner = cfg.w.progId := by
      simpa only [hK, hAcct, hIsPfl.1] using hRb.owner_eq
    have hDataEq : aPost.data = readByteArray post (b.dataPtr i.val) PflOff.size.toNat := by
      simpa only [hK, hAcct, hSzPre] using hRb.data_eq
    have hSzPost : aPost.data.size = PflOff.size.toNat := by
      rw [hDataEq, readByteArray_size]
    have hS2 : readByteArray b.sPre (b.dataPtr i.val) PflOff.size.toNat = aPre.data := by
      apply byteArray_ext_of_read_eq (by rw [readByteArray_size, hSzPre])
      intro k hk
      rw [readByteArray_size] at hk
      rw [byteArrayRead_readByteArray _ _ _ _ hk]
      have h := (b.slot_info hNd).2.2.2.2.2.2.2.2.2 k (by rw [hAcct, hSzPre]
                                                          exact hk)
      rwa [hAcct] at h
    have hMagPost : byteArrayReadU32 aPost.data 0 = MAGIC_PORTFOLIO := by
      rw [hDataEq, byteArrayReadU32_readByteArray post (b.dataPtr i.val) PflOff.size.toNat 0 (by decide) hNW]
      have h1 : post.readU32 (b.dataPtr i.val + UInt64.ofNat 0) = b.sPre.readU32 (b.dataPtr i.val + UInt64.ofNat 0) :=
        hMag
      rw [h1, ← byteArrayReadU32_readByteArray b.sPre (b.dataPtr i.val) PflOff.size.toNat 0 (by decide) hNW, hS2]
      exact hIsPfl.2.2
    have hPkPost (off : Ptr) (hFit : off.toNat + 32 ≤ PflOff.size.toNat)
        (hEq : readPubkey post (b.dataPtr i.val + off) = readPubkey b.sPre (b.dataPtr i.val + off)) :
        byteArrayReadPubkey aPost.data off.toNat = byteArrayReadPubkey aPre.data off.toNat := by
      have hB (s : SvmState) := byteArrayReadPubkey_readByteArray s (b.dataPtr i.val) _ off.toNat hFit hNW
      simp only [UInt64.ofNat_toNat] at hB
      rw [hDataEq, hB post, hEq, ← hB b.sPre, hS2]
    have hIsPost : TypedChainComposition.IsPflAcct cfg.w.progId aPost := ⟨hOwnPost, hSzPost, hMagPost⟩
    exact ⟨⟨aPost, hLk, hIsPost⟩,
      ⟨aPost, hLk, hIsPost, (hPkPost PflOff.dex (by decide) hDex).trans hDexPre,
        (hPkPost PflOff.owner (by decide) hOwner).trans hOwnPre⟩⟩

/-- Lifts slot-0 preservation outside `[PvOff.totalTakeoverCount, PvOff.totalTakeoverFees + 8)`
to committed `isLiveVault`, `VaultConfigPinned`, and unchanged `vaultTotalShares`. -/
theorem vault_slot0_takeover_readback {cfg : VaultLpConfig} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {n : Nat} {post : SvmState}
    (b : TxSlotBundle c metas sg ix cfg.vaultProgId n) (hn : 0 < n)
    (hNd : b.nonDup ⟨0, hn⟩ = true) (hK0 : b.key ⟨0, hn⟩ = cfg.vaultKey)
    (hLive0 : isLiveVault cfg.vaultProgId c cfg.vaultKey) (hPin : VaultConfigPinned cfg c)
    (hMem0 : ∀ x : Ptr, inSpanNat (b.slotPtr 0) (88 + PvOff.size.toNat) x →
      ¬ inSpan (b.dataPtr 0 + PvOff.totalTakeoverCount) 8 x →
      ¬ inSpan (b.dataPtr 0 + PvOff.totalTakeoverFees) 8 x → post.mem x = b.sPre.mem x) :
    let c' := commitTx c metas sg post
    isLiveVault cfg.vaultProgId c' cfg.vaultKey ∧
    VaultConfigPinned cfg c' ∧
    vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey := by
  cases hWr0 : metaIsWritable metas (b.key ⟨0, hn⟩) with
  | false =>
    have hRO : (commitTx c metas sg post).accts cfg.vaultKey = c.accts cfg.vaultKey :=
      commitTx_readOnly_eq c metas sg post (hK0 ▸ hWr0)
    obtain ⟨a, ha, hi⟩ := hLive0
    have hAcctEq : (commitTx c metas sg post).acctOrEmpty cfg.vaultKey = c.acctOrEmpty cfg.vaultKey := by
      unfold Chain.acctOrEmpty
      rw [hRO]
    have hPin' : VaultConfigPinned cfg (commitTx c metas sg post) := by
      unfold VaultConfigPinned
      rw [hAcctEq]
      exact hPin
    have hTot' : vaultTotalShares (commitTx c metas sg post) cfg.vaultKey = vaultTotalShares c cfg.vaultKey := by
      unfold vaultTotalShares
      rw [hAcctEq]
    exact ⟨⟨a, hRO.trans ha, hi⟩, hPin', hTot'⟩
  | true =>
    obtain ⟨a0, ha0, _, hSz0, _⟩ := id hLive0
    have hWr : WritableSlot b ⟨0, hn⟩ := ⟨hNd, hWr0⟩
    have hAcct0 : b.acct ⟨0, hn⟩ = a0 := by
      simp only [TxSlotBundle.acct, hK0, AgaveAuto.acctOrEmpty_eq_of_lookup ha0]
    have hHi : (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, hn⟩).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
      (b.slot_info hNd).2.1
    have hDP : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
    have hSzB : (b.acct ⟨0, hn⟩).data.size = PvOff.size.toNat := by rw [hAcct0, hSz0]
    have hO1 : PvOff.totalTakeoverCount.toNat = 288 := by decide
    have hO2 : PvOff.totalTakeoverFees.toNat = 280 := by decide
    have hPvSz : PvOff.size.toNat = 304 := by decide
    have h1Add : (b.dataPtr 0 + PvOff.totalTakeoverCount).toNat = (b.slotPtr 0).toNat + 88 + 288 := by
      rw [u64_add_toNat_noWrap (by omega), hDP, hO1]
    have h2Add : (b.dataPtr 0 + PvOff.totalTakeoverFees).toNat = (b.slotPtr 0).toNat + 88 + 280 := by
      rw [u64_add_toNat_noWrap (by omega), hDP, hO2]
    have hEqAt (p : Ptr) (w : Nat) (hLo : (b.slotPtr 0).toNat ≤ p.toNat)
        (hUp : p.toNat + w ≤ (b.slotPtr 0).toNat + 368) (x : Ptr)
        (hx : p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + w) : post.mem x = b.sPre.mem x :=
      hMem0 x ⟨by omega, by omega⟩ (fun ⟨_, _⟩ => by omega) (fun ⟨_, _⟩ => by omega)
    have hRb0 : SlotReadback b post ⟨0, hn⟩ := readback_of_fields hWr
      (by have hO40 : (b.slotPtr 0 + ABI.accOwnerOffset).toNat = (b.slotPtr 0).toNat + 40 :=
            u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
          exact (readPubkey_eq_of_memEqRange (a := b.slotPtr 0 + ABI.accOwnerOffset) (by omega)
            (hEqAt _ 32 (by omega) (by omega))).trans
            (b.slot_info hNd).2.2.2.2.1)
      (by have hO80 : (b.slotPtr 0 + ABI.accDataLenOffset).toNat = (b.slotPtr 0).toNat + 80 :=
            u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
          exact (congrArg UInt64.toNat ((readU64_eq_of_memEqRange (a := b.slotPtr 0 + ABI.accDataLenOffset) (by omega)
            (hEqAt _ 8 (by omega) (by omega))).trans (b.slot_info hNd).2.2.2.2.2.2.1)).trans
            (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]))
    have hFieldEq (off : Ptr) (w : Nat) (hFit : off.toNat + w ≤ 280) :
        (b.dataPtr 0 + off).toNat + w ≤ 2 ^ 64 ∧ ∀ x : Ptr, (b.dataPtr 0 + off).toNat ≤ x.toNat ∧
          x.toNat < (b.dataPtr 0 + off).toNat + w → post.mem x = b.sPre.mem x := by
      have hAdd : (b.dataPtr 0 + off).toNat = (b.slotPtr 0).toNat + 88 + off.toNat := by
        rw [u64_add_toNat_noWrap (by omega), hDP]
      exact ⟨by omega, hEqAt _ w (by omega) (by omega)⟩
    have hMag := (hFieldEq 0 4 (by decide)).elim readU32_eq_of_memEqRange
    rw [u64_add_0] at hMag
    obtain ⟨hL, hT⟩ := slotReadback_isLiveVault hRb0 hK0 hLive0
      (hMag.trans (bundle_pre_vaultMagic b ⟨0, hn⟩ hNd hK0 hLive0))
    exact ⟨hL, vaultConfigPinned_of_slot0_readback b hn hRb0 hK0 hLive0 hPin
        ((hFieldEq PvOff.percProg 32 (by decide)).elim readPubkey_eq_of_memEqRange)
        ((hFieldEq PvOff.vaultPortfolio 32 (by decide)).elim readPubkey_eq_of_memEqRange),
      hT.trans ((congrArg UInt64.toNat
        ((hFieldEq PvOff.totalShares 8 (by decide)).elim readU64_eq_of_memEqRange)).trans
        (bundle_pre_vaultTotalShares (hCpi := defaultCpiHandler) b ⟨0, hn⟩ hNd hK0 hLive0))⟩

end Percolator.Verify.AbstractVaultQueueCpiTakeoverReadback

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueCpiTakeoverReadback."
