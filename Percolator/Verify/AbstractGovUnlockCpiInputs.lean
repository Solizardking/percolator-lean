import Percolator.Verify.AbstractGovUnlockMidReads

/-!
# SPL Token `TransferInputs` Construction After `unlockPrefix`

Assembles `ConstructiveAuto.TransferInputs` on the post-`unlockPrefix` state `mid` for the
authentic `defaultCpiHandler` SPL Token v1 PDA-signed `TransferChecked` CPI.
-/

namespace Percolator.Verify.AbstractGovUnlockCpiInputs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrefix
open Percolator.Verify.AbstractGovUnlockMidReads

/-- Build `ConstructiveAuto.TransferInputs` on `mid` after `unlockPrefix`, for any canonical 8-account
    `UnlockVoteCoins` bundle with pairwise distinct keys. -/
theorem unlockTransferInputs {cfg : GovRealmCfg} {escrowKey ownerKey ownerTokKey : Pubkey}
    {c : Chain} {amount : UInt64}
    (b : TxSlotBundle c (unlockMetas cfg escrowKey ownerKey ownerTokKey) [ownerKey]
      (unlockIx amount) cfg.govProg 8)
    (nd : ∀ i : Fin 8, b.nonDup i = true)
    (hR : GovRealmLive cfg c) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    (hD : GovDestTokenLive cfg ownerTokKey c)
    (hDist : UnlockKeysDistinct cfg escrowKey ownerKey ownerTokKey)
    (hVaultBal : amount.toNat ≤ (splTokenAmount c cfg.vaultKey).toNat)
    (hDestFit : (splTokenAmount c ownerTokKey).toNat + amount.toNat < 2 ^ 64)
    {mid : SvmState} (hMeta : UnlockMidMeta b.sPre mid)
    (hFr : MemStackOr b.sPre mid (inSpan (b.dataPtr 1 + VoteEscrow.amountOff) 8)) :
    TransferInputs mid (b.slotPtr 7) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 6)
      amount cfg.decimals := by
  have h170 : (170 : UInt64).toNat = 170 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSz3 : (b.acct 3).data.size = 165 := hD.size
  have hSz4 : (b.acct 4).data.size = 82 := hR.mintSize
  have hSz5 : (b.acct 5).data.size = 165 := hR.vaultSize
  have hFit1 : VoteEscrow.amountOff.toNat + (8 : UInt64).toNat ≤ (b.acct 1).data.size :=
    Nat.le_trans (by decide : _ ≤ VoteEscrow.size.toNat) (Nat.le_of_eq hE.size.symm)
  have hK : ∀ i : Fin 8, i ≠ 1 → accKey mid (b.slotPtr i.val) = b.key i := fun i hi =>
    mid_accKey_eq (nd i) (nd 1) hi hFit1 hFr
  have hO := fun (i : Fin 8) (hi : i ≠ 1) => mid_accOwner_eq (nd i) (nd 1) hi hFit1 hFr
  have hL := fun (i : Fin 8) (hi : i ≠ 1) => mid_dataLen_eq (nd i) (nd 1) hi hFit1 hFr
  have hW := fun (i : Fin 8) (hi : i ≠ 1) (hw : metaIsWritable _ (b.key i) = true) =>
    mid_callerWritable_eq (nd i) (nd 1) hi hFit1 hMeta.callerSlotPrivileges hw hFr
  have hBy := fun (i : Fin 8) (hi : i ≠ 1) (wi : UInt64) (hw : wi.toNat ≤ 88 + (b.acct i).data.size)
    (off : Nat) (hOff : 88 + off < wi.toNat) => mid_dataByte_eq (nd i) (nd 1) hi hFit1 hw off hOff hFr
  have hU := fun (i : Fin 8) (hi : i ≠ 1) (hw : (253 : UInt64).toNat ≤ 88 + (b.acct i).data.size)
    (off : Nat) (hOff : 88 + off + 4 ≤ (253 : UInt64).toNat) => mid_dataU32_eq (nd i) (nd 1) hi hFit1 hw off hOff hFr
  have hP := fun (i : Fin 8) (hi : i ≠ 1) (hw : (253 : UInt64).toNat ≤ 88 + (b.acct i).data.size)
    (off : Nat) (hOff : 88 + off + 32 ≤ (253 : UInt64).toNat) =>
    mid_dataPubkey_eq (nd i) (nd 1) hi hFit1 hw off hOff hFr
  have hBal := fun (i : Fin 8) (hi : i ≠ 1) (hSz : 165 ≤ (b.acct i).data.size) =>
    mid_splBalance_eq (nd i) (nd 1) hi hFit1 hSz hFr
  have hInj : ∀ i j : Fin 8, i ≠ 1 → j ≠ 1 →
      accKey mid (b.slotPtr i.val) = accKey mid (b.slotPtr j.val) → i = j := fun i j hi hj h =>
    Fin.ext (List.Nodup.eq_of_getElem_eq hDist (by simp [unlockMetas_length]) (by simp [unlockMetas_length])
      (by simpa [TxSlotBundle.key, TxSlotBundle.accMeta] using (hK i hi).symm.trans (h.trans (hK j hj))))
  have hIdx : ∀ a ∈ [b.slotPtr 5, b.slotPtr 4, b.slotPtr 3, b.slotPtr 6],
      ∃ i : Fin 8, i ≠ 1 ∧ a = b.slotPtr i.val := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨5, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨6, by decide, rfl⟩
  refine {
    handler := hMeta.cpiHandler
    budget := by
      rw [hMeta.txDataAllocated]
      exact Nat.zero_le _
    tokenSpan := bundle_inAccMem b (nd 7) (sz := 0) (Nat.zero_le _)
    sourceSpan := bundle_inAccMem b (nd 5) (sz := 165) (by omega)
    mintSpan := bundle_inAccMem b (nd 4) (sz := 82) (by omega)
    destSpan := bundle_inAccMem b (nd 3) (sz := 165) (by omega)
    authoritySpan := bundle_inAccMem b (nd 6) (sz := 0) (Nat.zero_le _)
    tokenKey := hK 7 (by decide)
    sourceOwner := (hO 5 (by decide)).trans hR.vaultOwner
    mintOwner := (hO 4 (by decide)).trans hR.mintOwner
    destOwner := (hO 3 (by decide)).trans hD.ownerProg
    sourceSize := (hL 5 (by decide)).trans (congrArg UInt64.ofNat hSz5)
    mintSize := (hL 4 (by decide)).trans (congrArg UInt64.ofNat hSz4)
    destSize := (hL 3 (by decide)).trans (congrArg UInt64.ofNat hSz3)
    sourceWritable := hW 5 (by decide)
      (show metaIsWritable _ cfg.vaultKey = true by simp [metaIsWritable, unlockMetas, mkMetas])
    destWritable := hW 3 (by decide)
      (show metaIsWritable _ ownerTokKey = true by simp [metaIsWritable, unlockMetas, mkMetas])
    mintInitialized := (hBy 4 (by decide) 170 (by omega) 45 (by decide)).trans hR.mintInit
    mintDecimals := (hBy 4 (by decide) 170 (by omega) 44 (by decide)).trans hR.mintDecimals
    sourceInitialized := (hBy 5 (by decide) 253 (by omega) 108 (by decide)).trans hR.vaultInit
    destInitialized := (hBy 3 (by decide) 253 (by omega) 108 (by decide)).trans hD.initialized
    sourceMint := ((congrArg (readPubkey mid) (u64_add_0 _).symm).trans
      ((hP 5 (by decide) (by omega) 0 (by decide)).trans hR.vaultMint)).trans (hK 4 (by decide)).symm
    destMint := ((congrArg (readPubkey mid) (u64_add_0 _).symm).trans
      ((hP 3 (by decide) (by omega) 0 (by decide)).trans hD.mint)).trans (hK 4 (by decide)).symm
    sourceNonNative := (hU 5 (by decide) (by omega) 109 (by decide)).trans hR.vaultNonNative
    destNonNative := (hU 3 (by decide) (by omega) 109 (by decide)).trans hD.nonNative
    sourceAuthority := ((hP 5 (by decide) (by omega) 32 (by decide)).trans hR.vaultAuth).trans
      (hK 6 (by decide)).symm
    noMatchingDelegate := Or.inl fun h =>
      absurd (((hU 5 (by decide) (by omega) 72 (by decide)).trans hR.vaultNoDelegate).symm.trans h)
        (by decide)
    distinct := fun h => absurd (hInj 5 3 (by decide) (by decide) h) (by decide)
    canonical := fun a ha a' ha' h => by
      obtain ⟨i, hi, rfl⟩ := hIdx a ha
      obtain ⟨j, hj, rfl⟩ := hIdx a' ha'
      rw [hInj i j hi hj h]
    balanceDisjoint := slots_disjoint (slot_data_subspan (b := b) (i := 5) (nd 5) (off := 64) (w := 8) (by omega))
      (slot_data_subspan (b := b) (i := 3) (nd 3) (off := 64) (w := 8) (by omega)) (by decide) (nd 5) (nd 3)
    srcDstDisjoint := bundle_slot_disj_span b (i := 5) (j := 3) (nd 5) (nd 3) (by decide)
      (wi := 253) (wj := 253) (by omega) (by omega)
    debit := Nat.le_trans hVaultBal (Nat.le_of_eq (congrArg UInt64.toNat (hBal 5 (by decide) (by omega))).symm)
    credit := Nat.lt_of_le_of_lt
      (Nat.le_of_eq (congrArg (·.toNat + amount.toNat) (hBal 3 (by decide) (by omega)))) hDestFit
    baseline := fun h => by
      rw [hMeta.cpiBaselineMem] at h
      cases h
    directMode := by simp [hMeta.linkedCalleeProgs]
    callerSlots := fun a ha => by
      obtain ⟨i, -, rfl⟩ := hIdx a ha
      exact mid_callerAccount (nd i) hMeta.callerSlotPrivileges
  }

end Percolator.Verify.AbstractGovUnlockCpiInputs

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovUnlockCpiInputs."
