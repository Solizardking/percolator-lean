import Percolator.Verify.AbstractIncClaimPrefix
import Percolator.Verify.AbstractIncClaimMintCpi
import Percolator.Verify.AbstractGovUnlockMidReads

/-!
# Post-`claimPrefix` Disjoint-Slot Memory Readback Lemmas

`claimPrefix_dirty` and `mintTo_dirty` place the `claimPrefix` and `MintTo` writes inside dirty data
slots, `mid2_reads` shows that any slot `i ∉ {1, 2}` preserves its full header and data across the
`claimPrefix` writes, and `incMintLive_commit` is the `IncMintLive` post-`MintTo` helper.
-/

namespace Percolator.Verify.AbstractIncClaimMidReads

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.FrameAuto
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractIncClaimLayout
open Percolator.Verify.AbstractIncClaimMintStage Percolator.Verify.AbstractIncClaimPrefixAux

private abbrev i1 : Fin 8 := ⟨1, by decide⟩
private abbrev i2 : Fin 8 := ⟨2, by decide⟩
private abbrev i4 : Fin 8 := ⟨4, by decide⟩
private abbrev i5 : Fin 8 := ⟨5, by decide⟩

/-- `claimPrefix` writes only inside the data of the pool (slot 1) and the checkpoint (slot 2). -/
theorem claimPrefix_dirty {c metas sg ix pid} {b : TxSlotBundle c metas sg ix pid 8} {s t : SvmState}
    {dirty : List Nat} (h1 : 1 ∈ dirty) (h2 : 2 ∈ dirty) (nd1 : b.nonDup i1 = true) (nd2 : b.nonDup i2 = true)
    (hSz1 : (b.acct i1).data.size = 104) (hSz2 : (b.acct i2).data.size = 160)
    (hFr : MemStackOr s t (claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2))) :
    MemStackOr s t (b.inDirtyDataSlots dirty) :=
  hFr.weaken fun x hx => hx.elim
    (AccountFrameAuto.inDirtyDataSlots_of_field b (i := i2) h2 nd2 (by
      rw [hSz2]
      decide) x)
    (AccountFrameAuto.inDirtyDataSlots_of_field b (i := i1) h1 nd1 (by
      rw [hSz1]
      decide) x)

/-- SPL `MintTo` writes only inside the data of the mint (slot 4) and the destination (slot 5). -/
theorem mintTo_dirty {c metas sg ix pid} {b : TxSlotBundle c metas sg ix pid 8} {s t : SvmState}
    {dirty : List Nat} (h4 : 4 ∈ dirty) (h5 : 5 ∈ dirty) (nd4 : b.nonDup i4 = true) (nd5 : b.nonDup i5 = true)
    (hSz4 : (b.acct i4).data.size = 82) (hSz5 : (b.acct i5).data.size = 165)
    (hFr : MemStackOr s t (mintToWrites (b.slotPtr 4) (b.slotPtr 5))) :
    MemStackOr s t (b.inDirtyDataSlots dirty) :=
  hFr.weaken fun x hx => hx.elim
    (AccountFrameAuto.inDirtyDataSlots_of_field b (i := i4) h4 nd4 (by
      rw [hSz4]
      decide) x)
    (AccountFrameAuto.inDirtyDataSlots_of_field b (i := i5) h5 nd5 (by
      rw [hSz5]
      decide) x)

/-- Readbacks on a state `mid` reached from `b.sPre` by writes confined to the data of slots 1 and 2:
every other slot keeps its serialized header, its caller write privilege and all of its data. -/
theorem mid2_reads {c metas sg ix pid} {b : TxSlotBundle c metas sg ix pid 8} {mid : SvmState}
    (hFr : MemStackOr b.sPre mid (b.inDirtyDataSlots [1, 2]))
    {i : Fin 8} (ndi : b.nonDup i = true) (hne1 : i ≠ i1) (hne2 : i ≠ i2) :
    accKey mid (b.slotPtr i.val) = b.key i ∧
    accOwner mid (b.slotPtr i.val) = (b.acct i).owner ∧
    mid.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size ∧
    (mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges → metaIsWritable metas (b.key i) = true →
      accCallerWritable mid (b.slotPtr i.val) = true) ∧
    (∀ off, off < (b.acct i).data.size →
      mid.mem (b.dataPtr i.val + UInt64.ofNat off) = byteArrayRead (b.acct i).data off) ∧
    (∀ off, off + 4 ≤ (b.acct i).data.size →
      mid.readU32 (b.dataPtr i.val + UInt64.ofNat off) = byteArrayReadU32 (b.acct i).data off) ∧
    (∀ off, off + 8 ≤ (b.acct i).data.size →
      mid.readU64 (b.dataPtr i.val + UInt64.ofNat off) = byteArrayReadU64 (b.acct i).data off) ∧
    (∀ off, off + 32 ≤ (b.acct i).data.size →
      readPubkey mid (b.dataPtr i.val + UInt64.ofNat off) = byteArrayReadPubkey (b.acct i).data off) := by
  have hHdr := b.hdr_unchanged_of_inDirtyDataSlots hFr ndi
  obtain ⟨hKey, hOwn, hLen, _⟩ := b.slot_hdr_info_of_unchanged ndi hHdr
  have hv88 : SpanValid (b.slotPtr i.val) 88 :=
    slot_spanValid (slot_base_span (Nat.le_trans (Nat.le_add_right 88 _) (Nat.le_add_right _ _))) ndi
  have hD := (b.slot_unchanged_of_memStackOr (hFr.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) ndi
    (by simpa using And.intro (Fin.val_ne_of_ne hne1) (Fin.val_ne_of_ne hne2))).2
  have hv := (b.slot_spanValid ndi).1
  have hSzI : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hFit (off w : Nat) (h : off + w ≤ (b.acct i).data.size) :
      (UInt64.ofNat off).toNat + w ≤ (UInt64.ofNat (b.acct i).data.size).toNat := by
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact h
  refine ⟨hKey, hOwn, hLen, fun hPriv hw => ?_, fun off h => ?_, fun off h => ?_, fun off h => ?_,
    fun off h => ?_⟩
  · have hPre := bundle_callerWritable b ndi hw
    have hu : b.sPre.mem (b.slotPtr i.val + ABI.accIsWritableOffset) =
        mid.mem (b.slotPtr i.val + ABI.accIsWritableOffset) := hHdr.readU8 hv88 (off := 2) (by decide)
    unfold accCallerWritable at hPre ⊢
    rw [hPriv, ← hu]
    exact hPre
  · exact (hD.readU8 hv (hFit off 1 h)).symm.trans (bundle_readDataU8 b ndi h)
  · exact (hD.readU32 hv (hFit off 4 h)).symm.trans (bundle_readDataU32 b ndi h)
  · exact (hD.readU64 hv (hFit off 8 h)).symm.trans (bundle_readDataU64 b ndi h)
  · exact (hD.readPubkey hv (hFit off 32 h)).symm.trans (bundle_readDataPubkey b ndi h)

/-- `IncMintLive` is preserved across `MintTo` (which only writes `mint.supply@36..44` and `dest@64..72`). -/
theorem incMintLive_commit {cfg : IncPoolCfg} {chkKey ownerKey destTokKey : Pubkey} {c : Chain}
    (b : TxSlotBundle c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] claimIx cfg.incProg 8)
    (nd4 : b.nonDup i4 = true) (nd5 : b.nonDup i5 = true)
    (hM : IncMintLive cfg c) (hD : IncDestTokenLive cfg destTokKey c)
    {mid sPost : SvmState}
    (hMem : MemStackOr mid sPost (mintToWrites (b.slotPtr 4) (b.slotPtr 5)))
    (hOpt : mid.readU32 (AccountView.dataPtr (b.slotPtr 4)) = 1)
    (hAuth : readPubkey mid (AccountView.dataPtr (b.slotPtr 4) + 4) = cfg.incAuthKey)
    (hInit : mid.mem (AccountView.dataPtr (b.slotPtr 4) + 45) = 1)
    (hR : TxCommitFrame.SlotReadback b sPost i4) :
    IncMintLive cfg (commitTx c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] sPost) := by
  have hSz4 : (b.acct i4).data.size = 82 := hM.size
  have hSz5 : (b.acct i5).data.size = 165 := hD.size
  have hEnd : (b.dataPtr 4).toNat + 82 < 2 ^ 64 := hSz4 ▸ hR.span_valid.2
  have hData : ((commitTx c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] sPost).acctOrEmpty
      cfg.mintKey).data = readByteArray sPost (b.dataPtr 4) 82 := hSz4 ▸ hR.data_eq
  have hSp4 : SpanValid (b.dataPtr 4) 82 := by
    have hv := (b.slot_spanValid (i := i4) nd4).1
    simpa [hSz4] using hv
  have hD45 := slots_disjoint
    (slot_data_span (b := b) (i := i4) nd4 (w := 82) (by
      rw [hSz4]
      decide))
    (slot_data_subspan (b := b) (i := i5) nd5 (off := 64) (w := 8) (by
      rw [hSz5]
      decide)) (by decide) nd4 nd5
  have h82 : (82 : UInt64).toNat = 82 := rfl
  have hMKeep (off w : Nat) (hOut : off + w ≤ 36 ∨ 44 ≤ off) (hFit : off + w ≤ 82) :
      ∀ x, inSpan (b.dataPtr 4 + UInt64.ofNat off) (UInt64.ofNat w) x → sPost.mem x = mid.mem x := fun x hx => by
    have ⟨h1, h2⟩ := hSp4
    have hWN : (UInt64.ofNat w).toNat = w := Nat.mod_eq_of_lt (by omega)
    have h36 : (36 : UInt64).toNat = 36 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hAddOff : (b.dataPtr 4 + UInt64.ofNat off).toNat = (b.dataPtr 4).toNat + off :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have hAdd36 : (b.dataPtr 4 + 36).toNat = (b.dataPtr 4).toNat + 36 := u64_add_toNat_noWrap (by omega)
    refine hMem x fun (hOr : _ ∨ inSpan (b.dataPtr 4 + 36) 8 x ∨ inSpan (b.dataPtr 5 + 64) 8 x) => ?_
    simp only [inSpan, spansDisjoint] at hx hOr hD45
    omega
  refine {
    exists_ := Option.isSome_iff_exists.mpr ⟨_, hR.lookup⟩
    ownerProg := hR.owner_eq.trans hM.ownerProg
    size := hR.data_size_eq.trans hM.size
    mintAuthOpt := by
      rw [hData, byteArrayReadU32_readByteArray _ _ _ _ (by decide) hEnd]
      have hEq := readU32_eq_of_memEqRange (s1 := sPost) (s2 := mid) (a := b.dataPtr 4 + UInt64.ofNat 0)
        (by simpa [u64_add_0] using (by omega : (b.dataPtr 4).toNat + 4 ≤ 2 ^ 64))
        (hMKeep 0 4 (Or.inl (by decide)) (by decide))
      exact hEq.trans (by simpa [u64_add_0, TxSlotBundle.dataPtr] using hOpt)
    mintAuth := by
      rw [hData, byteArrayReadPubkey_readByteArray _ _ _ _ (by decide) hEnd]
      have hAdd : (b.dataPtr 4 + UInt64.ofNat 4).toNat = (b.dataPtr 4).toNat + 4 :=
        u64_add_ofNat_toNat_noWrap (by omega)
      exact (readPubkey_eq_of_memEqRange (s1 := sPost) (s2 := mid) (a := b.dataPtr 4 + UInt64.ofNat 4)
        (by omega) (hMKeep 4 32 (Or.inl (by decide)) (by decide))).trans hAuth
    initialized := by
      rw [hData, byteArrayRead_readByteArray _ _ _ _ (by decide)]
      have h1 : (UInt64.ofNat 1).toNat = 1 := rfl
      exact (hMKeep 45 1 (Or.inr (by decide)) (by decide) _ ⟨Nat.le_refl _, by omega⟩).trans hInit
  }

end Percolator.Verify.AbstractIncClaimMidReads

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimMidReads."
