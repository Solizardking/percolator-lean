import Percolator.Verify.TypedIncClaimPrefix
import Percolator.Verify.TypedIncClaimMintCpi
import Percolator.Verify.TypedGovUnlockMidReads

/-!
# Post-`claimPrefix` Disjoint-Slot Memory Readback Lemmas

Readback lemmas showing that any slot `i ∉ {1, 2}` preserves its full header and data across
`claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2)`, plus the `IncMintLive` post-`MintTo` helper.
-/

namespace Percolator.Verify.TypedIncClaimMidReads

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedIncentivesSpecs Percolator.Verify.TypedGovUnlockLayout
open Percolator.Verify.TypedGovUnlockPrims Percolator.Verify.TypedGovUnlockMidReads
open Percolator.Verify.TypedIncClaimLayout Percolator.Verify.TypedIncClaimMintStage
open Percolator.Verify.TypedIncClaimPrefixAux Percolator.Verify.TypedIncClaimPrefix

private abbrev i1 : Fin 8 := ⟨1, by decide⟩
private abbrev i2 : Fin 8 := ⟨2, by decide⟩
private abbrev i4 : Fin 8 := ⟨4, by decide⟩
private abbrev i5 : Fin 8 := ⟨5, by decide⟩

private theorem slot_full_toNat {c metas sg ix pid n}
    (b : TxSlotBundle c metas sg ix pid n) (i : Fin n) :
    (UInt64.ofNat (88 + (b.acct i).data.size)).toNat = 88 + (b.acct i).data.size := by
  have hSzI : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  exact Nat.mod_eq_of_lt (by omega)

private theorem slot_spanValid_prefix {c metas sg ix pid n}
    (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} (nd : b.nonDup i = true)
    {w : UInt64} (hw : w.toNat ≤ 88 + (b.acct i).data.size) :
    SpanValid (b.slotPtr i.val) w := by
  have info := b.slot_info nd
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨Nat.le_trans hSt info.1, by
    have := info.2.1
    omega⟩

theorem mid2_unchanged_prefix {c metas sg ix pid}
    {b : TxSlotBundle c metas sg ix pid 8} {mid : SvmState}
    {i : Fin 8} (ndi : b.nonDup i = true) (nd1 : b.nonDup i1 = true) (nd2 : b.nonDup i2 = true)
    (hne1 : i ≠ i1) (hne2 : i ≠ i2)
    (hSz1 : (b.acct i1).data.size = 104) (hSz2 : (b.acct i2).data.size = 160)
    {wi : UInt64} (hwi : wi.toNat ≤ 88 + (b.acct i).data.size)
    (hFr : MemStackOr b.sPre mid (claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2))) :
    AccMemUnchanged b.sPre mid (b.slotPtr i.val) wi := by
  have hFull := slot_full_toNat b i
  have hi : WithinSlot b i (b.slotPtr i.val) wi :=
    slot_base_span (by
      unfold slotSize
      omega)
  have hD1 : spansDisjoint (b.slotPtr i.val) wi (b.dataPtr 1 + EpochPool.totalMintedOff) 8 :=
    slots_disjoint hi (slot_data_subspan (b := b) (i := i1) nd1 (off := EpochPool.totalMintedOff)
      (w := 8) (by
        rw [hSz1]
        decide)) hne1 ndi nd1
  have hD2 : spansDisjoint (b.slotPtr i.val) wi (b.dataPtr 2 + ReceiptCheckpoint.hasClaimedOff) 1 :=
    slots_disjoint hi (slot_data_subspan (b := b) (i := i2) nd2 (off := ReceiptCheckpoint.hasClaimedOff)
      (w := 1) (by
        rw [hSz2]
        decide)) hne2 ndi nd2
  have hInfoI := b.slot_info ndi
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  intro x hx
  have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := by
    unfold inSpan at hx
    have := hInfoI.1
    omega
  have hNotW : ¬ claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2) x := fun hW => hW.elim
    (fun h2 => by
      dsimp only [TxSlotBundle.dataPtr] at hD2
      unfold spansDisjoint at hD2
      unfold inSpan at hx h2
      omega)
    (fun h1 => by
      dsimp only [TxSlotBundle.dataPtr] at hD1
      unfold spansDisjoint at hD1
      unfold inSpan at hx h1
      omega)
  exact (hFr x fun h => h.elim hNotSt hNotW).symm

theorem mid2_accKey_eq {c metas sg ix pid} {b : TxSlotBundle c metas sg ix pid 8} {mid : SvmState}
    {i : Fin 8} (ndi : b.nonDup i = true) (nd1 : b.nonDup i1 = true) (nd2 : b.nonDup i2 = true)
    (hne1 : i ≠ i1) (hne2 : i ≠ i2) (hSz1 : (b.acct i1).data.size = 104) (hSz2 : (b.acct i2).data.size = 160)
    (hFr : MemStackOr b.sPre mid (claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2))) :
    accKey mid (b.slotPtr i.val) = b.key i := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hu := (mid2_unchanged_prefix ndi nd1 nd2 hne1 hne2 hSz1 hSz2 (wi := 88) (by omega) hFr).readPubkey
    (slot_spanValid_prefix b ndi (by omega)) (off := 8) (by decide)
  exact hu.symm.trans (slotHeader b ndi).key

theorem mid2_accOwner_eq {c metas sg ix pid} {b : TxSlotBundle c metas sg ix pid 8} {mid : SvmState}
    {i : Fin 8} (ndi : b.nonDup i = true) (nd1 : b.nonDup i1 = true) (nd2 : b.nonDup i2 = true)
    (hne1 : i ≠ i1) (hne2 : i ≠ i2) (hSz1 : (b.acct i1).data.size = 104) (hSz2 : (b.acct i2).data.size = 160)
    (hFr : MemStackOr b.sPre mid (claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2))) :
    accOwner mid (b.slotPtr i.val) = (b.acct i).owner := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hu := (mid2_unchanged_prefix ndi nd1 nd2 hne1 hne2 hSz1 hSz2 (wi := 88) (by omega) hFr).readPubkey
    (slot_spanValid_prefix b ndi (by omega)) (off := 40) (by decide)
  exact hu.symm.trans (slotHeader b ndi).owner

theorem mid2_dataLen_eq {c metas sg ix pid} {b : TxSlotBundle c metas sg ix pid 8} {mid : SvmState}
    {i : Fin 8} (ndi : b.nonDup i = true) (nd1 : b.nonDup i1 = true) (nd2 : b.nonDup i2 = true)
    (hne1 : i ≠ i1) (hne2 : i ≠ i2) (hSz1 : (b.acct i1).data.size = 104) (hSz2 : (b.acct i2).data.size = 160)
    (hFr : MemStackOr b.sPre mid (claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2))) :
    mid.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hu := (mid2_unchanged_prefix ndi nd1 nd2 hne1 hne2 hSz1 hSz2 (wi := 88) (by omega) hFr).readU64
    (slot_spanValid_prefix b ndi (by omega)) (off := 80) (by decide)
  exact hu.symm.trans (b.slot_info ndi).2.2.2.2.2.2.1

theorem mid2_callerWritable_eq {c metas sg ix pid} {b : TxSlotBundle c metas sg ix pid 8} {mid : SvmState}
    {i : Fin 8} (ndi : b.nonDup i = true) (nd1 : b.nonDup i1 = true) (nd2 : b.nonDup i2 = true)
    (hne1 : i ≠ i1) (hne2 : i ≠ i2) (hSz1 : (b.acct i1).data.size = 104) (hSz2 : (b.acct i2).data.size = 160)
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges) (hw : metaIsWritable metas (b.key i) = true)
    (hFr : MemStackOr b.sPre mid (claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2))) :
    accCallerWritable mid (b.slotPtr i.val) = true := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hPre := bundle_callerWritable b ndi hw
  have hu : b.sPre.mem (b.slotPtr i.val + ABI.accIsWritableOffset) =
      mid.mem (b.slotPtr i.val + ABI.accIsWritableOffset) :=
    (mid2_unchanged_prefix ndi nd1 nd2 hne1 hne2 hSz1 hSz2 (wi := 88) (by omega) hFr).readU8
      (slot_spanValid_prefix b ndi (by omega)) (off := 2) (by decide)
  unfold accCallerWritable at hPre ⊢
  rw [hPriv, ← hu]
  exact hPre

theorem mid2_dataU8_eq {c metas sg ix pid} {b : TxSlotBundle c metas sg ix pid 8} {mid : SvmState}
    {i : Fin 8} (ndi : b.nonDup i = true) (nd1 : b.nonDup i1 = true) (nd2 : b.nonDup i2 = true)
    (hne1 : i ≠ i1) (hne2 : i ≠ i2) (hSz1 : (b.acct i1).data.size = 104) (hSz2 : (b.acct i2).data.size = 160)
    {wi : UInt64} (hwi : wi.toNat ≤ 88 + (b.acct i).data.size) (off : Nat) (hOff : 88 + off < wi.toNat)
    (hFr : MemStackOr b.sPre mid (claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2))) :
    mid.mem (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) = byteArrayRead (b.acct i).data off := by
  have hAdd : AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off = b.slotPtr i.val + UInt64.ofNat (88 + off) := by
    rw [AccountView.dataPtr, UInt64.add_assoc, show ABI.accDataOffset = UInt64.ofNat 88 from rfl, ← UInt64.ofNat_add]
  have hu := (mid2_unchanged_prefix ndi nd1 nd2 hne1 hne2 hSz1 hSz2 hwi hFr).readU8
    (slot_spanValid_prefix b ndi hwi) (off := UInt64.ofNat (88 + off)) (by
      have := wi.toNat_lt
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega)
  rw [hAdd]
  exact hu.symm.trans (by
    rw [← hAdd]
    exact bundle_readDataU8 b ndi (by omega))

theorem mid2_dataU32_eq {c metas sg ix pid} {b : TxSlotBundle c metas sg ix pid 8} {mid : SvmState}
    {i : Fin 8} (ndi : b.nonDup i = true) (nd1 : b.nonDup i1 = true) (nd2 : b.nonDup i2 = true)
    (hne1 : i ≠ i1) (hne2 : i ≠ i2) (hSz1 : (b.acct i1).data.size = 104) (hSz2 : (b.acct i2).data.size = 160)
    {wi : UInt64} (hwi : wi.toNat ≤ 88 + (b.acct i).data.size) (off : Nat) (hOff : 88 + off + 4 ≤ wi.toNat)
    (hFr : MemStackOr b.sPre mid (claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2))) :
    mid.readU32 (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) = byteArrayReadU32 (b.acct i).data off := by
  have hAdd : AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off = b.slotPtr i.val + UInt64.ofNat (88 + off) := by
    rw [AccountView.dataPtr, UInt64.add_assoc, show ABI.accDataOffset = UInt64.ofNat 88 from rfl, ← UInt64.ofNat_add]
  have hu := (mid2_unchanged_prefix ndi nd1 nd2 hne1 hne2 hSz1 hSz2 hwi hFr).readU32
    (slot_spanValid_prefix b ndi hwi) (off := UInt64.ofNat (88 + off)) (by
      have := wi.toNat_lt
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega)
  rw [hAdd]
  exact hu.symm.trans (by
    rw [← hAdd]
    exact bundle_readDataU32 b ndi (by omega))

theorem mid2_dataU64_eq {c metas sg ix pid} {b : TxSlotBundle c metas sg ix pid 8} {mid : SvmState}
    {i : Fin 8} (ndi : b.nonDup i = true) (nd1 : b.nonDup i1 = true) (nd2 : b.nonDup i2 = true)
    (hne1 : i ≠ i1) (hne2 : i ≠ i2) (hSz1 : (b.acct i1).data.size = 104) (hSz2 : (b.acct i2).data.size = 160)
    {wi : UInt64} (hwi : wi.toNat ≤ 88 + (b.acct i).data.size) (off : Nat) (hOff : 88 + off + 8 ≤ wi.toNat)
    (hFr : MemStackOr b.sPre mid (claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2))) :
    mid.readU64 (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) = byteArrayReadU64 (b.acct i).data off := by
  have hAdd : AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off = b.slotPtr i.val + UInt64.ofNat (88 + off) := by
    rw [AccountView.dataPtr, UInt64.add_assoc, show ABI.accDataOffset = UInt64.ofNat 88 from rfl, ← UInt64.ofNat_add]
  have hu := (mid2_unchanged_prefix ndi nd1 nd2 hne1 hne2 hSz1 hSz2 hwi hFr).readU64
    (slot_spanValid_prefix b ndi hwi) (off := UInt64.ofNat (88 + off)) (by
      have := wi.toNat_lt
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega)
  rw [hAdd]
  exact hu.symm.trans (by
    rw [← hAdd]
    exact bundle_readDataU64 b ndi (by omega))

theorem mid2_dataPubkey_eq {c metas sg ix pid} {b : TxSlotBundle c metas sg ix pid 8} {mid : SvmState}
    {i : Fin 8} (ndi : b.nonDup i = true) (nd1 : b.nonDup i1 = true) (nd2 : b.nonDup i2 = true)
    (hne1 : i ≠ i1) (hne2 : i ≠ i2) (hSz1 : (b.acct i1).data.size = 104) (hSz2 : (b.acct i2).data.size = 160)
    {wi : UInt64} (hwi : wi.toNat ≤ 88 + (b.acct i).data.size) (off : Nat) (hOff : 88 + off + 32 ≤ wi.toNat)
    (hFr : MemStackOr b.sPre mid (claimPrefixWrites (b.slotPtr 1) (b.slotPtr 2))) :
    readPubkey mid (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) =
      byteArrayReadPubkey (b.acct i).data off := by
  have hAdd : AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off = b.slotPtr i.val + UInt64.ofNat (88 + off) := by
    rw [AccountView.dataPtr, UInt64.add_assoc, show ABI.accDataOffset = UInt64.ofNat 88 from rfl, ← UInt64.ofNat_add]
  have hu := (mid2_unchanged_prefix ndi nd1 nd2 hne1 hne2 hSz1 hSz2 hwi hFr).readPubkey
    (slot_spanValid_prefix b ndi hwi) (off := UInt64.ofNat (88 + off)) (by
      have := wi.toNat_lt
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega)
  rw [hAdd]
  exact hu.symm.trans (by
    rw [← hAdd]
    exact bundle_readDataPubkey b ndi (by omega))

/-- `IncMintLive` is preserved across `MintTo` (which only writes `mint.supply@36..44` and `dest@64..72`). -/
theorem incMintLive_after_mintTo {cfg : IncPoolCfg} {chkKey ownerKey destTokKey : Pubkey} {c : Chain}
    (b : TxSlotBundle c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] claimIx cfg.incProg 8)
    (nd4 : b.nonDup i4 = true) (nd5 : b.nonDup i5 = true)
    (hM : IncMintLive cfg c) (hD : IncDestTokenLive cfg destTokKey c)
    {mid sPost : SvmState} {mOld mNew : ChainAcct}
    (hMem : MemStackOr mid sPost (mintToWrites (b.slotPtr 4) (b.slotPtr 5)))
    (hOpt : mid.readU32 (AccountView.dataPtr (b.slotPtr 4)) = 1)
    (hAuth : readPubkey mid (AccountView.dataPtr (b.slotPtr 4) + 4) = cfg.incAuthKey)
    (hInit : mid.mem (AccountView.dataPtr (b.slotPtr 4) + 45) = 1)
    (hmOld : c.accts cfg.mintKey = some mOld)
    (hmNew : (commitTx c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] sPost).accts cfg.mintKey = some mNew)
    (hmOwn : mNew.owner = mOld.owner) (hmSz : mNew.data.size = mOld.data.size)
    (hmByte : ∀ k, k < mOld.data.size → byteArrayRead mNew.data k = sPost.mem (b.dataPtr 4 + UInt64.ofNat k))
    (hmU32 : ∀ k, k + 4 ≤ mOld.data.size → byteArrayReadU32 mNew.data k = sPost.readU32 (b.dataPtr 4 + UInt64.ofNat k))
    (hmPk : ∀ k, k + 32 ≤ mOld.data.size →
      byteArrayReadPubkey mNew.data k = readPubkey sPost (b.dataPtr 4 + UInt64.ofNat k)) :
    IncMintLive cfg (commitTx c (claimMetas cfg chkKey ownerKey destTokKey) [ownerKey] sPost) := by
  have hSz4 : (b.acct i4).data.size = 82 := hM.size
  have hSz5 : (b.acct i5).data.size = 165 := hD.size
  have hMOldSz : mOld.data.size = 82 := by simpa [Chain.acctOrEmpty, hmOld] using hM.size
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
    have hOffN : (UInt64.ofNat off).toNat = off := Nat.mod_eq_of_lt (by omega)
    have hWN : (UInt64.ofNat w).toNat = w := Nat.mod_eq_of_lt (by omega)
    have h36 : (36 : UInt64).toNat = 36 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hAddOff : (b.dataPtr 4 + UInt64.ofNat off).toNat = (b.dataPtr 4).toNat + off :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have hAdd36 : (b.dataPtr 4 + 36).toNat = (b.dataPtr 4).toNat + 36 := u64_add_toNat_noWrap (by omega)
    exact hMem x fun hOr => hOr.elim (by unfold inSpan at hx
                                         omega) fun hW => hW.elim
      (fun hM => by dsimp only [TxSlotBundle.dataPtr] at hx hAddOff hAdd36
                    unfold inSpan at hx hM
                    omega)
      (fun hD => by dsimp only [TxSlotBundle.dataPtr] at hx hD45 hAddOff
                    unfold spansDisjoint at hD45
                    unfold inSpan at hx hD
                    omega)
  refine {
    exists_ := by simp [hmNew]
    ownerProg := by
      unfold Chain.acctOrEmpty
      rw [hmNew, hmOwn]
      simpa [Chain.acctOrEmpty, hmOld] using hM.ownerProg
    size := by
      unfold Chain.acctOrEmpty
      rw [hmNew, hmSz]
      exact hMOldSz
    mintAuthOpt := by
      unfold Chain.acctOrEmpty
      rw [hmNew, hmU32 0 (by omega)]
      have h2 := hSp4.2
      have hEq := readU32_eq_of_memEqRange (s1 := sPost) (s2 := mid) (a := b.dataPtr 4 + UInt64.ofNat 0)
        (by simpa [u64_add_0] using (by omega : (b.dataPtr 4).toNat + 4 ≤ 2 ^ 64))
        (hMKeep 0 4 (Or.inl (by decide)) (by decide))
      exact hEq.trans (by simpa [u64_add_0, TxSlotBundle.dataPtr] using hOpt)
    mintAuth := by
      unfold Chain.acctOrEmpty
      rw [hmNew, hmPk 4 (by omega)]
      have h2 := hSp4.2
      have hAdd : (b.dataPtr 4 + UInt64.ofNat 4).toNat = (b.dataPtr 4).toNat + 4 :=
        u64_add_ofNat_toNat_noWrap (by omega)
      exact (readPubkey_eq_of_memEqRange (s1 := sPost) (s2 := mid) (a := b.dataPtr 4 + UInt64.ofNat 4)
        (by omega) (hMKeep 4 32 (Or.inl (by decide)) (by decide))).trans hAuth
    initialized := by
      unfold Chain.acctOrEmpty
      rw [hmNew, hmByte 45 (by omega)]
      have h1 : (UInt64.ofNat 1).toNat = 1 := rfl
      exact (hMKeep 45 1 (Or.inr (by decide)) (by decide) _ ⟨Nat.le_refl _, by omega⟩).trans hInit
  }

end Percolator.Verify.TypedIncClaimMidReads

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimMidReads."
