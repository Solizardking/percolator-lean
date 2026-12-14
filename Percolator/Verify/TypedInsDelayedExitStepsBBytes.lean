import Percolator.Verify.TypedInsDelayedExitDirectCpi
import Percolator.Verify.TypedInsDelayedExitFixture
import LeanSVM.Verify.Hygiene

/-!
# Commit-Agreement & Post-Tx `ByteArray` Helpers for LP B Step (Issue #148)

Provides `serializeTx_agree_eq`, `readChainAcctFromSlot_eq_wAcct`, `bound_of_accts_eq`,
and small `ByteArray` diff lemmas between pre- and post-LP-B account data.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitStepsBBytes

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
  Percolator.Verify.TypedInsDelayedExitBridge
  Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitDirectCpi

private theorem txAccSpecsAux_congr {c1 c2 : Chain} {allMetas : List TxAccMeta}
    {signers : List Pubkey} {sRev : List Pubkey} {ms : List TxAccMeta}
    (hEq : ∀ m ∈ ms, c1.accts m.key = c2.accts m.key) :
    txAccSpecsAux c1 allMetas signers sRev ms = txAccSpecsAux c2 allMetas signers sRev ms := by
  induction ms generalizing sRev with
  | nil => rfl
  | cons m rest ih =>
    unfold txAccSpecsAux
    have hm : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := by
      unfold Chain.acctOrEmpty
      rw [hEq m (List.Mem.head _)]
    rw [hm, ih (fun x hx => hEq x (List.Mem.tail _ hx))]

private theorem readAccsMem_congr {c1 c2 : Chain} {rel : Nat}
    {pairs : List (TxAccMeta × SerializedAccSpec)}
    (hEq : ∀ p ∈ pairs, c1.accts p.1.key = c2.accts p.1.key) :
    readAccsMem c1 rel pairs = readAccsMem c2 rel pairs := by
  induction pairs generalizing rel with
  | nil => rfl
  | cons p rest ih =>
    unfold readAccsMem
    have hp : c1.acctOrEmpty p.1.key = c2.acctOrEmpty p.1.key := by
      unfold Chain.acctOrEmpty
      rw [hEq p (List.Mem.head _)]
    rw [hp, ih (fun x hx => hEq x (List.Mem.tail _ hx))]

theorem serializeTx_agree_eq {c1 c2 : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {progId : Pubkey}
    (hEq : ∀ m ∈ metas, c1.accts m.key = c2.accts m.key)
    (hSlot : c1.slot = c2.slot) (hE1 : c1.epochStartTimestamp = c2.epochStartTimestamp)
    (hE2 : c1.epoch = c2.epoch) (hE3 : c1.leaderScheduleEpoch = c2.leaderScheduleEpoch)
    (hE4 : c1.unixTimestamp = c2.unixTimestamp) (hE5 : c1.rent = c2.rent) :
    txAccSpecs c1 metas sg = txAccSpecs c2 metas sg ∧
    serializeTx c1 metas sg ix progId = serializeTx c2 metas sg ix progId ∧
    (AgaveTxBounds c2 metas sg ix → AgaveTxBounds c1 metas sg ix) ∧
    (∀ hCpi, serializeTxWithCpi c1 metas sg ix progId hCpi =
      serializeTxWithCpi c2 metas sg ix progId hCpi) ∧
    (∀ coreId, serializeLinkedInsTx c1 metas sg ix progId coreId =
      serializeLinkedInsTx c2 metas sg ix progId coreId) := by
  have hSp : txAccSpecs c1 metas sg = txAccSpecs c2 metas sg := txAccSpecsAux_congr hEq
  have hMem : serializeMem c1 metas sg ix progId = serializeMem c2 metas sg ix progId := by
    funext addr
    unfold serializeMem
    dsimp only
    rw [hSp]
    have hRd := readAccsMem_congr (c1 := c1) (c2 := c2)
      (rel := addr.toNat - ACC_MEM_LO.toNat - 8)
      (pairs := metas.zip (txAccSpecs c2 metas sg))
      (fun p hp => hEq p.1 (List.of_mem_zip hp).1)
    rw [hRd]
  have hTx : serializeTx c1 metas sg ix progId = serializeTx c2 metas sg ix progId := by
    unfold serializeTx
    rw [hMem, hSp, hSlot, hE1, hE2, hE3, hE4, hE5]
  refine ⟨hSp, hTx, ?_, fun hCpi => ?_, fun coreId => ?_⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun m hm => ?_, hSp.symm ▸ h3⟩
    have hmEq : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := by
      unfold Chain.acctOrEmpty
      rw [hEq m hm]
    rw [hmEq]
    exact h2 m hm
  · unfold serializeTxWithCpi
    rw [hTx]
  · unfold serializeLinkedInsTx serializeTxWithCpi
    rw [hTx]

theorem readByteArray_eq {s : SvmState} {base : Ptr} {ref : ByteArray}
    (h : ∀ j < ref.size, s.mem (base + UInt64.ofNat j) = byteArrayRead ref j) :
    readByteArray s base ref.size = ref := by
  cases ref with
  | mk arr =>
    unfold readByteArray
    congr 1
    apply Array.ext (by simp [ByteArray.size])
    intro i hi1 hi2
    simp only [Array.getElem_ofFn]
    have h1 := h i hi2
    unfold byteArrayRead at h1
    simp only [ByteArray.size, hi2, ↓reduceDIte] at h1
    exact h1

theorem readChainAcctFromSlot_eq_wAcct {s : SvmState} {k own : Pubkey} {p : Ptr} {ref : ByteArray}
    (hO : accOwner s p = own)
    (hL : s.readU64 (p + ABI.accLamportsOffset) = 10000000)
    (hDL : s.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat ref.size)
    (hSzLt : ref.size < 2 ^ 64)
    (hBytes : ∀ j < ref.size, s.mem (AccountView.dataPtr p + UInt64.ofNat j) = byteArrayRead ref j) :
    readChainAcctFromSlot s k p false = wAcct k own ref := by
  have hDLNat : (s.readU64 (p + ABI.accDataLenOffset)).toNat = ref.size := by
    rw [hDL]
    exact UInt64.toNat_ofNat_of_lt (by simpa [UInt64.size] using hSzLt)
  unfold readChainAcctFromSlot wAcct
  dsimp only
  rw [show readPubkey s (AccountView.ownerPtr p) = own from hO, hL, hDLNat,
    readByteArray_eq hBytes]

theorem bound_of_accts_eq {c1 c2 : Chain} {nav : PoolNavState}
    (hB : Bound fTrack c1 nav)
    (hMkt : c2.accts fMktKey = c1.accts fMktKey)
    (hIns : c2.accts fInsPool = c1.accts fInsPool)
    (hBuf : c2.accts fBufPool = c1.accts fBufPool) :
    Bound fTrack c2 nav :=
  { market := hMkt.trans hB.market
    live := hB.live, marketId := hB.marketId, insuranceAuthority := hB.insuranceAuthority
    bufferAuthority := hB.bufferAuthority, cap := hB.cap
    insurancePool := by
      obtain ⟨pa, hget, rest⟩ := hB.insurancePool
      exact ⟨pa, hIns.trans hget, rest⟩
    bufferPool := by
      obtain ⟨pa, hget, rest⟩ := hB.bufferPool
      exact ⟨pa, hBuf.trans hget, rest⟩
    cash := hB.cash }

theorem fPool_diff_lpB :
    (∀ j : Fin 168, ¬(16 ≤ j.val ∧ j.val < 24) →
      byteArrayRead (fPoolData 0 1 2000) j.val = byteArrayRead (fPoolData 0 1 1900) j.val) ∧
    (∀ d : Fin 8, u64Byte 1900 d.val = byteArrayRead (fPoolData 0 1 1900) (16 + d.val)) := by
  decide +kernel

theorem fDex_diff_lpB :
    (∀ j : Fin 136, ¬(104 ≤ j.val ∧ j.val < 112) → ¬(88 ≤ j.val ∧ j.val < 96) →
      byteArrayRead (fDexData 6000 4000) j.val = byteArrayRead (fDexData 5800 3800) j.val) ∧
    (∀ d : Fin 8, u64Byte 3800 d.val = byteArrayRead (fDexData 5800 3800) (104 + d.val)) ∧
    (∀ d : Fin 8, u64Byte 5800 d.val = byteArrayRead (fDexData 5800 3800) (88 + d.val)) := by
  decide +kernel

theorem fMkt_diff_lpB :
    (∀ j : Fin 464, ¬(184 ≤ j.val ∧ j.val < 192) →
      byteArrayRead (fMktData 4000) j.val = byteArrayRead (fMktData 3800) j.val) ∧
    (∀ d : Fin 8, u64Byte 3800 d.val = byteArrayRead (fMktData 3800) (184 + d.val)) ∧
    byteArrayReadU64 (fMktData 4000) MktOff.insFronted.toNat = 0 ∧
    byteArrayRead (fMktData 4000) MktOff.status.toNat = 0 := by
  decide +kernel

theorem mem_word_byte_eq {s : SvmState} {base off : Ptr} {v : UInt64} {j : Nat}
    (hR : s.readU64 (base + off) = v) (hLo : off.toNat ≤ j) (hHi : j < off.toNat + 8)
    (hNoWrap : off.toNat + 8 < 2 ^ 64) :
    s.mem (base + UInt64.ofNat j) = u64Byte v (j - off.toNat) := by
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  have hEq : UInt64.ofNat j = off + UInt64.ofNat (j - off.toNat) := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    have h1 : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt (by omega)
    have h2 : (UInt64.ofNat (j - off.toNat)).toNat = j - off.toNat :=
      UInt64.toNat_ofNat_of_lt (by omega)
    have h3 : (off + UInt64.ofNat (j - off.toNat)).toNat =
        off.toNat + (UInt64.ofNat (j - off.toNat)).toNat := u64_add_toNat_noWrap (by omega)
    change (UInt64.ofNat j).toNat = (off + UInt64.ofNat (j - off.toNat)).toNat
    omega
  rw [hEq, ← UInt64.add_assoc, ← hR]
  exact (u64Byte_memReadU64 s.mem (base + off) (j - off.toNat) (by omega)).symm

theorem fVault_diff_lpB :
    (∀ j : Fin 165, ¬(64 ≤ j.val ∧ j.val < 72) →
      byteArrayRead (fTokData fVaultKey 10000) j.val =
        byteArrayRead (fTokData fVaultKey 9800) j.val) ∧
    (∀ d : Fin 8, u64Byte 9800 d.val = byteArrayRead (fTokData fVaultKey 9800) (64 + d.val)) := by
  decide +kernel

theorem fSrcB_diff_lpB :
    (∀ j : Fin 165, ¬(64 ≤ j.val ∧ j.val < 72) →
      byteArrayRead (fTokData fOwnerB 5000) j.val =
        byteArrayRead (fTokData fOwnerB 5200) j.val) ∧
    (∀ d : Fin 8, u64Byte 5200 d.val = byteArrayRead (fTokData fOwnerB 5200) (64 + d.val)) := by
  decide +kernel

#print axioms serializeTx_agree_eq
#print axioms readChainAcctFromSlot_eq_wAcct
#print axioms fPool_diff_lpB
#print axioms fDex_diff_lpB
#print axioms fMkt_diff_lpB
#print axioms fVault_diff_lpB
#print axioms fSrcB_diff_lpB

end Percolator.Verify.TypedInsDelayedExitStepsBBytes

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitStepsBBytes."
