import Percolator.Verify.AbstractLinkedCpiListCommitEq
import LeanSVM.Verify.Hygiene

/-!
Slot agreement with the commit of the current state (Issue #176).

`slotAgree_commit`: at any state `q` of an outer transaction, a non-duplicate slot whose header bytes
`[p, p + 40)` and data-length word are the serialized ones shows the account of the commit
`commitTx c metas sg q`, provided the slot is writable in the outer transaction or its bytes
`[p + 40, p + 88 + len)` are the serialized ones. This is the `SlotAgree` hypothesis of
`AbstractLinkedCpiListReplay.list_replay` with `cM := commitTx c metas sg q`, and it holds both for a
pre-CPI state and for the state after an earlier linked CPI (a committed writeback only touches the
`[p + 40, p + 88 + len)` bytes of writable accounts).
-/
namespace Percolator.Verify.AbstractLinkedCpiListAgree

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractLinkedCpiListSpec

theorem slotAgree_commit {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {q : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) {j : Nat} (hj : j < metas.length)
    (hNd : ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false)
    (hHdr : ∀ x : Ptr, (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 40 →
      q.mem x = (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).mem x)
    (hLen : q.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset) =
      ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).dataLen)
    (hBody : metaIsWritable metas (metas[j]'hj).key = true ∨
      ∀ x : Ptr, (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 40 ≤ x.toNat →
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 +
          ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).dataLen.toNat →
        q.mem x = (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).mem x) :
    SlotAgree (commitTx c metas sg q) q (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (metas[j]'hj).key := by
  generalize hpD : accPtr ACC_MEM_LO (txAccSpecs c metas sg) j = p at hHdr hLen hBody ⊢
  generalize hkD : (metas[j]'hj).key = key at hBody ⊢
  let s := serializeLinkedCoreTx coreId c metas sg ix modId hCpi
  have hSL : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  have hjS : j < (txAccSpecs c metas sg).length := hSL ▸ hj
  have hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c metas sg) (UInt64.ofNat ix.size) :=
    serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  obtain ⟨hb1, hb2, hb3, _, hb5, hb6⟩ := nonDup_slot_bounds hv hjS hNd
  rw [hb3, hpD] at hb5
  rw [hpD] at hb2 hb6
  generalize hdD : ((txAccSpecs c metas sg)[j]'hjS).dataLen = dl at hLen hBody hb5
  have hInfo := txAccSpecs_nonDup_fields c metas sg hj hNd
  rw [hkD] at hInfo
  have hSV := hv.slotsValid j hjS
  simp only [ValidAccSlot, show ((txAccSpecs c metas sg)[j]'hjS).isDup = false from hNd, Bool.false_eq_true,
    ↓reduceIte] at hSV
  rw [hpD] at hSV
  have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hHiP : p.toNat + 88 + dl.toNat < 2 ^ 64 := by omega
  have hHdrB (off : Nat) (ho : off < 40) : q.mem (p + UInt64.ofNat off) = s.mem (p + UInt64.ofNat off) := by
    have hA : (p + UInt64.ofNat off).toNat = p.toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
    exact hHdr _ (by omega) (by omega)
  have hM0 : q.mem p = ABI.nonDupMarker := by
    have h0 := hHdrB 0 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
    exact h0.trans hSV.1
  have hKeyEq : readPubkey q (AccountView.keyPtr p) = key := by
    have hOff : (AccountView.keyPtr p).toNat = p.toNat + 8 := u64_add_toNat_noWrap (by
      have : ABI.accKeyOffset.toNat = 8 := rfl
      omega)
    have hNW : (AccountView.keyPtr p).toNat + 32 ≤ 2 ^ 64 := by omega
    refine (readPubkey_eq_of_memEqRange (s1 := q) (s2 := s) hNW fun x hx => ?_).trans
      (hSV.2.2.2.2.1.trans hInfo.1)
    unfold inSpan at hx
    have h32 : (32 : UInt64).toNat = 32 := rfl
    rw [hOff, h32] at hx
    exact hHdr x (by omega) (by omega)
  have hExB : q.mem (p + ABI.accIsExecutableOffset) = ((txAccSpecs c metas sg)[j]'hjS).isExecutable :=
    (hHdrB 3 (by decide)).trans hSV.2.2.2.1
  have hExC : (q.mem (p + ABI.accIsExecutableOffset) == 0) = !(c.acctOrEmpty key).executable := by
    rw [hExB, hInfo.2.2.2.2.2.1]
    cases (c.acctOrEmpty key).executable
    · decide
    · decide
  have hStH : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLo8 : ACC_MEM_LO.toNat + 8 ≤ p.toNat := by
    have hP := hv.accPtr_toNat (Nat.le_of_lt hjS)
    rw [hpD] at hP
    omega
  by_cases hW : metaIsWritable metas key = true
  · have hcM := commitTx_writable_at_slot c metas sg q hW hj hkD hNd
    rw [hpD] at hcM
    have hAcc : (commitTx c metas sg q).acctOrEmpty key =
        readChainAcctFromSlot q key p (c.acctOrEmpty key).executable := by
      have h : (commitTx c metas sg q).acctOrEmpty key =
          (match (commitTx c metas sg q).accts key with
            | some a => a
            | none => { key := key, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty,
                        executable := false }) := rfl
      rw [h, hcM]
    have hSz : ((commitTx c metas sg q).acctOrEmpty key).data.size = dl.toNat := by
      rw [hAcc, readChainAcctFromSlot_size, hLen]
    have f1 : ((commitTx c metas sg q).acctOrEmpty key).owner = readPubkey q (AccountView.ownerPtr p) := by
      rw [hAcc]
      rfl
    have f2 : ((commitTx c metas sg q).acctOrEmpty key).lamports = q.readU64 (p + ABI.accLamportsOffset) := by
      rw [hAcc]
      rfl
    have f3 : (q.mem (p + ABI.accIsExecutableOffset) == 0) =
        !((commitTx c metas sg q).acctOrEmpty key).executable := by
      rw [hAcc]
      exact hExC
    have f4 : p.toNat + 88 + ((commitTx c metas sg q).acctOrEmpty key).data.size < 2 ^ 64 := by
      rw [hSz]
      exact hHiP
    refine ⟨f1, f2, by rw [hSz, hLen, UInt64.ofNat_toNat], hM0, f3, hKeyEq, fun d hd => ?_, hLo8, f4⟩
    rw [hSz] at hd
    rw [hAcc]
    exact readChainAcctFromSlot_byte q key p _ d (hLen.symm ▸ hd)
  · have hRO : metaIsWritable metas key = false := by
      cases h : metaIsWritable metas key
      · rfl
      · exact absurd h hW
    have hBd := hBody.resolve_left hW
    have hAcc : (commitTx c metas sg q).acctOrEmpty key = c.acctOrEmpty key := by
      unfold Chain.acctOrEmpty
      rw [commitTx_readOnly_eq c metas sg q hRO]
    have hSzC : (c.acctOrEmpty key).data.size = dl.toNat := by
      have hBnd : (c.acctOrEmpty key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
        hkD ▸ bounds.2.1 (metas[j]'hj) (List.getElem_mem _)
      rw [← hdD, hInfo.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hReg (x : Ptr) (h1 : p.toNat ≤ x.toNat) (h2 : x.toNat < p.toNat + 88 + dl.toNat) : q.mem x = s.mem x := by
      by_cases h : x.toNat < p.toNat + 40
      · exact hHdr x h1 h
      · exact hBd x (by omega) h2
    have hOwn : readPubkey q (AccountView.ownerPtr p) = (c.acctOrEmpty key).owner := by
      have hOff : (AccountView.ownerPtr p).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by
        have : ABI.accOwnerOffset.toNat = 40 := rfl
        omega)
      have hNW : (AccountView.ownerPtr p).toNat + 32 ≤ 2 ^ 64 := by omega
      refine (readPubkey_eq_of_memEqRange (s1 := q) (s2 := s) hNW fun x hx => ?_).trans
        (hSV.2.2.2.2.2.1.trans hInfo.2.1)
      unfold inSpan at hx
      have h32 : (32 : UInt64).toNat = 32 := rfl
      rw [hOff, h32] at hx
      exact hReg x (by omega) (by omega)
    have hLam : q.readU64 (p + ABI.accLamportsOffset) = (c.acctOrEmpty key).lamports := by
      have hOff : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 := u64_add_toNat_noWrap (by
        have : ABI.accLamportsOffset.toNat = 72 := rfl
        omega)
      refine (readU64_eq_of_memEqRange (s1 := q) (s2 := s) (by omega) fun x hx => ?_).trans
        (hSV.2.2.2.2.2.2.1.trans hInfo.2.2.1)
      unfold inSpan at hx
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [hOff, h8] at hx
      exact hReg x (by omega) (by omega)
    have g3 : (q.mem (p + ABI.accIsExecutableOffset) == 0) =
        !((commitTx c metas sg q).acctOrEmpty key).executable := by
      rw [hAcc]
      exact hExC
    have g4 : p.toNat + 88 + ((commitTx c metas sg q).acctOrEmpty key).data.size < 2 ^ 64 := by
      rw [hAcc, hSzC]
      exact hHiP
    refine ⟨by rw [hAcc, hOwn], by rw [hAcc, hLam], by rw [hAcc, hSzC, hLen, UInt64.ofNat_toNat], hM0, g3,
      hKeyEq, fun d hd => ?_, hLo8, g4⟩
    rw [hAcc] at hd ⊢
    have hd' : d < dl.toNat := hSzC ▸ hd
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hD : (AccountView.dataPtr p + UInt64.ofNat d).toNat = p.toNat + 88 + d := by
      rw [AccountView.dataPtr, u64_add_ofNat_toNat_noWrap (by
        rw [u64_add_toNat_noWrap (by omega)]
        omega), u64_add_toNat_noWrap (by omega)]
      rfl
    rw [hReg _ (by omega) (by omega), ← hpD]
    subst hkD
    exact (serializeTx_data_byte c metas sg ix modId bounds.2.1 bounds.2.2 hj hNd hd).symm

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpiListAgree."
end Percolator.Verify.AbstractLinkedCpiListAgree
