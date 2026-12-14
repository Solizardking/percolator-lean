import Percolator.Verify.TypedAuthenticCoreReplay
import Percolator.Verify.TypedAuthenticModuleCpiStage

/-!
Exact marshaling equivalence for 7-account `.committed`-mode Core pool CPIs:
given a 10-slot module transaction `s := serializeLinkedCoreTx coreId c metas sg ix modId hCpi`,
a pre-CPI state `cpiStart` writing only stack and slots 0..1 data, `cMid := commitTx c metas sg cpiStart`,
and a staged 7-account Core CPI `wire` succeeding under `AuthenticCpi`, proves that the marshaled
Core callee state `cs` matches `serializeTx cMid cpiMetas [kAuth] cpiIx coreId` byte-for-byte
and replays via `replay_core_pool_handler` to an exact top-level Core execution `cs2'`.
-/
namespace Percolator.Verify.TypedAuthenticLinkedMarshal

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers
open Percolator.Verify.TypedAuthenticCorePoolVm Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticCoreReplay

/-- Readback of slot `k < 10` in `cMid := commitTx c metas sg cpiStart`:
if `cpiStart` only mutates stack and slot 0/1 data (with slots 0, 1 writable in `metas`),
then every slot `k < 10` in `cMid.acctOrEmpty` matches `cpiStart` in header and all data bytes. -/
theorem cMid_slot_agree {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {cpiStart : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ k : Fin 10, ((txAccSpecs c metas sg)[k.val]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hFr : MemStackOr (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (specs[0]'(by
        rw [txAccSpecs_length]
        omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (specs[1]'(by
        rw [txAccSpecs_length]
        omega)).dataLen x))
    (k : Fin 10) :
    let specs := txAccSpecs c metas sg
    let p : AccountView := accPtr ACC_MEM_LO specs k.val
    let key := (metas[k.val]'(by omega)).key
    let a := (commitTx c metas sg cpiStart).acctOrEmpty key
    let specK := specs[k.val]'(by
      rw [txAccSpecs_length]
      omega)
    a.key = key ∧ a.owner = readPubkey cpiStart p.ownerPtr ∧
    a.lamports = cpiStart.readU64 (p + ABI.accLamportsOffset) ∧
    a.data.size = specK.dataLen.toNat ∧
    cpiStart.readU64 (p + ABI.accDataLenOffset) = specK.dataLen ∧
    a.executable = (specK.isExecutable != 0) ∧
    cpiStart.mem p = ABI.nonDupMarker ∧
    (cpiStart.mem (p + ABI.accIsExecutableOffset) == 0) = !a.executable ∧
    readPubkey cpiStart p.keyPtr = key ∧
    (∀ d, d < specK.dataLen.toNat → byteArrayRead a.data d = cpiStart.mem (p.dataPtr + UInt64.ofNat d)) := by
  intro specs p key a specK
  let s := serializeLinkedCoreTx coreId c metas sg ix modId hCpi
  have hv : ValidSerializedInput s ACC_MEM_LO specs (UInt64.ofNat ix.size) :=
    serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hSL : 10 ≤ specs.length := by
    rw [txAccSpecs_length]
    exact hLen
  obtain ⟨hbk1, hbk2, hbk3, _, hbk5, hbk6⟩ := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le k.isLt hSL) (hNd k)
  rw [hbk3] at hbk5
  have hPDef : p = accPtr ACC_MEM_LO specs k.val := rfl
  have hPkLo : STACK_MEM_HI.toNat ≤ p.toNat := by
    rw [hPDef]
    omega
  have hPkHi : p.toNat + 88 + specK.dataLen.toNat < 2 ^ 64 := by
    rw [hPDef]
    change (accPtr ACC_MEM_LO specs k.val).toNat + 88 +
      (specs[k.val]'(Nat.lt_of_lt_of_le k.isLt hSL)).dataLen.toNat < 2 ^ 64
    omega
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hPreInfo := txAccSpecs_nonDup_fields c metas sg (Nat.lt_of_lt_of_le k.isLt hLen) (hNd k)
  have hKeySp : specK.key = key := hPreInfo.1
  have hNdK : (specs[k.val]'(Nat.lt_of_lt_of_le k.isLt hSL)).isDup = false := hNd k
  have hSlotVal := hv.slotsValid k.val (Nat.lt_of_lt_of_le k.isLt hSL)
  simp only [ValidAccSlot, hNdK, Bool.false_eq_true, ↓reduceIte] at hSlotVal
  have hHdrEq : ∀ off : Nat, off < 88 → cpiStart.mem (p + UInt64.ofNat off) = s.mem (p + UInt64.ofNat off) := by
    intro off hoff
    have hAdd : (p + UInt64.ofNat off).toNat = p.toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
    refine hFr _ fun hSR => ?_
    rcases hSR with hLo | hW
    · omega
    · rcases hW with h0 | h1
      · obtain ⟨_, _, h03, _, h05, h06⟩ := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le (by decide : 0 < 10) hSL) (hNd 0)
        rw [h03] at h05
        have hD0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat =
            (accPtr ACC_MEM_LO specs 0).toNat + 88 := by
          rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega)]
          rfl
        unfold inSpan at h0
        change (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat ≤ (p + UInt64.ofNat off).toNat ∧
          (p + UInt64.ofNat off).toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat +
            (specs[0]'(Nat.lt_of_lt_of_le (by decide : 0 < 10) hSL)).dataLen.toNat at h0
        rw [hD0, hAdd, hPDef] at h0
        by_cases hk0 : k.val = 0
        · rw [hk0] at h0
          omega
        · have hd := slot_disj_other hv (Nat.lt_of_lt_of_le k.isLt hSL)
            (Nat.lt_of_lt_of_le (by decide : 0 < 10) hSL) hk0
          omega
      · obtain ⟨_, _, h13, _, h15, h16⟩ := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL) (hNd 1)
        rw [h13] at h15
        have hD1 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat =
            (accPtr ACC_MEM_LO specs 1).toNat + 88 := by
          rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega)]
          rfl
        unfold inSpan at h1
        change (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat ≤ (p + UInt64.ofNat off).toNat ∧
          (p + UInt64.ofNat off).toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat +
            (specs[1]'(Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL)).dataLen.toNat at h1
        rw [hD1, hAdd, hPDef] at h1
        by_cases hk1 : k.val = 1
        · rw [hk1] at h1
          omega
        · have hd := slot_disj_other hv (Nat.lt_of_lt_of_le k.isLt hSL)
            (Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL) hk1
          omega
  have hRdU64 (off : UInt64) (ho : off.toNat + 8 ≤ 88) : cpiStart.readU64 (p + off) = s.readU64 (p + off) := by
    have hOff : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    unfold inSpan at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [hOff, h8] at hx
    have hX : x = p + UInt64.ofNat (x.toNat - p.toNat) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [hX]
    exact hHdrEq _ (by omega)
  have hRdPk (off : UInt64) (ho : off.toNat + 32 ≤ 88) : readPubkey cpiStart (p + off) = readPubkey s (p + off) := by
    have h8 (j : Nat) (hj : j < 4) : cpiStart.readU64 (p + off + UInt64.ofNat (8 * j)) =
        s.readU64 (p + off + UInt64.ofNat (8 * j)) := by
      rw [u64_add_assoc]
      have hOf : (off + UInt64.ofNat (8 * j)).toNat = off.toNat + 8 * j := u64_add_ofNat_toNat_noWrap (by omega)
      exact hRdU64 _ (by omega)
    unfold readPubkey
    have r0 := h8 0 (by decide)
    rw [show UInt64.ofNat (8 * 0) = 0 from rfl, u64_add_0] at r0
    rw [r0, show (8 : UInt64) = UInt64.ofNat (8 * 1) from rfl, h8 1 (by decide),
      show (16 : UInt64) = UInt64.ofNat (8 * 2) from rfl, h8 2 (by decide),
      show (24 : UInt64) = UInt64.ofNat (8 * 3) from rfl, h8 3 (by decide)]
  have hM0 : cpiStart.mem p = ABI.nonDupMarker := by
    have h0 := hHdrEq 0 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
    exact h0.trans hSlotVal.1
  have hKeyEq : readPubkey cpiStart p.keyPtr = key :=
    (hRdPk ABI.accKeyOffset (by decide)).trans (hSlotVal.2.2.2.2.1.trans hKeySp)
  have hOwnEq : readPubkey cpiStart p.ownerPtr = specK.owner :=
    (hRdPk ABI.accOwnerOffset (by decide)).trans hSlotVal.2.2.2.2.2.1
  have hLamEq : cpiStart.readU64 (p + ABI.accLamportsOffset) = specK.lamports :=
    (hRdU64 ABI.accLamportsOffset (by decide)).trans hSlotVal.2.2.2.2.2.2.1
  have hDlEq : cpiStart.readU64 (p + ABI.accDataLenOffset) = specK.dataLen :=
    (hRdU64 ABI.accDataLenOffset (by decide)).trans hbk3
  have hExByte : cpiStart.mem (p + ABI.accIsExecutableOffset) = specK.isExecutable :=
    (hHdrEq 3 (by decide)).trans hSlotVal.2.2.2.1
  have hSpEx : (specK.isExecutable != 0) = (c.acctOrEmpty key).executable := by
    rw [hPreInfo.2.2.2.2.2.1]
    cases (c.acctOrEmpty key).executable
    · decide
    · decide
  have hExEq : (cpiStart.mem (p + ABI.accIsExecutableOffset) == 0) = !(specK.isExecutable != 0) := by
    rw [hExByte, hPreInfo.2.2.2.2.2.1]
    cases (c.acctOrEmpty key).executable
    · decide
    · decide
  by_cases hWrt : metaIsWritable metas key = true
  · have hCom := commitTx_writable_at_slot c metas sg cpiStart hWrt (Nat.lt_of_lt_of_le k.isLt hLen) rfl (hNd k)
    have hAEq : a = readChainAcctFromSlot cpiStart key p (c.acctOrEmpty key).executable := by
      dsimp only [a]
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup hCom]
    refine ⟨?_, ?_, ?_, ?_, hDlEq, ?_, hM0, ?_, hKeyEq, ?_⟩
    · rw [hAEq]
      rfl
    · rw [hAEq]
      rfl
    · rw [hAEq]
      rfl
    · rw [hAEq, readChainAcctFromSlot_size, hDlEq]
    · rw [hAEq]
      exact hSpEx.symm
    · rw [hAEq]
      exact hSpEx ▸ hExEq
    · intro d hd
      rw [hAEq]
      exact readChainAcctFromSlot_byte cpiStart key p _ d (hDlEq ▸ hd)
  · have hRO : metaIsWritable metas key = false := Bool.eq_false_iff.mpr hWrt
    have hKNe0 : k.val ≠ 0 := fun h0 => hWrt (by simpa [key, h0] using hW0)
    have hKNe1 : k.val ≠ 1 := fun h1 => hWrt (by simpa [key, h1] using hW1)
    have hCom := commitTx_readOnly_eq c metas sg cpiStart hRO
    have hAEq : a = c.acctOrEmpty key := by
      dsimp only [a, Chain.acctOrEmpty]
      rw [hCom]
    have hDataEq : ∀ d, d < specK.dataLen.toNat →
        cpiStart.mem (AccountView.dataPtr p + UInt64.ofNat d) =
          s.mem (AccountView.dataPtr p + UInt64.ofNat d) := by
      intro d hd
      have hd2 : d < (specs[k.val]'(Nat.lt_of_lt_of_le k.isLt hSL)).dataLen.toNat := hd
      have hD : (AccountView.dataPtr p + UInt64.ofNat d).toNat = p.toNat + 88 + d := by
        rw [AccountView.dataPtr, u64_add_ofNat_toNat_noWrap (by
          rw [u64_add_toNat_noWrap (by omega)]
          have : ABI.accDataOffset.toNat = 88 := rfl
          omega), u64_add_toNat_noWrap (by omega)]
        rfl
      refine hFr _ fun hSR => ?_
      rcases hSR with hLo | hW
      · omega
      · rcases hW with h0 | h1
        · obtain ⟨_, _, h03, _, h05, h06⟩ := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le (by decide : 0 < 10) hSL) (hNd 0)
          rw [h03] at h05
          have hD0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat =
              (accPtr ACC_MEM_LO specs 0).toNat + 88 := by
            rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega)]
            rfl
          have hd0 := slot_disj_other hv (Nat.lt_of_lt_of_le k.isLt hSL)
            (Nat.lt_of_lt_of_le (by decide : 0 < 10) hSL) hKNe0
          unfold inSpan at h0
          change (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat ≤
              (AccountView.dataPtr p + UInt64.ofNat d).toNat ∧
            (AccountView.dataPtr p + UInt64.ofNat d).toNat <
              (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat +
                (specs[0]'(Nat.lt_of_lt_of_le (by decide : 0 < 10) hSL)).dataLen.toNat at h0
          rw [hD0, hD, hPDef] at h0
          omega
        · obtain ⟨_, _, h13, _, h15, h16⟩ := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL) (hNd 1)
          rw [h13] at h15
          have hD1 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat =
              (accPtr ACC_MEM_LO specs 1).toNat + 88 := by
            rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega)]
            rfl
          have hd1 := slot_disj_other hv (Nat.lt_of_lt_of_le k.isLt hSL)
            (Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL) hKNe1
          unfold inSpan at h1
          change (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat ≤
              (AccountView.dataPtr p + UInt64.ofNat d).toNat ∧
            (AccountView.dataPtr p + UInt64.ofNat d).toNat <
              (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat +
                (specs[1]'(Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL)).dataLen.toNat at h1
          rw [hD1, hD, hPDef] at h1
          omega
    have hSzEq : (c.acctOrEmpty key).data.size = specK.dataLen.toNat := by
      have hBnd : (c.acctOrEmpty key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
        bounds.2.1 (metas[k.val]'(by omega)) (List.getElem_mem _)
      have hLt : (c.acctOrEmpty key).data.size < 2 ^ 64 := by omega
      rw [hPreInfo.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
    refine ⟨?_, by rw [hAEq, hOwnEq, hPreInfo.2.1], by rw [hAEq, hLamEq, hPreInfo.2.2.1],
      by rw [hAEq, hSzEq], hDlEq, by rw [hAEq, hSpEx], hM0, ?_, hKeyEq, fun d hd => ?_⟩
    · rw [hAEq]
      unfold Chain.acctOrEmpty
      cases hc : c.accts key with
      | none => rfl
      | some ac => exact c.keysConsistent key ac hc
    · rw [hAEq, ← hSpEx]
      exact hExEq
    · rw [hAEq, hDataEq d hd]
      exact (serializeTx_data_byte c metas sg ix modId bounds.2.1 bounds.2.2
        (Nat.lt_of_lt_of_le k.isLt hLen) (hNd k) (hSzEq.symm ▸ hd)).symm

#print axioms cMid_slot_agree
end Percolator.Verify.TypedAuthenticLinkedMarshal
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticLinkedMarshal."
