import Percolator.Verify.TypedGovAllocTailFrame

/-!
# Full `allocTail` `SlotBody` Preservation (Shared by Gov Op 6 & Inc Op 5)

Composes conditional `systemTransfer`, `allocWithSeeds_slotBody`, and `assignWithSeeds_slotBody`
into a single polymorphic lemma `allocTail_slotBody_or_zero`:
- For every non-duplicate slot `j ≠ 1`, `SlotBody (slotOf j)` is preserved byte-for-byte.
- On slot `1`, pre-state `data.size = 0` and post-state first 4 data bytes (magic) are all `0`.
-/

namespace Percolator.Verify.TypedGovAllocAllFrame

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractGovOpTailA Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovAllocFrame Percolator.Verify.TypedGovAllocTailFrame

theorem allocTail_slotBody_or_zero {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {mid sPost : SvmState} {progIdPtr seedBuf : Ptr}
    {szAlloc lamports : UInt64}
    (hB : AgaveTxBounds c metas sg ix) (hPidNeSys : pid ≠ systemProgId)
    (hSzAlloc : szAlloc.toNat ≤ ABI.maxPermittedDataIncrease.toNat)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hLen3 : 3 ≤ metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hMidAbv : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → mid.mem x = (serializeTx c metas sg ix pid).mem x)
    (hMidHand : mid.cpiHandler = defaultCpiHandler)
    (hMidSpLo : 512 ≤ mid.stackSp.toNat) (hMidSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMidSys : accKey mid (slotOf c metas sg 2) = systemProgId)
    (hProgPtrLo : STACK_MEM_HI.toNat ≤ progIdPtr.toNat) (hProgPtrNW : progIdPtr.toNat + 32 < 2 ^ 64)
    (hProgVal : readPubkey mid progIdPtr = pid)
    (hProgDisj0 : ∀ x, progIdPtr.toNat ≤ x.toNat → x.toNat < progIdPtr.toNat + 32 →
      ¬ inSlotFull (slotOf c metas sg 0) (c.acctOrEmpty (metas[0]'(by omega)).key).data.size x)
    (hProgDisj1 : ∀ x, progIdPtr.toNat ≤ x.toNat → x.toNat < progIdPtr.toNat + 32 →
      ¬ inSlotFull (slotOf c metas sg 1) (c.acctOrEmpty (metas[1]'(by omega)).key).data.size x)
    (hTail : allocTail (slotOf c metas sg 0) (slotOf c metas sg 1) (slotOf c metas sg 2)
      progIdPtr szAlloc lamports seedBuf mid = .ok () sPost) :
    (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = 0 ∧
    (1 ≠ j → ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      sPost.mem x = (serializeTx c metas sg ix pid).mem x) ∧
    (∀ k, k < 4 → k < (sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset)).toNat →
      sPost.mem (AccountView.dataPtr (slotOf c metas sg 1) + UInt64.ofNat k) = 0) := by
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have hInfo0 := serializeTx_slot_info c metas sg ix pid hB h0lt hnd0
  have hInfo1 := serializeTx_slot_info c metas sg ix pid hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix pid hB h2lt hnd2
  have hInfoJ := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hHi0 : (slotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
  have hHi2 : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
  have hPostTransfer : ∃ s1,
      s1.cpiHandler = defaultCpiHandler ∧
      312 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      accKey s1 (slotOf c metas sg 2) = systemProgId ∧
      readPubkey s1 progIdPtr = pid ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (slotOf c metas sg 0 + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (slotOf c metas sg 1 + ABI.accLamportsOffset) 8 x → s1.mem x = mid.mem x) ∧
      (Token2022.systemAllocateWithSeeds (slotOf c metas sg 2) (slotOf c metas sg 1)
          szAlloc (seedBuf + 8) 4 >>= fun _ =>
        Token2022.systemAssignWithSeeds (slotOf c metas sg 2) (slotOf c metas sg 1)
          progIdPtr (seedBuf + 8) 4) s1 = .ok () sPost := by
    unfold allocTail at hTail
    by_cases hLam : lamports > 0
    · simp only [hLam, ↓reduceIte] at hTail
      obtain ⟨_, s1, hTr, hRest⟩ := (bind_ok_iff ..).mp hTail
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hL0 : (slotOf c metas sg 0 + ABI.accLamportsOffset).toNat = (slotOf c metas sg 0).toNat + 72 := by
        rw [u64_add_toNat_noWrap (by omega), h72]
      have hL1 : (slotOf c metas sg 1 + ABI.accLamportsOffset).toNat = (slotOf c metas sg 1).toNat + 72 := by
        rw [u64_add_toNat_noWrap (by omega), h72]
      have hD01 : spansDisjoint (slotOf c metas sg 0 + ABI.accLamportsOffset) 8
          (slotOf c metas sg 1 + ABI.accLamportsOffset) 8 := by
        have hD : (slotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ (slotOf c metas sg 1).toNat ∨
          (slotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ (slotOf c metas sg 0).toNat :=
          serializeTx_nonDup_disj_slots c metas sg ix pid hB h0lt h1lt (by decide) hnd0 hnd1
        unfold spansDisjoint
        rw [hL0, hL1]
        rcases hD with h | h
        · left
          omega
        · right
          omega
      have hKey01 : accKey mid (slotOf c metas sg 0) ≠ accKey mid (slotOf c metas sg 1) := by
        have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
        have hLo1 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 1).toNat := hInfo1.1
        have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
        have hK0 : (AccountView.keyPtr (slotOf c metas sg 0)).toNat = (slotOf c metas sg 0).toNat + 8 := by
          rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), hK8]
        have hK1 : (AccountView.keyPtr (slotOf c metas sg 1)).toNat = (slotOf c metas sg 1).toNat + 8 := by
          rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), hK8]
        have hEq0 : accKey mid (slotOf c metas sg 0) = (metas[0]'h0lt).key :=
          (slot_pubkey_eq_of_mem_agree (by omega) fun x h1 h2 => hMidAbv x (by omega)).trans hInfo0.2.2.2.1
        have hEq1 : accKey mid (slotOf c metas sg 1) = (metas[1]'h1lt).key :=
          (slot_pubkey_eq_of_mem_agree (by omega) fun x h1 h2 => hMidAbv x (by omega)).trans hInfo1.2.2.2.1
        rw [hEq0, hEq1]
        exact txAccSpecs_nonDup_key_ne c metas sg h0lt h1lt (by decide) hnd0 hnd1
      have hTrOk := systemTransfer_ok (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
        hMidHand (by omega) hMidSpHi hInfo2.1 (by omega) hMidSys
        hInfo0.1 (by omega) hInfo1.1 (by omega) hD01 hKey01 hTr
      have hFr1 := hTrOk.2.2.2.2.2.2.2.2.2.2.2
      have hMem1 : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
          ¬ inSpan (slotOf c metas sg 0 + ABI.accLamportsOffset) 8 x →
          ¬ inSpan (slotOf c metas sg 1 + ABI.accLamportsOffset) 8 x → s1.mem x = mid.mem x :=
        fun x hx hN0 hN1 => hFr1 x fun hBad => hBad.elim (by omega) fun hL => hL.elim hN0 hN1
      have h200 : (200 : UInt64).toNat = 200 := rfl
      refine ⟨s1, hTrOk.2.1.trans hMidHand, ?_, ?_, ?_, ?_, hMem1, hRest⟩
      · rw [hTrOk.1, u64_sub_toNat_noWrap (by omega)]
        omega
      · rw [hTrOk.1, u64_sub_toNat_noWrap (by omega)]
        omega
      · have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := hInfo2.1
        have hK8 : (AccountView.keyPtr (slotOf c metas sg 2)).toNat = (slotOf c metas sg 2).toNat + 8 := by
          have : ABI.accKeyOffset.toNat = 8 := rfl
          rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), this]
        refine (slot_pubkey_eq_of_mem_agree (by omega) fun x h1 h2 => hMem1 x (by omega) ?_ ?_).trans hMidSys
        · intro hIn
          unfold inSpan at hIn
          have hIn2 : inSlotFull (slotOf c metas sg 2) (c.acctOrEmpty (metas[2]'h2lt).key).data.size x :=
            ⟨by omega, by omega⟩
          have hIn0 : inSlotFull (slotOf c metas sg 0) (c.acctOrEmpty (metas[0]'h0lt).key).data.size x :=
            ⟨by omega, by omega⟩
          exact inSlotFull_disjoint_of_ne c metas sg ix pid hB h0lt h2lt (by decide) hnd0 hnd2 hIn2 hIn0
        · intro hIn
          unfold inSpan at hIn
          have hIn2 : inSlotFull (slotOf c metas sg 2) (c.acctOrEmpty (metas[2]'h2lt).key).data.size x :=
            ⟨by omega, by omega⟩
          have hIn1 : inSlotFull (slotOf c metas sg 1) (c.acctOrEmpty (metas[1]'h1lt).key).data.size x :=
            ⟨by omega, by omega⟩
          exact inSlotFull_disjoint_of_ne c metas sg ix pid hB h1lt h2lt (by decide) hnd1 hnd2 hIn2 hIn1
      · refine (slot_pubkey_eq_of_mem_agree (by omega) fun x h1 h2 => hMem1 x (by omega) ?_ ?_).trans hProgVal
        · intro hIn
          unfold inSpan at hIn
          exact hProgDisj0 x h1 h2 ⟨by omega, by omega⟩
        · intro hIn
          unfold inSpan at hIn
          exact hProgDisj1 x h1 h2 ⟨by omega, by omega⟩
    · simp only [hLam, ↓reduceIte] at hTail
      exact ⟨mid, hMidHand, by omega, hMidSpHi, hMidSys, hProgVal, fun _ _ _ _ => rfl, hTail⟩
  obtain ⟨s1, hH1, hLo1, hHi1, hSys1, hProg1, hMem1, hRest⟩ := hPostTransfer
  obtain ⟨_, s2, hAlloc, hAssign⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨hH2, ⟨hLo2, hHi2⟩, hSys2, hDL0, -, hOwn1Post, hOut2⟩ :=
    allocWithSeeds_slotBody (pid := pid) hB hSzAlloc hLen3 hnd1 hnd2 hH1 (by omega) hHi1 hSys1 hAlloc
  have hSz1Zero : (c.acctOrEmpty (metas[1]'h1lt).key).data.size = 0 := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hLo1' : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 1).toNat := hInfo1.1
    have hLenNW : (slotOf c metas sg 1 + ABI.accDataLenOffset).toNat = (slotOf c metas sg 1).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h80]
    have hL0 : (slotOf c metas sg 0 + ABI.accLamportsOffset).toNat = (slotOf c metas sg 0).toNat + 72 := by
      rw [u64_add_toNat_noWrap (by omega), h72]
    have hL1 : (slotOf c metas sg 1 + ABI.accLamportsOffset).toNat = (slotOf c metas sg 1).toNat + 72 := by
      rw [u64_add_toNat_noWrap (by omega), h72]
    have hPreLen : (serializeTx c metas sg ix pid).readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) = 0 := by
      refine (slot_u64_eq_of_mem_agree (s1 := serializeTx c metas sg ix pid) (s2 := s1) (by omega)
        fun x h1 h2 => ?_).trans hDL0
      refine ((hMem1 x (by omega) ?_ ?_).trans (hMidAbv x (by omega))).symm
      · intro hIn
        unfold inSpan at hIn
        have hIn1 : inSlotFull (slotOf c metas sg 1) (c.acctOrEmpty (metas[1]'h1lt).key).data.size x :=
          ⟨by omega, by omega⟩
        have hIn0 : inSlotFull (slotOf c metas sg 0) (c.acctOrEmpty (metas[0]'h0lt).key).data.size x :=
          ⟨by omega, by omega⟩
        exact inSlotFull_disjoint_of_ne c metas sg ix pid hB h0lt h1lt (by decide) hnd0 hnd1 hIn1 hIn0
      · intro hIn
        unfold inSpan at hIn
        omega
    exact slot_size_of_read hB h1lt hnd1 hPreLen
  have hProg2 : readPubkey s2 progIdPtr = pid :=
    (slot_pubkey_eq_of_mem_agree (by omega) fun x h1 h2 => hOut2 x (by omega) (hProgDisj1 x h1 h2)).trans hProg1
  obtain ⟨hBody3, hZ3⟩ := assignWithSeeds_slotBody hB hPidNeSys hj hndj hLen3 hnd1 hnd2 hH2 (by omega) hHi2
    hSys2 hOwn1Post hProgPtrLo hProgPtrNW hProg2 hAssign
  refine ⟨hSz1Zero, fun h1neJ x hx => ?_, hZ3⟩
  have hM1 : s1.mem x = mid.mem x := hMem1 x (slotBody_ge_stackHi hInfoJ.1 hx)
    (lamports_disj_slotBody (pid := pid) hB h0lt hj hnd0 hndj hx)
    (lamports_disj_slotBody (pid := pid) hB h1lt hj hnd1 hndj hx)
  have hM2 : s2.mem x = s1.mem x := hOut2 x (slotBody_ge_stackHi hInfoJ.1 hx)
    (inSlotFull_disjoint_of_ne c metas sg ix pid hB h1lt hj h1neJ hnd1 hndj (slotBody_sub_inSlotFull hx))
  exact (hBody3 h1neJ x hx).trans (hM2.trans (hM1.trans (hMidAbv x (slotBody_ge_stackHi hInfoJ.1 hx))))

theorem parseIxOnly_progId_disj {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {n : UInt64} {a0 : AccountView} {ixS : LeanSVM.ByteSlice} {pidPtr : Ptr}
    (h : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas sg ix pid) = .ok (n, a0, ixS, pidPtr)
      (serializeTx c metas sg ix pid)) :
    STACK_MEM_HI.toNat ≤ pidPtr.toNat ∧
    pidPtr.toNat + 32 < 2 ^ 64 ∧
    ∀ j (hj : j < metas.length)
      (_hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
      (x : Ptr), pidPtr.toNat ≤ x.toNat → x.toNat < pidPtr.toNat + 32 →
      ¬ inSlotFull (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
  have hv := serializeTx_valid_input_of_bounds c metas sg ix pid hB
  rw [hv.parseIxOnly_valid] at h
  cases h
  have hNW := hv.noWrap
  have hAf : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas sg) :=
    hv.accPtr_toNat (Nat.le_refl _)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hP1 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas sg) + 8 := by
    rw [u64_add_toNat_noWrap (by omega), hAf, h8]
  have hP2 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas sg) + 8 + (UInt64.ofNat ix.size).toNat := by
    rw [u64_add_toNat_noWrap (by omega), hP1]
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine ⟨by omega, by omega, fun j hj hndj x hx1 hx2 hIn => ?_⟩
  have hj' : j < (txAccSpecs c metas sg).length := (txAccSpecs_length c metas sg).symm ▸ hj
  have hTot := accOffsetNat_add_stride_le_total hj'
  have hSlot := hv.accPtr_toNat (Nat.le_of_lt hj')
  have hV := hv.slotsValid j hj'
  simp only [ValidAccSlot, hndj, Bool.false_eq_true, ↓reduceIte] at hV
  have hDlEq : ((txAccSpecs c metas sg)[j]'hj').dataLen.toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
    have hSm := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hEq := congrArg UInt64.toNat (hV.2.2.2.2.2.2.2.1.symm.trans hInfo.2.2.2.2.2.2.1)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hEq
    exact hEq
  have hSb := accStride_bounds ((txAccSpecs c metas sg)[j]'hj').dataLen hV.2.2.2.2.2.2.2.2
  have hStr : ((txAccSpecs c metas sg)[j]'hj').stride =
      (((txAccSpecs c metas sg)[j]'hj').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hndj]
  rw [← hStr] at hSb
  unfold inSlotFull inSpanNat slotOf at hIn
  omega

end Percolator.Verify.TypedGovAllocAllFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovAllocAllFrame."
