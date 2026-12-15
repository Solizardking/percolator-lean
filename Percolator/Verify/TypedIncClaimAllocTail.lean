import Percolator.Verify.TypedIncClaimAllocAssign
import Percolator.Verify.TypedIncentivesSpecs

/-!
# Slot-Level Frame and Zero-Data Effects for Op 5 (`AllocRecord`)

Proves `allocRecord_slot_effects`: any successful execution of `handleAllocRecord` preserves
`SlotBody` of every non-duplicate slot `j ≠ 1`, requires `slot 1`'s pre-owner to be `Pubkey.zero`,
and leaves `slot 1` either owned by `Pubkey.zero` or with zero data (`dataLen = 0 ∨ data[0] = 0`).
-/

namespace Percolator.Verify.TypedIncClaimAllocTail

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedIncClaimAllocAux
open Percolator.Verify.TypedIncClaimAllocAssign

theorem magic_ne_of_head_zero {data : ByteArray} {m : UInt32}
    (hHead : byteArrayRead data 0 = 0) (hOdd : m.toNat.testBit 0 = true) :
    byteArrayReadU32 data 0 ≠ m := by
  intro hEq
  have hBit : (byteArrayReadU32 data 0).toNat.testBit 0 = false := by
    unfold byteArrayReadU32
    rw [hHead]
    have hM8 : (8 : UInt32).toNat % 32 = 8 := rfl
    have hM16 : (16 : UInt32).toNat % 32 = 16 := rfl
    have hM24 : (24 : UInt32).toNat % 32 = 24 := rfl
    have hMod32 : ∀ n : Nat, (n % 2 ^ 32).testBit 0 = n.testBit 0 := fun n => by
      rw [Nat.testBit_mod_two_pow]
      simp
    simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt8.toNat_zero,
      hM8, hM16, hM24, Nat.testBit_or, hMod32, Nat.testBit_shiftLeft]
    simp
  rw [hEq, hOdd] at hBit
  cases hBit

private theorem lamports_in_slotFull {a : Ptr} {sz : Nat} {x : Ptr}
    (hHi : a.toNat + 88 + sz + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hIn : inSpan (a + ABI.accLamportsOffset) 8 x) : inSlotFull a sz x := by
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSpan at hIn
  rw [u64_add_toNat_noWrap (by omega), h72] at hIn
  exact ⟨by omega, by omega⟩

theorem allocRecord_slot_effects {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleAllocRecord ACC_MEM_LO (serializeTx c metas sg ix pid) = .ok () sPost) :
    ∃ (h1lt : 1 < metas.length),
      ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ h1lt)).isDup = false ∧
      (c.acctOrEmpty (metas[1]'h1lt).key).owner = Pubkey.zero ∧
      (∀ j (hj : j < metas.length),
        ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
        j ≠ 1 →
        ∀ x, SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
          sPost.mem x = (serializeTx c metas sg ix pid).mem x) ∧
      (readPubkey sPost (AccountView.ownerPtr (incSlotOf c metas sg 1)) = Pubkey.zero ∨
        sPost.readU64 (incSlotOf c metas sg 1 + ABI.accDataLenOffset) = 0 ∨
        sPost.mem (AccountView.dataPtr (incSlotOf c metas sg 1)) = 0) := by
  have hOkOrig := hOk
  obtain ⟨⟨payer, record, sysProg, progId, size, lamports, seedBuf⟩, mid, hPre, hTail⟩ :=
    (bind_ok_iff ..).mp hOk
  have hMidHand : mid.cpiHandler = defaultCpiHandler :=
    cpiHandlerFree_preserves_cpiHandler
      (incentives_allocRecord_system_only_and_canonical_pda ACC_MEM_LO
        (serializeTx c metas sg ix pid) sPost (show 616 ≤ STACK_MEM_HI.toNat by decide)
        (Nat.le_refl _) hOkOrig).1 hPre
  have hLo : 616 ≤ (serializeTx c metas sg ix pid).stackSp.toNat :=
    show 616 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix pid).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold allocRecPrefix allocPrefix AccountView.requireNonDup at hPre
  simp only [bind_assoc] at hPre
  svm_symexec hPre
  cases hret
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := by
    have h3 := UInt64.le_iff_toNat_le.mp hreq.1
    have hLt : metas.length < 2 ^ 64 := by
      have := hB.1
      omega
    rw [hn, UInt64.toNat_ofNat_of_lt' hLt] at h3
    exact h3
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hTail
  have ha1 : record = incSlotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : sysProg = incSlotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_2
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_3
  have hInfo0 := serializeTx_slot_info c metas sg ix pid hB h0lt hnd0
  have hInfo1 := serializeTx_slot_info c metas sg ix pid hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix pid hB h2lt hnd2
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp0 : (serializeTx c metas sg ix pid).stackSp = STACK_MEM_HI := rfl
  have hMidAbv : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      mid.mem x = (serializeTx c metas sg ix pid).mem x := fun x hx =>
    hframe.mem x fun hBad => hBad.elim (by
      rw [hSp0]
      omega) id
  have hMidSpLo : 512 ≤ mid.stackSp.toNat := by
    have := hstack.1
    have hBig : 616 ≤ STACK_MEM_HI.toNat := by decide
    omega
  have hMidSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat := hstack.2
  have hHi2 : (incSlotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
  have hLo2 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 2).toNat := hInfo2.1
  have hK8 : (AccountView.keyPtr (incSlotOf c metas sg 2)).toNat = (incSlotOf c metas sg 2).toNat + 8 := by
    have : ABI.accKeyOffset.toNat = 8 := rfl
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), this]
  have hMidSys : readPubkey mid (AccountView.keyPtr (incSlotOf c metas sg 2)) = systemProgId :=
    (readPubkey_eq_of_memEqRange (by omega) fun x ⟨hx1, _⟩ => hMidAbv x (by omega)).trans hsysProg
  let s0 := serializeTx c metas sg ix pid
  have hSzLe : (if s0.readU8 (v.2.2.fst.ptr + 1) == 0 then EpochPool.size
      else if s0.readU8 (v.2.2.fst.ptr + 1) == 1 then ReceiptCheckpoint.size
      else if s0.readU8 (v.2.2.fst.ptr + 1) == 2 then AppliedProposal.size
      else IncentiveTarget.size).toNat ≤ 10240 := by
    split
    · decide
    · split
      · decide
      · split
        · decide
        · decide
  have hPostTransfer : ∃ s1,
      s1.cpiHandler = defaultCpiHandler ∧
      312 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      readPubkey s1 (AccountView.keyPtr (incSlotOf c metas sg 2)) = systemProgId ∧
      (∀ j (hj : j < metas.length),
        ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
        ∀ x, SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
          s1.mem x = mid.mem x) ∧
      (Token2022.systemAllocateWithSeeds (incSlotOf c metas sg 2) (incSlotOf c metas sg 1)
          (if s0.readU8 (v.2.2.fst.ptr + 1) == 0 then EpochPool.size
            else if s0.readU8 (v.2.2.fst.ptr + 1) == 1 then ReceiptCheckpoint.size
            else if s0.readU8 (v.2.2.fst.ptr + 1) == 2 then AppliedProposal.size
            else IncentiveTarget.size) (s0.stackSp - 104 + 8) 4 >>= fun _ =>
        Token2022.systemAssignWithSeeds (incSlotOf c metas sg 2) (incSlotOf c metas sg 1)
          v.2.2.snd (s0.stackSp - 104 + 8) 4) s1 = .ok () sPost := by
    unfold allocTail at hTail
    dsimp only at hTail
    by_cases hLam : (serializeTx c metas sg ix pid).readU64 (v.2.2.fst.ptr + 2) > 0
    · simp only [hLam, ↓reduceIte] at hTail
      obtain ⟨_, s1, hTr, hRest⟩ := (bind_ok_iff ..).mp hTail
      have hHi0 : (incSlotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
      have hHi1 : (incSlotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hL0 : (incSlotOf c metas sg 0 + ABI.accLamportsOffset).toNat = (incSlotOf c metas sg 0).toNat + 72 := by
        rw [u64_add_toNat_noWrap (by omega), h72]
      have hL1 : (incSlotOf c metas sg 1 + ABI.accLamportsOffset).toNat = (incSlotOf c metas sg 1).toNat + 72 := by
        rw [u64_add_toNat_noWrap (by omega), h72]
      have hD01 : spansDisjoint (incSlotOf c metas sg 0 + ABI.accLamportsOffset) 8
          (incSlotOf c metas sg 1 + ABI.accLamportsOffset) 8 := by
        have hD : (incSlotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ (incSlotOf c metas sg 1).toNat ∨
          (incSlotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ (incSlotOf c metas sg 0).toNat :=
          serializeTx_nonDup_disj_slots c metas sg ix pid hB h0lt h1lt (by decide) hnd0 hnd1
        unfold spansDisjoint
        rw [hL0, hL1]
        rcases hD with h | h
        · left
          omega
        · right
          omega
      have hKey01 : accKey mid (incSlotOf c metas sg 0) ≠ accKey mid (incSlotOf c metas sg 1) := by
        have hLo0 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 0).toNat := hInfo0.1
        have hLo1 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 1).toNat := hInfo1.1
        have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
        have hK0 : (AccountView.keyPtr (incSlotOf c metas sg 0)).toNat = (incSlotOf c metas sg 0).toNat + 8 := by
          rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), hK8]
        have hK1 : (AccountView.keyPtr (incSlotOf c metas sg 1)).toNat = (incSlotOf c metas sg 1).toNat + 8 := by
          rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), hK8]
        have hEq0 : accKey mid (incSlotOf c metas sg 0) = (metas[0]'h0lt).key :=
          (readPubkey_eq_of_memEqRange (by omega) fun x ⟨h1, _⟩ => hMidAbv x (by omega)).trans hInfo0.2.2.2.1
        have hEq1 : accKey mid (incSlotOf c metas sg 1) = (metas[1]'h1lt).key :=
          (readPubkey_eq_of_memEqRange (by omega) fun x ⟨h1, _⟩ => hMidAbv x (by omega)).trans hInfo1.2.2.2.1
        rw [hEq0, hEq1]
        exact txAccSpecs_nonDup_key_ne c metas sg h0lt h1lt (by decide) hnd0 hnd1
      have hTrOk := systemTransfer_ok (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
        hMidHand (by omega) hMidSpHi hInfo2.1 (by omega) hMidSys
        hInfo0.1 (by omega) hInfo1.1 (by omega) hD01 hKey01 hTr
      have hFr1 := hTrOk.2.2.2.2.2.2.2.2.2.2.2
      have h200 : (200 : UInt64).toNat = 200 := rfl
      have hMissLam : ∀ (i j : Nat) (hi : i < metas.length) (hj : j < metas.length)
          (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
          (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
          (x : Ptr),
          SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
          ¬ inSpan (incSlotOf c metas sg i + ABI.accLamportsOffset) 8 x := by
        intro i j hi hj hndi hndj x hx hIn
        have hInfoI := serializeTx_slot_info c metas sg ix pid hB hi hndi
        have hHiI : (incSlotOf c metas sg i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
        by_cases hEq : i = j
        · subst hEq
          unfold inSpan at hIn
          rw [u64_add_toNat_noWrap (by omega), h72] at hIn
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals omega
        · have hFullJ : inSlotFull (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
            unfold inSlotFull inSpanNat
            rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals omega
          exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hi hj hEq hndi hndj
            hFullJ (lamports_in_slotFull hHiI hIn)
      refine ⟨s1, hTrOk.2.1.trans hMidHand, ?_, ?_, ?_, fun j hj hndj x hx => ?_, hRest⟩
      · rw [hTrOk.1, u64_sub_toNat_noWrap (by omega)]
        omega
      · rw [hTrOk.1, u64_sub_toNat_noWrap (by omega)]
        omega
      · have h32' : (32 : UInt64).toNat = 32 := rfl
        exact (readPubkey_eq_of_memEqRange (by omega) fun x ⟨hx1, hx2⟩ => hFr1 x fun hBad =>
          hBad.elim (by omega) fun hL => by
            have hIn2 : inSlotFull (incSlotOf c metas sg 2) (c.acctOrEmpty (metas[2]'h2lt).key).data.size x :=
              ⟨by omega, by omega⟩
            exact hL.elim
              (fun hIn => inSlotFull_disjoint_of_ne c metas sg ix pid hB h0lt h2lt (by decide) hnd0 hnd2
                hIn2 (lamports_in_slotFull hHi0 hIn))
              (fun hIn => inSlotFull_disjoint_of_ne c metas sg ix pid hB h1lt h2lt (by decide) hnd1 hnd2
                hIn2 (lamports_in_slotFull hHi1 hIn))).trans hMidSys
      · have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat :=
          (serializeTx_slot_info c metas sg ix pid hB hj hndj).1
        exact hFr1 x fun hBad => hBad.elim (by
          rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
          all_goals omega) fun hL => hL.elim (hMissLam 0 j h0lt hj hnd0 hndj x hx)
            (hMissLam 1 j h1lt hj hnd1 hndj x hx)
    · simp only [hLam, ↓reduceIte] at hTail
      exact ⟨mid, hMidHand, by omega, hMidSpHi, hMidSys, fun _ _ _ _ _ => rfl, hTail⟩
  obtain ⟨s1, hH1, hLo1, hHi1, hSys1, hBody1, hRest⟩ := hPostTransfer
  obtain ⟨_, s2, hAlloc, hAssign⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨hH2, ⟨hLo2, hHi2⟩, hSys2, hOwn1Pre, hOwn1Mid, hOut2⟩ :=
    allocWithSeeds_preserves_others (pid := pid) hB hLen3 hnd1 hnd2 hSzLe hH1 (by omega) hHi1 hSys1 hAlloc
  obtain ⟨hOut3, hZero1⟩ :=
    assignWithSeeds_preserves_others_and_zero (pid := pid) hB hLen3 hnd1 hnd2 hH2 (by omega) hHi2
      hSys2 hOwn1Mid hAssign
  have hLo1' : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 1).toNat := hInfo1.1
  have hHi1' : (incSlotOf c metas sg 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
  have hO40 : (AccountView.ownerPtr (incSlotOf c metas sg 1)).toNat = (incSlotOf c metas sg 1).toNat + 40 := by
    have : ABI.accOwnerOffset.toNat = 40 := rfl
    rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), this]
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hOwn1Orig : (c.acctOrEmpty (metas[1]'h1lt).key).owner = Pubkey.zero := by
    have hEq := readPubkey_eq_of_memEqRange (s1 := s1) (s2 := s0)
      (a := AccountView.ownerPtr (incSlotOf c metas sg 1)) (by omega) fun x ⟨hx1, hx2⟩ =>
      (hBody1 1 h1lt hnd1 x (Or.inl ⟨by omega, by omega⟩)).trans (hMidAbv x (by omega))
    exact hInfo1.2.2.2.2.1.symm.trans (hEq.symm.trans hOwn1Pre)
  refine ⟨h1lt, hnd1, hOwn1Orig, fun j hj hndj hjne1 x hx => ?_, hZero1⟩
  have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat :=
    (serializeTx_slot_info c metas sg ix pid hB hj hndj).1
  have hStX : STACK_MEM_HI.toNat ≤ x.toNat := by
    rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
    all_goals omega
  have hFullJ : inSlotFull (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
    unfold inSlotFull inSpanNat
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals omega
  have hNot1 : ¬ inSlotFull (incSlotOf c metas sg 1) (c.acctOrEmpty (metas[1]'h1lt).key).data.size x :=
    inSlotFull_disjoint_of_ne c metas sg ix pid hB h1lt hj (Ne.symm hjne1) hnd1 hndj hFullJ
  have hNotO1 : ¬ inSpanNat (AccountView.ownerPtr (incSlotOf c metas sg 1)) 32 x := fun hIn =>
    hNot1 (by
      unfold inSpanNat at hIn
      unfold inSlotFull inSpanNat
      omega)
  exact (hOut3 x hStX hNotO1).trans ((hOut2 x hStX hNot1).trans ((hBody1 j hj hndj x hx).trans (hMidAbv x hStX)))

end Percolator.Verify.TypedIncClaimAllocTail

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimAllocTail."
