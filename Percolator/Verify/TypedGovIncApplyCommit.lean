import Percolator.Verify.TypedIncSafetyDefs

/-!
# Op-4 (`ApplyGovProposal`) Dispatch & `commitTx` Struct Readback Helpers

Lifts compiled `IncentivesModule.dispatch` on opcode `4` to `handleApplyGovProposal` and lifts
`sPost` typed-struct reads (`IncentiveConfig`, `AppliedProposal`, `IncentiveTarget`) through
`commitTx c metas sg sPost` under `WritesOnly`.
-/

namespace Percolator.Verify.TypedGovIncApplyCommit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovernanceSpecs Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSlotFrame Percolator.Verify.TypedIncSafetyDefs

/-- Lifts compiled `IncentivesModule.dispatch` on opcode `4` (`byteArrayRead ix 0 = 4`) to
    `handleApplyGovProposal`. -/
theorem inc_dispatch_op4_handler {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hOp4 : byteArrayRead ix 0 = 4)
    (hDisp : IncentivesModule.dispatch ACC_MEM_LO (serializeTx c metas sg ix pid) = .ok () sPost) :
    handleApplyGovProposal ACC_MEM_LO (serializeTx c metas sg ix pid) = .ok () sPost := by
  obtain ⟨-, hRoute⟩ := incOpPrefix_serializeTx hB hDisp
  rw [hOp4] at hRoute
  simpa [incRoute] using hRoute

/-- Any byte in the 8-byte `accDataLenOffset` header of non-dup slot `j` is outside the data span
    of any non-dup slot `k` (whether `k = j` or `k ≠ j`). -/
private theorem header_len_not_in_dataSpan {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j k : Nat} (hj : j < metas.length) (hk : k < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    {lenK : UInt64} (hLenK : lenK.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size)
    {x : UInt64}
    (hx : (slotOf c metas sg j).toNat + 80 ≤ x.toNat ∧ x.toNat < (slotOf c metas sg j).toNat + 88) :
    ¬ inSpan (AccountView.dataPtr (slotOf c metas sg k)) lenK x := by
  have hInfoJ := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hInfoK := serializeTx_slot_info c metas sg ix pid hB hk hndk
  have hHiK : (slotOf c metas sg k).toNat + 88 + (c.acctOrEmpty (metas[k]'hk).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoK.2.1
  have hPDK := dataPtr_toNat_of_lt (a := slotOf c metas sg k) (by omega)
  intro hIn
  unfold inSpan at hIn
  rw [hPDK] at hIn
  by_cases hEq : j = k
  · subst hEq
    omega
  · have hSp := serializeTx_nonDup_disj_slots c metas sg ix pid hB hj hk hEq hndj hndk
    dsimp only [slotOf] at hIn hx hHiK ⊢
    rcases hSp with hL | hR
    · omega
    · omega

/-- Under `WritesOnly` on the data spans of slots `0, 2, 3`, the `accDataLenOffset` field of any
    non-dup slot `j` is preserved from `sPre` to `sPost`. -/
theorem applyGov_slot_dataLen_preserved {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (h0lt : 0 < metas.length) (h2lt : 2 < metas.length) (h3lt : 3 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ h2lt)).isDup = false)
    (hnd3 : ((txAccSpecs c metas sg)[3]'((txAccSpecs_length c metas sg).symm ▸ h3lt)).isDup = false)
    (hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = IncentiveConfig.size.toNat)
    (hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = AppliedProposal.size.toNat)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hWr : WritesOnly (serializeTx c metas sg ix pid) sPost
      [(AccountView.dataPtr (slotOf c metas sg 0), IncentiveConfig.size),
       (AccountView.dataPtr (slotOf c metas sg 2), AppliedProposal.size),
       (AccountView.dataPtr (slotOf c metas sg 3), IncentiveTarget.size)])
    (h3Fit : j = 3 → IncentiveTarget.size.toNat ≤ (c.acctOrEmpty (metas[3]'h3lt).key).data.size) :
    sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) =
      (serializeTx c metas sg ix pid).readU64 (slotOf c metas sg j + ABI.accDataLenOffset) := by
  have hInfoJ := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hInfo3 := serializeTx_slot_info c metas sg ix pid hB h3lt hnd3
  have hHiJ : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoJ.2.1
  have hHi3 : (slotOf c metas sg 3).toNat + 88 + (c.acctOrEmpty (metas[3]'h3lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo3.2.1
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hLOff : (slotOf c metas sg j + ABI.accDataLenOffset).toNat = (slotOf c metas sg j).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80]
  have hAgree : ∀ x : UInt64,
      (slotOf c metas sg j).toNat + 80 ≤ x.toNat → x.toNat < (slotOf c metas sg j).toNat + 88 →
      sPost.mem x = (serializeTx c metas sg ix pid).mem x := fun x hx1 hx2 => by
    have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hLoJ : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfoJ.1
    refine hWr x (by omega) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact header_len_not_in_dataSpan (pid := pid) hB hj h0lt hndj hnd0 (Nat.le_of_eq hSz0.symm)
        ⟨hx1, hx2⟩
    · exact header_len_not_in_dataSpan (pid := pid) hB hj h2lt hndj hnd2 (Nat.le_of_eq hSz2.symm)
        ⟨hx1, hx2⟩
    · by_cases hEq3 : j = 3
      · exact header_len_not_in_dataSpan (pid := pid) hB hj h3lt hndj hnd3 (h3Fit hEq3)
          ⟨hx1, hx2⟩
      · intro h3
        have hPD3 := dataPtr_toNat_of_lt (a := slotOf c metas sg 3) (by omega)
        unfold inSpan at h3
        rw [hPD3] at h3
        have hSp := serializeTx_nonDup_disj_slots c metas sg ix pid hB hj h3lt hEq3 hndj hnd3
        have h144 : IncentiveTarget.size.toNat = 144 := rfl
        have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        dsimp only [slotOf] at h3 hx1 hx2 hHiJ hHi3 ⊢
        rcases hSp with hL | hR
        · omega
        · omega
  exact slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 =>
    hAgree x (by
      rw [hLOff] at hx1
      omega) (by
      rw [hLOff] at hx2
      omega)

/-- Reads a `TypedStructCodec` directly from `commitTx c metas sg sPost` at a writable non-dup slot
    whose post-state data length equals `codec.size`. -/
theorem commitTx_slot_readStruct {T : Type} (codec : TypedStructCodec T)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hWrMeta : metaIsWritable metas (metas[j]'hj).key = true)
    (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = codec.size.toNat)
    (hLenPost : sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = codec.size) :
    codec.readBytes ((commitTx c metas sg sPost).acctOrEmpty (metas[j]'hj).key).data =
      codec.read sPost (AccountView.dataPtr (slotOf c metas sg j)) := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hnd
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hCommit := commitTx_writable_at_slot c metas sg sPost hWrMeta hj rfl hnd
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hSp : SpanValid (AccountView.dataPtr (slotOf c metas sg j)) codec.size :=
    ⟨by
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega,
     by
      rw [hPD]
      omega⟩
  unfold Chain.acctOrEmpty
  rw [hCommit]
  exact codec.readBytes_eq hSp fun idx hidx =>
    readChainAcctFromSlot_byte sPost (metas[j]'hj).key (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)
      (c.acctOrEmpty (metas[j]'hj).key).executable idx (by
        change idx < (sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset)).toNat
        rw [hLenPost]
        exact hidx)

/-- For `actionKind ∈ {0, 1}`, a successful `handleApplyGovProposal` guarantees slot 3 (`target`)
    is writable (`metaIsWritable`) and has exact size `IncentiveTarget.size` (`144`). -/
theorem applyGov_target_wrt_and_size {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (h1lt : 1 < metas.length) (h3lt : 3 < metas.length)
    (hnd3 : ((txAccSpecs c metas sg)[3]'((txAccSpecs_length c metas sg).symm ▸ h3lt)).isDup = false)
    (hApply : handleApplyGovProposal ACC_MEM_LO (serializeTx c metas sg ix pid) = .ok () sPost)
    (hKind01 : (GovProposal.read (serializeTx c metas sg ix pid)
        (AccountView.dataPtr (slotOf c metas sg 1))).actionKind = 0 ∨
      (GovProposal.read (serializeTx c metas sg ix pid)
        (AccountView.dataPtr (slotOf c metas sg 1))).actionKind = 1) :
    metaIsWritable metas (metas[3]'h3lt).key = true ∧
    (c.acctOrEmpty (metas[3]'h3lt).key).data.size = IncentiveTarget.size.toNat := by
  have hInfo3 := serializeTx_slot_info c metas sg ix pid hB h3lt hnd3
  have hLo3 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 3).toNat := hInfo3.1
  have h0lt : 0 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have hLo : 249 ≤ (serializeTx c metas sg ix pid).stackSp.toNat :=
    show 249 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix pid).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleApplyGovProposal applyDeadlineSlot checkRec checkSized checkPdaKey
    AccountView.requireNonDup at hApply
  simp only [bind_assoc] at hApply
  svm_symexec hApply
  obtain ⟨-, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  rw [ha0] at hcursor
  have ha1 : prop = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : applied = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have ha3 : target = slotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hcursor_2
  subst ha3
  have hSp1Lo : 145 ≤ s₁.stackSp.toNat := by
    have := hstack.1
    have hD : 249 ≤ STACK_MEM_HI.toNat := by decide
    omega
  have hSp1Hi : s₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hstack.2
    omega
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_7
  have hSz2 := slot_size_of_read hB h2lt hnd2 hreq_10
  have hInfo2 := serializeTx_slot_info c metas sg ix pid hB h2lt hnd2
  have hHi2 : (slotOf c metas sg 2).toNat + 88 + AppliedProposal.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz2 ▸ hInfo2.2.1
  have hHi3 : (slotOf c metas sg 3).toNat + 88 + (c.acctOrEmpty (metas[3]'h3lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo3.2.1
  have hFrOf : ∀ {sM : SvmState},
      SymExec.SymFrame (fun x =>
        (((SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + AppliedProposal.magicOff) 4 x ∨
          SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + AppliedProposal.appliedOff) 1 x) ∨
          SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + AppliedProposal.cfgOff) 32 x) ∨
          SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + AppliedProposal.proposalKeyOff) 32 x) ∨
          SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + AppliedProposal.proposalIdOff) 8 x)
        (serializeTx c metas sg ix pid) sM →
      sM.readU8 (slotOf c metas sg 3 + ABI.accIsWritableOffset) =
        (serializeTx c metas sg ix pid).readU8 (slotOf c metas sg 3 + ABI.accIsWritableOffset) ∧
      sM.readU64 (slotOf c metas sg 3 + ABI.accDataLenOffset) =
        (serializeTx c metas sg ix pid).readU64 (slotOf c metas sg 3 + ABI.accDataLenOffset) := by
    intro sM hFrM
    have hMem : ∀ x : UInt64,
        (slotOf c metas sg 3).toNat ≤ x.toNat → x.toNat < (slotOf c metas sg 3).toNat + 88 →
        sM.mem x = (serializeTx c metas sg ix pid).mem x := fun x hx1 hx2 => by
      refine hFrM.mem x fun hBad => ?_
      rcases hBad with hSt | hW
      · have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have hSp0 : (serializeTx c metas sg ix pid).stackSp = STACK_MEM_HI := rfl
        rw [hSp0] at hSt
        omega
      · have hIn2 : inSpan (AccountView.dataPtr (slotOf c metas sg 2)) AppliedProposal.size x := by
          rcases hW with (((w | w) | w) | w) | w
          all_goals exact field_wspan_in_data (sz := AppliedProposal.size) hHi2 (by decide) w
        have hPD2 := dataPtr_toNat_of_lt (a := slotOf c metas sg 2) (by omega)
        unfold inSpan at hIn2
        rw [hPD2] at hIn2
        have hSp := serializeTx_nonDup_disj_slots c metas sg ix pid hB h3lt h2lt (by decide) hnd3 hnd2
        dsimp only [slotOf] at hIn2 hx1 hx2 hHi2 ⊢
        rcases hSp with hL | hR
        · omega
        · omega
    refine ⟨?_, ?_⟩
    · have hOff : (slotOf c metas sg 3 + ABI.accIsWritableOffset).toNat = (slotOf c metas sg 3).toNat + 2 := by
        have : ABI.accIsWritableOffset.toNat = 2 := rfl
        rw [u64_add_toNat_noWrap (by omega), this]
      exact hMem _ (by omega) (by omega)
    · have hOff : (slotOf c metas sg 3 + ABI.accDataLenOffset).toNat = (slotOf c metas sg 3).toNat + 80 := by
        have : ABI.accDataLenOffset.toNat = 80 := rfl
        rw [u64_add_toNat_noWrap (by omega), this]
      exact slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 => hMem x (by omega) (by omega)
  have hK : (serializeTx c metas sg ix pid).readU8
      (AccountView.dataPtr (slotOf c metas sg 1) + GovProposal.actionKindOff) =
      (GovProposal.read (serializeTx c metas sg ix pid)
        (AccountView.dataPtr (slotOf c metas sg 1))).actionKind := rfl
  split at hApply
  · svm_symexec hApply
    obtain ⟨hWrEq, hLenEq⟩ := hFrOf hframe
    unfold applyAddTarget checkSized AccountView.requireNonDup at hApply
    simp only [bind_assoc] at hApply
    svm_symexec hApply
    rw [hWrEq] at hreq_23
    rw [hLenEq] at hreq_25
    exact ⟨hInfo3.2.2.2.2.2.2.2.2.1.mp hreq_23, slot_size_of_read hB h3lt hnd3 hreq_25⟩
  · rename_i hNe0
    svm_symexec hApply
    obtain ⟨hWrEq, hLenEq⟩ := hFrOf hframe
    split at hApply
    · unfold applySetWeight checkRec AccountView.requireNonDup at hApply
      simp only [bind_assoc] at hApply
      svm_symexec hApply
      rw [hLenEq] at hreq_23
      rw [hWrEq] at hreq_25
      exact ⟨hInfo3.2.2.2.2.2.2.2.2.1.mp hreq_25, slot_size_of_read hB h3lt hnd3 hreq_23⟩
    · rename_i hNe1
      rcases hKind01 with h0 | h1
      · exact absurd (beq_iff_eq.mpr (hK.trans h0)) hNe0
      · exact absurd (beq_iff_eq.mpr (hK.trans h1)) hNe1

end Percolator.Verify.TypedGovIncApplyCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovIncApplyCommit."
