import Percolator.Verify.TypedRewardLinkedOp1Slots

/-!
Pull-branch execution inversion (`op1_pull_branch`) for linked `op1` (`handleStartEpoch`):
lifts `claimBody_linked_frame` into `AllowedByte t c (edits1Linked L c e)` preservation,
`quoteVault` size/writability, and stack step bounds.
-/
namespace Percolator.Verify.TypedRewardLinkedOp1Exec

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbLocal
open Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardLinkedCoreHelpers
open Percolator.Verify.TypedRewardLinkedCpiFrame
open Percolator.Verify.TypedRewardLinkedOp1Slots

/-- Pull-branch helper: lifts `claimBody_linked_frame` into `AllowedByte` preservation and
`quoteVault` size/writability facts. -/
theorem op1_pull_branch {a coreProgId : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {t : RewardDbTxn} {prep z : SvmState} {amount : UInt64} {bump : UInt8}
    (inv : CompleteRewardDbInv a L c) (hDist : CoreProgramIdsDistinct L coreProgId)
    (hb : t.Bound L c) (hl : 10 ≤ t.metas.length)
    (hNdAll : ∀ (k : Nat) (hk : k < 10), ((txAccSpecs c t.metas t.signers)[k]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hDestKey : (t.metas[7]'(by omega)).key = L.quoteVaultKey)
    (hHd : prep.cpiHandler = rewardLinkedCpi coreProgId)
    (hPriv : prep.callerSlotPrivileges = (serializeLinked t L coreProgId c).callerSlotPrivileges)
    (hSt : StackStep (serializeLinked t L coreProgId c) prep 56)
    (hPrepMem : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      prep.mem x = (serializeLinked t L coreProgId c).mem x)
    (hCall : claimBody (V t c 9) (V t c 2) (V t c 3) (V t c 4) (V t c 5) (V t c 6) (V t c 7)
      (V t c 8) amount (V t c 0).keyPtr bump prep = .ok () z) :
    (dbData c L.quoteVaultKey).size = 165 ∧
    metaIsWritable t.metas L.quoteVaultKey = true ∧
    StackStep (serializeLinked t L coreProgId c) z 688 ∧
    (∀ x : Ptr, ¬ AllowedByte t c (edits1Pull L c) x → z.mem x = (t.serialize L c).mem x) := by
  have hMem := serializeLinked_mem t L coreProgId c
  have hLoAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPrepAcc (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : prep.mem x = (t.serialize L c).mem x :=
    (hPrepMem x hx).trans (congrFun hMem x)
  have hSlotIn (k : Nat) (hk : k < 10) : WireAuto.CpiBufAuto.inAccMem (V t c k) 88 := by
    obtain ⟨lo, hi⟩ := slot_bounds hb (by omega) (hNdAll k hk)
    exact ⟨Nat.le_trans hLoAcc lo, by omega⟩
  have hMems : ∀ v ∈ [V t c 2, V t c 3, V t c 4, V t c 5, V t c 6, V t c 7, V t c 8],
      WireAuto.CpiBufAuto.inAccMem v 88 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hSlotIn 2 (by decide)
    · exact hSlotIn 3 (by decide)
    · exact hSlotIn 4 (by decide)
    · exact hSlotIn 5 (by decide)
    · exact hSlotIn 6 (by decide)
    · exact hSlotIn 7 (by decide)
    · exact hSlotIn 8 (by decide)
  have hPrepKey (k : Nat) (hk : k < 10) : accKey prep (V t c k) = (t.metas[k]'(by omega)).key :=
    z_slot_key hb (by omega) (hNdAll k hk) (fun x hx => hPrepAcc x (Nat.le_trans hLoAcc hx))
  have hNeSlot (i j : Nat) (hi : i < 10) (hj : j < 10) (hne : i ≠ j) :
      accKey prep (V t c i) ≠ accKey prep (V t c j) := by
    rw [hPrepKey i hi, hPrepKey j hj]
    exact txAccSpecs_nonDup_key_ne c t.metas t.signers (by omega) (by omega) hne
      (hNdAll i hi) (hNdAll j hj)
  have hNd7 : ([V t c 2, V t c 3, V t c 4, V t c 5, V t c 6, V t c 7, V t c 8].map (accKey prep)).Nodup := by
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨hNeSlot 2 3 (by decide) (by decide) (by decide), hNeSlot 2 4 (by decide) (by decide) (by decide),
        hNeSlot 2 5 (by decide) (by decide) (by decide), hNeSlot 2 6 (by decide) (by decide) (by decide),
        hNeSlot 2 7 (by decide) (by decide) (by decide), hNeSlot 2 8 (by decide) (by decide) (by decide)⟩,
      ⟨hNeSlot 3 4 (by decide) (by decide) (by decide), hNeSlot 3 5 (by decide) (by decide) (by decide),
        hNeSlot 3 6 (by decide) (by decide) (by decide), hNeSlot 3 7 (by decide) (by decide) (by decide),
        hNeSlot 3 8 (by decide) (by decide) (by decide)⟩,
      ⟨hNeSlot 4 5 (by decide) (by decide) (by decide), hNeSlot 4 6 (by decide) (by decide) (by decide),
        hNeSlot 4 7 (by decide) (by decide) (by decide), hNeSlot 4 8 (by decide) (by decide) (by decide)⟩,
      ⟨hNeSlot 5 6 (by decide) (by decide) (by decide), hNeSlot 5 7 (by decide) (by decide) (by decide),
        hNeSlot 5 8 (by decide) (by decide) (by decide)⟩,
      ⟨hNeSlot 6 7 (by decide) (by decide) (by decide), hNeSlot 6 8 (by decide) (by decide) (by decide)⟩,
      hNeSlot 7 8 (by decide) (by decide) (by decide)⟩
  have hLenPrep (k : Nat) (hk : k < 10) :
      (prep.readU64 (V t c k + 80)).toNat = (dbData c (t.metas[k]'(by omega)).key).size := by
    obtain ⟨lo, hi⟩ := slot_bounds hb (by omega) (hNdAll k hk)
    have h80 : (V t c k + 80).toNat = (V t c k).toNat + 80 := add_nat 80 rfl (by omega)
    have h1 : prep.readU64 (V t c k + 80) = (t.serialize L c).readU64 (V t c k + 80) :=
      readU64_eq_of_mem_agree (by omega) fun x hx =>
        hPrepAcc x (by unfold inSpanNat at hx
                       omega)
    have h2 : (t.serialize L c).readU64 (V t c k + 80) =
        UInt64.ofNat (dbData c (t.metas[k]'(by omega)).key).size := by
      rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
      exact (serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds (by omega)
        (hNdAll k hk)).2.2.2.2.2.2.1
    rw [h1, h2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hOwnPrep (k : Nat) (hk : k < 10) : accOwner prep (V t c k) = dbOwner c (t.metas[k]'(by omega)).key := by
    obtain ⟨lo, hi⟩ := slot_bounds hb (by omega) (hNdAll k hk)
    have h40 : (V t c k).ownerPtr.toNat = (V t c k).toNat + 40 := add_nat 40 rfl (by omega)
    exact (readPubkey_eq_of_mem_agree (by omega) fun x hx =>
      hPrepAcc x (by unfold inSpanNat at hx
                     omega)).trans (slot_owner hb (by omega) (hNdAll k hk))
  have hRoom0 : MathSpecs.StackRoom (serializeLinked t L coreProgId c) 745 :=
    ⟨by change 745 ≤ STACK_MEM_HI.toNat
        decide, Nat.le_refl _⟩
  have hRoomPrep : MathSpecs.StackRoom prep 633 := hSt.room_after (hRoom0.mono (by decide))
  have hV6End : (V t c 6).toNat + 88 + (prep.readU64 (V t c 6 + 80)).toNat < 2 ^ 64 := by
    obtain ⟨_, hi⟩ := slot_bounds hb (by omega) (hNdAll 6 (by decide))
    rw [hLenPrep 6 (by decide)]
    omega
  obtain ⟨hO2, hO3, hO6, _, hNe76, hDl6, hDl7, hW7, hStZ, hZMem⟩ :=
    claimBody_linked_frame hRoomPrep hMems hV6End hNd7 hHd hCall
  have hSz6 : (dbData c (t.metas[6]'(by omega)).key).size = 165 := by
    rw [← hLenPrep 6 (by decide), hDl6]
    rfl
  have hSz7 : (dbData c L.quoteVaultKey).size = 165 := by
    rw [← hDestKey, ← hLenPrep 7 (by decide), hDl7]
    rfl
  have hOwn2Db : dbOwner c (t.metas[2]'(by omega)).key = coreProgId := (hOwnPrep 2 (by decide)).symm.trans hO2
  have hOwn3Db : dbOwner c (t.metas[3]'(by omega)).key = coreProgId := (hOwnPrep 3 (by decide)).symm.trans hO3
  have hOwn6Db : dbOwner c (t.metas[6]'(by omega)).key = splTokenProgId := (hOwnPrep 6 (by decide)).symm.trans hO6
  have hPriv0 : (serializeLinked t L coreProgId c).callerSlotPrivileges =
      (serializeTx c t.metas t.signers t.ix L.progId).callerSlotPrivileges := by
    unfold serializeLinked serializeTxWithCpi
    rfl
  have hW7Db : metaIsWritable t.metas L.quoteVaultKey = true :=
    hDestKey ▸ (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c t.metas t.signers t.ix
      L.progId hb.bounds (hPriv.trans hPriv0) (by omega) (hNdAll 7 (by decide))).mp hW7
  refine ⟨hSz7, hW7Db, (by decide : 56 + 632 = 688) ▸ hSt.trans hStZ, ?_⟩
  intro x hx
  have hxLo : ACC_MEM_LO.toNat ≤ x.toNat :=
    Classical.byContradiction fun hlt => hx (Or.inl (by omega))
  have hCoreNotVault {k : Pubkey} (hO : dbOwner c k = coreProgId) :
      k ≠ L.quoteVaultKey ∧ k ≠ L.targetEscrowKey := by
    refine ⟨fun hEq => ?_, fun hEq => ?_⟩
    · have hQ := inv.accounting.binding.quoteOwner
      rw [← hEq, hO] at hQ
      exact hDist.2.1 hQ
    · have hT := inv.accounting.binding.targetOwner
      rw [← hEq, hO] at hT
      exact hT.elim hDist.2.1 hDist.2.2
  have h8u : (8 : UInt64).toNat = 8 := rfl
  have h72u : (72 : UInt64).toNat = 72 := rfl
  refine (hZMem x hxLo ?_ ?_ ?_ ?_ ?_).trans (hPrepAcc x (Nat.le_trans hLoAcc hxLo))
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl) hIn
    all_goals unfold inSpan at hIn
    · obtain ⟨_, hi⟩ := slot_bounds hb (by omega) (hNdAll 2 (by decide))
      have h72 : (V t c 2 + ABI.accLamportsOffset).toNat = (V t c 2).toNat + 72 := add_nat 72 rfl (by omega)
      exact hx (Or.inr ⟨2, by omega, hNdAll 2 (by decide), Or.inl ⟨by omega, by omega⟩⟩)
    · obtain ⟨_, hi⟩ := slot_bounds hb (by omega) (hNdAll 3 (by decide))
      have h72 : (V t c 3 + ABI.accLamportsOffset).toNat = (V t c 3).toNat + 72 := add_nat 72 rfl (by omega)
      exact hx (Or.inr ⟨3, by omega, hNdAll 3 (by decide), Or.inl ⟨by omega, by omega⟩⟩)
    · obtain ⟨_, hi⟩ := slot_bounds hb (by omega) (hNdAll 6 (by decide))
      have h72 : (V t c 6 + ABI.accLamportsOffset).toNat = (V t c 6).toNat + 72 := add_nat 72 rfl (by omega)
      exact hx (Or.inr ⟨6, by omega, hNdAll 6 (by decide), Or.inl ⟨by omega, by omega⟩⟩)
    · obtain ⟨_, hi⟩ := slot_bounds hb (by omega) (hNdAll 7 (by decide))
      have h72 : (V t c 7 + ABI.accLamportsOffset).toNat = (V t c 7).toNat + 72 := add_nat 72 rfl (by omega)
      exact hx (Or.inr ⟨7, by omega, hNdAll 7 (by decide), Or.inl ⟨by omega, by omega⟩⟩)
  · intro hIn
    obtain ⟨_, hi⟩ := slot_bounds hb (by omega) (hNdAll 2 (by decide))
    have h88 : (V t c 2).dataPtr.toNat = (V t c 2).toNat + 88 := add_nat 88 rfl (by omega)
    rw [hLenPrep 2 (by decide)] at hIn
    unfold inSpanNat at hIn
    obtain ⟨hNeQ, hNeT⟩ := hCoreNotVault hOwn2Db
    have hNeP : dbOwner c (t.metas[2]'(by omega)).key ≠ L.progId := by
      rw [hOwn2Db]
      exact hDist.1
    exact hx (Or.inr ⟨2, by omega, hNdAll 2 (by decide), Or.inr ⟨x.toNat - ((V t c 2).toNat + 88),
      by omega, Or.inl ⟨hNeP, hNeQ, hNeT⟩, by omega⟩⟩)
  · intro hIn
    obtain ⟨_, hi⟩ := slot_bounds hb (by omega) (hNdAll 3 (by decide))
    have h88 : (V t c 3).dataPtr.toNat = (V t c 3).toNat + 88 := add_nat 88 rfl (by omega)
    rw [hLenPrep 3 (by decide)] at hIn
    unfold inSpanNat at hIn
    obtain ⟨hNeQ, hNeT⟩ := hCoreNotVault hOwn3Db
    have hNeP : dbOwner c (t.metas[3]'(by omega)).key ≠ L.progId := by
      rw [hOwn3Db]
      exact hDist.1
    exact hx (Or.inr ⟨3, by omega, hNdAll 3 (by decide), Or.inr ⟨x.toNat - ((V t c 3).toNat + 88),
      by omega, Or.inl ⟨hNeP, hNeQ, hNeT⟩, by omega⟩⟩)
  · intro hIn
    obtain ⟨_, hi⟩ := slot_bounds hb (by omega) (hNdAll 7 (by decide))
    have h88 : (V t c 7).dataPtr.toNat = (V t c 7).toNat + 88 := add_nat 88 rfl (by omega)
    have h64 : ((V t c 7).dataPtr + 64).toNat = (V t c 7).toNat + 88 + 64 := by
      rw [add_nat 64 rfl (by omega), h88]
    unfold inSpanNat at hIn
    exact hx (Or.inr ⟨7, by omega, hNdAll 7 (by decide), Or.inr ⟨x.toNat - ((V t c 7).toNat + 88),
      by rw [hDestKey, hSz7]
         omega, Or.inr (Or.inl ⟨hDestKey, by omega, by omega⟩), by omega⟩⟩)
  · obtain ⟨_, hi⟩ := slot_bounds hb (by omega) (hNdAll 6 (by decide))
    have h88 : (V t c 6).dataPtr.toNat = (V t c 6).toNat + 88 := add_nat 88 rfl (by omega)
    have hNeQ : (t.metas[6]'(by omega)).key ≠ L.quoteVaultKey := by
      rw [← hDestKey, ← hPrepKey 6 (by decide), ← hPrepKey 7 (by decide)]
      exact hNe76.symm
    have hNeP6 : dbOwner c (t.metas[6]'(by omega)).key ≠ L.progId := by
      rw [hOwn6Db]
      exact inv.accounting.binding.notToken.symm
    by_cases hEqT : (t.metas[6]'(by omega)).key = L.targetEscrowKey
    · have hDel0 : prep.readU32 ((V t c 6).dataPtr + 72) = 0 := by
        have h72 : ((V t c 6).dataPtr + 72).toNat = (V t c 6).toNat + 88 + 72 := by
          rw [add_nat 72 rfl (by omega), h88]
        have h32 : prep.readU32 ((V t c 6).dataPtr + 72) =
            (t.serialize L c).readU32 ((V t c 6).dataPtr + 72) := by
          unfold SvmState.readU32
          rw [hPrepAcc _ (by omega),
            hPrepAcc _ (by rw [add_nat 1 rfl (by omega)]
                           omega),
            hPrepAcc _ (by rw [add_nat 2 rfl (by omega)]
                           omega),
            hPrepAcc _ (by rw [add_nat 3 rfl (by omega)]
                           omega)]
        have hDb := slot_readU32 (off := 72) hb (by omega) (hNdAll 6 (by decide)) (by omega)
        rw [hEqT] at hDb
        exact (h32.trans hDb).trans inv.custody.targetDelegate
      simp only [hDel0, ↓reduceIte]
      intro hIn
      have h64 : ((V t c 6).dataPtr + 64).toNat = (V t c 6).toNat + 88 + 64 := by
        rw [add_nat 64 rfl (by omega), h88]
      unfold inSpanNat at hIn
      exact hx (Or.inr ⟨6, by omega, hNdAll 6 (by decide), Or.inr ⟨x.toNat - ((V t c 6).toNat + 88),
        by omega, Or.inr (Or.inr ⟨hEqT, by omega, by omega⟩), by omega⟩⟩)
    · split
      · intro hIn
        have h64 : ((V t c 6).dataPtr + 64).toNat = (V t c 6).toNat + 88 + 64 := by
          rw [add_nat 64 rfl (by omega), h88]
        unfold inSpanNat at hIn
        exact hx (Or.inr ⟨6, by omega, hNdAll 6 (by decide), Or.inr ⟨x.toNat - ((V t c 6).toNat + 88),
          by omega, Or.inl ⟨hNeP6, hNeQ, hEqT⟩, by omega⟩⟩)
      · intro hIn
        unfold inSpanNat at hIn
        exact hx (Or.inr ⟨6, by omega, hNdAll 6 (by decide), Or.inr ⟨x.toNat - ((V t c 6).toNat + 88),
          by omega, Or.inl ⟨hNeP6, hNeQ, hEqT⟩, by omega⟩⟩)

end Percolator.Verify.TypedRewardLinkedOp1Exec

#print axioms Percolator.Verify.TypedRewardLinkedOp1Exec.op1_pull_branch
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedOp1Exec."
