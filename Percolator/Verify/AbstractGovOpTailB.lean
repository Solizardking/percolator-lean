import Percolator.Verify.TypedGovDrainFrame
/-! Escrow-tail transitions for `CloseVoteEscrow` (op 7, tail kept or owner-signed zero unlock) and `CloseVoteRecord`
(op 8, tail kept), plus the frame-then-drain helpers they share. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractGovOpTailB
open LeanSVM Verify MathSpecs FrameAuto Percolator GovernanceModule AbstractGovUnlockLayout TypedGovEscrowCpiFrame
open AbstractGovOpTailA TypedGovDrainFrame
variable {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
  {ix : ByteArray}
theorem slot_len_eq_of_data_only {pid : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix) {j : Nat}
    (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88) {P : Ptr → Prop}
    (hFr : SymExec.SymFrame P (serializeTx c metas sg ix pid) sPost)
    (hNoLen : ∀ x, (slotOf c metas sg j).toNat + 80 ≤ x.toNat → x.toNat < (slotOf c metas sg j).toNat + 88 → ¬ P x) :
    sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88 := by
  have hInfoJ := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hHiJ : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoJ.2.1
  have hLoJ : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfoJ.1
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hNW : (slotOf c metas sg j + ABI.accDataLenOffset).toNat = (slotOf c metas sg j).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80]
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp : (serializeTx c metas sg ix pid).stackSp = STACK_MEM_HI := rfl
  have hSame := readU64_eq_of_memEqRange (s1 := sPost) (s2 := serializeTx c metas sg ix pid)
    (a := slotOf c metas sg j + ABI.accDataLenOffset) (by omega) fun x ⟨hx1, hx2⟩ => hFr.mem x fun hBad =>
      hBad.elim (by
        rw [hSp]
        omega) (hNoLen x (by omega) (by omega))
  exact hSame.trans (hInfoJ.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat hSzJ))
/-- A frame confined to the data of the sized non-dup slot `i` keeps every slot's marker byte. -/
private theorem marker_eq_of_frame {pid : Pubkey} {sPre : SvmState} (hB : AgaveTxBounds c metas sg ix) {i d : Nat}
    (hi : i < metas.length) (hd : d < metas.length)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false) {sz : UInt64}
    (hSz : (c.acctOrEmpty (metas[i]'hi).key).data.size = sz.toNat) {P : Ptr → Prop}
    (hFr : SymExec.SymFrame P (serializeTx c metas sg ix pid) sPre)
    (hP : ∀ x, P x → inSpan (AccountView.dataPtr (slotOf c metas sg i)) sz x) :
    sPre.mem (slotOf c metas sg d) = (serializeTx c metas sg ix pid).mem (slotOf c metas sg d) := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hDle : d ≤ (txAccSpecs c metas sg).length := by
    rw [txAccSpecs_length]
    omega
  have hLoD : (slotOf c metas sg d).toNat = _ :=
    (serializeTx_valid_input_of_bounds c metas sg ix pid hB).accPtr_toNat hDle
  have hSp : (serializeTx c metas sg ix pid).stackSp = STACK_MEM_HI := rfl
  exact hFr.mem _ fun hBad => hBad.elim (by
    rw [hSp]
    omega) fun hW => slot_marker_outside_data (pid := pid) hB hi hd hndi hSz (hP _ hW)
/-- The drain destination chosen by `resolveDrainDest` between two transaction slots is a transaction slot. -/
private theorem drain_run_slot {s sPost : SvmState} {a0 : Ptr} {a b : Nat} {n : UInt8} {e : UInt64}
    (ha : a < metas.length) (hb : b < metas.length)
    (h : (resolveDrainDest (slotOf c metas sg a) (slotOf c metas sg b) n e >>= fun t =>
      drainClosedAccount a0 t) s = .ok () sPost) :
    ∃ d, d < metas.length ∧ drainClosedAccount a0 (slotOf c metas sg d) s = .ok () sPost := by
  unfold resolveDrainDest at h
  simp only [bind_assoc] at h
  svm_symexec +split h
  · exact ⟨b, hb, h⟩
  · exact ⟨a, ha, h⟩
section
variable {sPre sPost : SvmState} (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
  {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
  (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
include hB hE hkj hndj
/-- A frame confined to the data of slot `i ≠ j` followed by draining slot `i` keeps the escrow tail of slot `j`. -/
private theorem frame_drain_tail {i d : Nat} (hi : i < metas.length) (hd : d < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false) {sz : UInt64}
    (hSz : (c.acctOrEmpty (metas[i]'hi).key).data.size = sz.toNat) (h4 : 4 ≤ sz.toNat) {P : Ptr → Prop}
    (hFr : SymExec.SymFrame P (serializeTx c metas sg ix cfg.govProg) sPre)
    (hP : ∀ x, P x → inSpan (AccountView.dataPtr (slotOf c metas sg i)) sz x)
    (hSp : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDr : drainClosedAccount (slotOf c metas sg i) (slotOf c metas sg d) sPre = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x → sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x :=
  fun x hx => (drain_preserves_tail_of_ne hB hE hi hd hj hne hkj hndi hndj (by omega) hSp
    (marker_eq_of_frame hB hi hd hndi hSz hFr hP) hDr x hx).trans
    (escrow_slot_tail_eq_of_frame hB hE hj hndj hFr (fun y hy hW => nonDup_data_disj_escrowTail (pid := cfg.govProg)
      hB hi hj hne hndi hndj (hkj.symm ▸ hE.size) (by omega) hy (hP y hW)) x hx)
theorem op7_closeEscrow_step_tail
    (hOk : handleCloseVoteEscrow ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    (∀ x, EscrowTail (slotOf c metas sg j) x → sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x) ∨
    (ownerKey ∈ sg ∧ sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88 ∧
      (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg j))).unlockSlot = 0) := by
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat := (by decide : 41 ≤ STACK_MEM_HI.toNat)
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCloseVoteEscrow checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  rw [ha0] at hcursor hreq_1 hreq_3 hkey hs₃ hframe hOk
  obtain rfl : owner = slotOf c metas sg 1 := nextCursor_eq_slot hB (by omega) hcursor
  obtain rfl : dest = slotOf c metas sg 2 := nextCursor_eq_slot hB (by omega) hcursor_1
  obtain ⟨d, hd, hDr⟩ := drain_run_slot (by omega) (by omega) hOk
  have h0lt : 0 < metas.length := by omega
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSpPre : s₃.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hstack.2
    omega
  obtain ⟨-, hHi0, hPD0, hSp0⟩ := slot_data_bounds hB h0lt hnd0 hSz0
  have hIn : ∀ x, SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 0) + VoteEscrow.amountOff) 8 x ∨
      SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 0) + VoteEscrow.unlockSlotOff) 8 x →
      inSpan (AccountView.dataPtr (slotOf c metas sg 0)) VoteEscrow.size x := fun x hW =>
    hW.elim (field_wspan_in_data hHi0 (by decide)) (field_wspan_in_data hHi0 (by decide))
  by_cases h0j : 0 = j
  · subst h0j
    have hDrEq := drain_preserves_self_len_unlock hB hE hd hj hkj hndj hSpPre
      (marker_eq_of_frame hB h0lt hd hnd0 hSz0 hframe hIn) hDr
    have hLenPre : s₃.readU64 (slotOf c metas sg 0 + ABI.accDataLenOffset) = 88 := by
      refine slot_len_eq_of_data_only hB hj hndj (hkj.symm ▸ hE.size) hframe fun x hx1 hx2 hW => ?_
      have hI := hIn x hW
      unfold inSpan at hI
      omega
    have hs3' : VoteEscrow.set_unlockSlot (AccountView.dataPtr (slotOf c metas sg 0)) 0 s₂ = .ok () s₃ := by
      simpa [VoteEscrow.set_unlockSlot] using hs₃
    exact .inr ⟨(escrow_owner_signer hB hE hj hkj hndj (by omega) hreq_5 hkey hreq_7).2, hDrEq.1.trans hLenPre,
      hDrEq.2.trans (by
        simpa using congrArg VoteEscrow.unlockSlot (VoteEscrow.set_unlockSlot_read _ 0 hSp0 hs3'))⟩
  · exact .inl (frame_drain_tail hB hE hj hkj hndj h0lt hd h0j hnd0 hSz0 (by decide) hframe hIn hSpPre hDr)
theorem op8_closeVoteRec_preserves_tail
    (hOk : handleCloseVoteRecord ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x → sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := by
  have hLo : 145 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat := (by decide : 145 ≤ STACK_MEM_HI.toNat)
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCloseVoteRecord checkRec checkPdaKey AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec +split hOk
  all_goals try exact hLo
  all_goals try exact hHi
  all_goals
    obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
    have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
    rw [ha0] at hcursor hreq_1 hreq_3 hframe hOk
    obtain rfl : prop = slotOf c metas sg 1 := nextCursor_eq_slot hB (by omega) hcursor
    obtain rfl : voter = slotOf c metas sg 2 := nextCursor_eq_slot hB (by omega) hcursor_1
    obtain rfl : dest = slotOf c metas sg 3 := nextCursor_eq_slot hB (by omega) hcursor_2
    obtain ⟨d, hd, hDr⟩ := drain_run_slot (by omega) (by omega) hOk
    have h0lt : 0 < metas.length := by omega
    have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
    have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
    exact frame_drain_tail hB hE hj hkj hndj h0lt hd
      (slot_ne_of_reads hB hE hj hkj hndj h0lt hreq_1 hreq_3 (.inl (by decide))) hnd0 hSz0 (by decide) hframe
      (fun x hW => field_wspan_in_data (slot_data_bounds hB h0lt hnd0 hSz0).2.1 (by decide) hW) (by
        have := hstack.2
        omega) hDr
end
end Percolator.Verify.AbstractGovOpTailB

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovOpTailB."
