import Percolator.Verify.AbstractGovOpTailA

/-!
# Drain-Account Frame Helpers and `CloseProposal` (Op 9) Tail Preservation

Proves that `drainClosedAccount` preserves `EscrowTail slotJ` whenever the drained account is
not slot `j`, and preserves `dataLen` and `unlockSlot` even when draining slot `j` itself.
Applies this to `handleCloseProposal` (op 9).
-/

namespace Percolator.Verify.TypedGovDrainFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractGovOpTailA

theorem header_wspan_disj_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hkj : (metas[j]'hj).key = escrowKey)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {off w : UInt64} (hFit : off.toNat + w.toNat ≤ 80)
    {x : Ptr} (hx : EscrowTail (slotOf c metas sg j) x)
    (hW : SymExec.WSpan (slotOf c metas sg i + off) w.toNat x) : False := by
  have hInfoI := serializeTx_slot_info c metas sg ix cfg.govProg hB hi hndi
  have hHiI : (slotOf c metas sg i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
  have hAdd : (slotOf c metas sg i + off).toNat = (slotOf c metas sg i).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hXlt := x.toNat_lt
  unfold SymExec.WSpan at hW
  rw [hAdd] at hW
  have hIn : inSpan (slotOf c metas sg i + off) w x := by
    unfold inSpan
    rw [hAdd]
    by_cases hGe : (slotOf c metas sg i).toNat + off.toNat ≤ x.toNat
    · have hMod : (x.toNat + (2 ^ 64 - ((slotOf c metas sg i).toNat + off.toNat))) % 2 ^ 64 =
          x.toNat - ((slotOf c metas sg i).toNat + off.toNat) := by
        have h1 : x.toNat + (2 ^ 64 - ((slotOf c metas sg i).toNat + off.toNat)) =
            2 ^ 64 + (x.toNat - ((slotOf c metas sg i).toNat + off.toNat)) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hMod] at hW
      omega
    · have hMod : (x.toNat + (2 ^ 64 - ((slotOf c metas sg i).toNat + off.toNat))) % 2 ^ 64 =
          x.toNat + (2 ^ 64 - ((slotOf c metas sg i).toNat + off.toNat)) :=
        Nat.mod_eq_of_lt (by omega)
      rw [hMod] at hW
      omega
  have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88 := hkj.symm ▸ hE.size
  exact nonDup_header_range_disj_escrowTail (pid := cfg.govProg) hB hi hj hndi hndj hSzJ hFit hx hIn

theorem drain_preserves_tail_of_ne {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPre sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {i d j : Nat} (hi : i < metas.length) (hd : d < metas.length) (hj : j < metas.length)
    (hne : i ≠ j) (hkj : (metas[j]'hj).key = escrowKey)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSz4 : 4 ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size)
    (hSpHi : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDmk : sPre.mem (slotOf c metas sg d) =
      (serializeTx c metas sg ix cfg.govProg).mem (slotOf c metas sg d))
    (hDr : drainClosedAccount (slotOf c metas sg i) (slotOf c metas sg d) sPre = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x → sPost.mem x = sPre.mem x := by
  unfold drainClosedAccount AccountView.requireNonDup at hDr
  simp only [bind_assoc] at hDr
  svm_symexec hDr
  have hndd := nonDup_of_mem_marker hB hd (hDmk.symm.trans hreq)
  intro x hx
  have hInfoJ := serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj
  have hSt := escrowTail_ge_stackHi hInfoJ.1 hx
  refine hframe.mem x fun hBad => hBad.elim (by omega) fun hW => ?_
  rcases hW with (wD | wI) | wM
  · exact header_wspan_disj_tail hB hE hd hj hkj hndd hndj (off := ABI.accLamportsOffset) (w := 8)
      (by decide) hx wD
  · exact header_wspan_disj_tail hB hE hi hj hkj hndi hndj (off := ABI.accLamportsOffset) (w := 8)
      (by decide) hx wI
  · have hInfoI := serializeTx_slot_info c metas sg ix cfg.govProg hB hi hndi
    have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88 := hkj.symm ▸ hE.size
    have hHiI' : (slotOf c metas sg i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have hHiI : (slotOf c metas sg i).toNat + 88 + (4 : UInt64).toNat +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by omega
    exact nonDup_data_disj_escrowTail (pid := cfg.govProg) hB hi hj hne hndi hndj hSzJ (sz := 4)
      (by omega) hx (field_wspan_in_data hHiI (by decide) wM)

theorem drain_preserves_self_len_unlock {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPre sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {d j : Nat} (hd : d < metas.length) (hj : j < metas.length)
    (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSpHi : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDmk : sPre.mem (slotOf c metas sg d) =
      (serializeTx c metas sg ix cfg.govProg).mem (slotOf c metas sg d))
    (hDr : drainClosedAccount (slotOf c metas sg j) (slotOf c metas sg d) sPre = .ok () sPost) :
    sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) =
      sPre.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) ∧
    (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg j))).unlockSlot =
      (VoteEscrow.read sPre (AccountView.dataPtr (slotOf c metas sg j))).unlockSlot := by
  unfold drainClosedAccount AccountView.requireNonDup at hDr
  simp only [bind_assoc] at hDr
  svm_symexec hDr
  have hndd := nonDup_of_mem_marker hB hd (hDmk.symm.trans hreq)
  have hInfoJ := serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj
  have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88 := hkj.symm ▸ hE.size
  have hHiJ : (slotOf c metas sg j).toNat + 88 + 88 +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSzJ ▸ hInfoJ.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hAgree : ∀ x : Ptr,
      ((slotOf c metas sg j).toNat + 80 ≤ x.toNat ∧ x.toNat < (slotOf c metas sg j).toNat + 88) ∨
      ((slotOf c metas sg j).toNat + 168 ≤ x.toNat ∧ x.toNat < (slotOf c metas sg j).toNat + 176) →
      sPost.mem x = sPre.mem x := by
    intro x hx
    have hTail : EscrowTail (slotOf c metas sg j) x := by
      unfold EscrowTail
      omega
    have hSt := escrowTail_ge_stackHi hInfoJ.1 hTail
    refine hframe.mem x fun hBad => hBad.elim (by omega) fun hW => ?_
    rcases hW with (wD | wJ) | wM
    · exact header_wspan_disj_tail hB hE hd hj hkj hndd hndj (off := ABI.accLamportsOffset) (w := 8)
        (by decide) hTail wD
    · exact header_wspan_disj_tail hB hE hj hj hkj hndj hndj (off := ABI.accLamportsOffset) (w := 8)
        (by decide) hTail wJ
    · have h4 : (4 : UInt64).toNat = 4 := rfl
      have hIn := field_wspan_in_data (sz := 4) (by omega) (by decide) wM
      unfold inSpan at hIn
      rw [hPD] at hIn
      omega
  have hLenNW : (slotOf c metas sg j + ABI.accDataLenOffset).toNat = (slotOf c metas sg j).toNat + 80 := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    rw [u64_add_toNat_noWrap (by omega), h80]
  have hUlNW : (AccountView.dataPtr (slotOf c metas sg j) + VoteEscrow.unlockSlotOff).toNat =
      (slotOf c metas sg j).toNat + 168 := by
    have h80 : VoteEscrow.unlockSlotOff.toNat = 80 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPD, h80]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨readU64_eq_of_memEqRange (by omega) fun x hx => hAgree x (Or.inl (by
      rcases hx with ⟨hx1, hx2⟩
      omega)), ?_⟩
  unfold VoteEscrow.read
  exact readU64_eq_of_memEqRange (by omega) fun x hx => hAgree x (Or.inr (by
    rcases hx with ⟨hx1, hx2⟩
    omega))

private theorem accOffsetNat_add_stride_le {specs : List SerializedAccSpec} :
    ∀ {i j : Nat} (hlt : i < j) (hj : j < specs.length),
      accOffsetNat specs i + (specs[i]'(Nat.lt_trans hlt hj)).stride.toNat ≤ accOffsetNat specs j := by
  induction specs with
  | nil =>
    intro i j _ hj
    cases hj
  | cons sp rest ih =>
    intro i j hlt hj
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [accOffsetNat, List.getElem_cons_zero, Nat.zero_add]
        exact Nat.le_add_right _ _
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [accOffsetNat, List.getElem_cons_succ]
        have h := ih (Nat.lt_of_succ_lt_succ hlt) (Nat.lt_of_succ_lt_succ hj)
        omega

theorem slot_marker_outside_data {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {i d : Nat} (hi : i < metas.length) (hd : d < metas.length)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    {sz : UInt64} (hSzI : (c.acctOrEmpty (metas[i]'hi).key).data.size = sz.toNat) :
    ¬ inSpan (AccountView.dataPtr (slotOf c metas sg i)) sz (slotOf c metas sg d) := by
  intro hIn
  have hv := serializeTx_valid_input_of_bounds c metas sg ix pid hB
  have hInfoI := serializeTx_slot_info c metas sg ix pid hB hi hndi
  have hHiI : (slotOf c metas sg i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg i) (by omega)
  unfold inSpan at hIn
  rw [hPD] at hIn
  by_cases hEq : i = d
  · subst hEq
    omega
  · have hDle : d ≤ (txAccSpecs c metas sg).length := by
      rw [txAccSpecs_length]
      omega
    have hIle : i ≤ (txAccSpecs c metas sg).length := by
      rw [txAccSpecs_length]
      omega
    have hDp : (slotOf c metas sg d).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas sg) d :=
      hv.accPtr_toNat hDle
    have hIp : (slotOf c metas sg i).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas sg) i :=
      hv.accPtr_toNat hIle
    rcases Nat.lt_or_gt_of_ne hEq with hlt | hgt
    · have hStr := accOffsetNat_add_stride_le hlt ((txAccSpecs_length c metas sg).symm ▸ hd)
      have hFlds := txAccSpecs_nonDup_fields c metas sg hi hndi
      have hSmall := hB.2.1 (metas[i]'hi) (List.getElem_mem hi)
      have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      have hDL : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).dataLen.toNat =
          (c.acctOrEmpty (metas[i]'hi).key).data.size := by
        rw [hFlds.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hBd := accStride_bounds ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).dataLen
        (by omega)
      have hStrEq : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).stride =
          (((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).dataLen +
            ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        simp [SerializedAccSpec.stride, hndi]
      rw [hStrEq] at hStr
      omega
    · have hStr := accOffsetNat_add_stride_le hgt ((txAccSpecs_length c metas sg).symm ▸ hi)
      omega

theorem op9_closeProp_preserves_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hOk : handleCloseProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x →
      sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := by
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCloseProposal finalizeEndSlot checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hreq_3 hOk
  have ha1 : realm = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : dest = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88 := hkj.symm ▸ hE.size
  have h144 : GovProposal.size.toNat = 144 := rfl
  have h0ne : 0 ≠ j := by
    intro hEq
    subst hEq
    omega
  have hSpPre : s₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hstack.2
    omega
  have hDmk : s₁.mem (slotOf c metas sg 2) =
      (serializeTx c metas sg ix cfg.govProg).mem (slotOf c metas sg 2) := by
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.govProg hB
    have h2le : 2 ≤ (txAccSpecs c metas sg).length := by
      rw [txAccSpecs_length]
      omega
    have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := by
      rw [hv.accPtr_toNat h2le]
      omega
    exact hframe.mem _ fun hBad => hBad.elim (by omega) id
  intro x hx
  have hInfoJ := serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj
  have hSt := escrowTail_ge_stackHi hInfoJ.1 hx
  have hMid := hframe.mem x fun hBad => hBad.elim (by omega) id
  exact (drain_preserves_tail_of_ne hB hE h0lt h2lt hj h0ne hkj hnd0 hndj (by omega) hSpPre hDmk hOk x hx).trans hMid

end Percolator.Verify.TypedGovDrainFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovDrainFrame."
