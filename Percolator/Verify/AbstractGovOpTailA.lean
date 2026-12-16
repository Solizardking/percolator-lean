import Percolator.Verify.TypedGovEscrowCpiFrame
import Percolator.Verify.AbstractGovernanceSpecsStory
/-! Escrow-tail preservation for the CPI-free Governance opcodes `0, 3, 5, 10`, plus the shared slot helpers. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractGovOpTailA
open LeanSVM Verify MathSpecs FrameAuto Percolator GovernanceModule AbstractGovUnlockLayout TypedGovEscrowCpiFrame
abbrev slotOf (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (k : Nat) : Ptr :=
  accPtr ACC_MEM_LO (txAccSpecs c metas sg) k
variable {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
  {ix : ByteArray}
theorem metas_len_ge (hB : AgaveTxBounds c metas sg ix) {n k : UInt64} (hn : n = UInt64.ofNat metas.length)
    (hge : n ≥ k) {m : Nat} (hm : m ≤ k.toNat) : m ≤ metas.length := by
  have hk := UInt64.le_iff_toNat_le.mp hge
  have hMl : metas.length ≤ 255 := hB.1
  rw [hn, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hk
  omega
theorem slot_size_of_read {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix) {k : Nat} (hk : k < metas.length)
    (hnd : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false) {sz : UInt64}
    (hRd : (serializeTx c metas sg ix pid).readU64 (slotOf c metas sg k + ABI.accDataLenOffset) = sz) :
    (c.acctOrEmpty (metas[k]'hk).key).data.size = sz.toNat := by
  have hN := congrArg UInt64.toNat ((serializeTx_slot_info c metas sg ix pid hB hk hnd).2.2.2.2.2.2.1.symm.trans hRd)
  have hSmall := hB.2.1 (metas[k]'hk) (List.getElem_mem hk)
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hN
  exact hN
/-- Address geometry of the data region of a sized non-dup slot. -/
theorem slot_data_bounds (hB : AgaveTxBounds c metas sg ix) {k : Nat} (hk : k < metas.length)
    (hnd : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false) {sz : UInt64}
    (hSz : (c.acctOrEmpty (metas[k]'hk).key).data.size = sz.toNat) :
    ACC_MEM_LO.toNat ≤ (slotOf c metas sg k).toNat ∧
    (slotOf c metas sg k).toNat + 88 + sz.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
    (AccountView.dataPtr (slotOf c metas sg k)).toNat = (slotOf c metas sg k).toNat + 88 ∧
    SpanValid (AccountView.dataPtr (slotOf c metas sg k)) sz := by
  have hInfo := serializeTx_slot_info c metas sg ix (metas[k]'hk).key hB hk hnd
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg k).toNat := hInfo.1
  have hHi : (slotOf c metas sg k).toNat + 88 + sz.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hSz ▸ hInfo.2.1
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg k) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨hLo, hHi, hPD, by omega, by omega⟩
theorem field_wspan_in_data {p : Ptr} {sz off : UInt64} {w : Nat} {x : Ptr}
    (hHi : p.toNat + 88 + sz.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hFit : off.toNat + w ≤ sz.toNat) (hx : SymExec.WSpan (AccountView.dataPtr p + off) w x) :
    inSpan (AccountView.dataPtr p) sz x := by
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := p) (by omega)
  have hXlt := x.toNat_lt
  unfold SymExec.WSpan at hx
  rw [u64_add_toNat_noWrap (by omega)] at hx
  unfold inSpan
  omega
theorem escrow_slot_tail_eq_of_frame {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    (_hE : GovEscrowLive cfg escrowKey ownerKey c) {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false) {P : Ptr → Prop}
    (hFr : SymExec.SymFrame P (serializeTx c metas sg ix cfg.govProg) sPost)
    (hDisj : ∀ x, EscrowTail (slotOf c metas sg j) x → ¬ P x) :
    ∀ x, EscrowTail (slotOf c metas sg j) x → sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := by
  intro x hx
  have hSt := escrowTail_ge_stackHi (serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj).1 hx
  have hSp : (serializeTx c metas sg ix cfg.govProg).stackSp = STACK_MEM_HI := rfl
  exact hFr.mem x fun hBad => hBad.elim (by
    rw [hSp]
    omega) (hDisj x hx)
theorem field_wspan_disj_tail (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j) (hkj : (metas[j]'hj).key = escrowKey)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {sz off : UInt64} {w : Nat} (hSzI : (c.acctOrEmpty (metas[i]'hi).key).data.size = sz.toNat)
    (hFit : off.toNat + w ≤ sz.toNat) {x : Ptr} (hx : EscrowTail (slotOf c metas sg j) x)
    (hW : SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg i) + off) w x) : False :=
  nonDup_data_disj_escrowTail (pid := cfg.govProg) hB hi hj hne hndi hndj (hkj.symm ▸ hE.size) (by omega) hx
    (field_wspan_in_data (slot_data_bounds hB hi hndi hSzI).2.1 hFit hW)
section
variable {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c) {j : Nat}
  (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
  (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
include hB hE hkj hndj
theorem escrow_slot_magic :
    let s0 := serializeTx c metas sg ix cfg.govProg
    let p := slotOf c metas sg j
    s0.readU64 (p + ABI.accDataLenOffset) = 88 ∧ s0.readU32 (AccountView.dataPtr p) = GOV_ESCROW_MAGIC ∧
    VoteEscrow.read s0 (AccountView.dataPtr p) = escrowRecord c escrowKey := by
  have hInfo := serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj
  have hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = VoteEscrow.size.toNat := hkj.symm ▸ hE.size
  let codec : TypedStructCodec VoteEscrow := svm_codec VoteEscrow
  have hRead : VoteEscrow.read (serializeTx c metas sg ix cfg.govProg)
      (AccountView.dataPtr (slotOf c metas sg j)) = escrowRecord c escrowKey := by
    have hEq := codec.readBytes_eq (ba := (c.acctOrEmpty (metas[j]'hj).key).data)
      (slot_data_bounds hB hj hndj hSz).2.2.2 fun k hk => by
        have hCsz : codec.size.toNat = 88 := rfl
        have h88 : VoteEscrow.size.toNat = 88 := rfl
        exact (hInfo.2.2.2.2.2.2.2.2.2 k (by omega)).symm
    exact hEq.symm.trans (by
      rw [hkj]
      rfl)
  exact ⟨hInfo.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat hSz), by
    simpa [VoteEscrow.read, u64_add_0] using (congrArg VoteEscrow.magic hRead).trans hE.magic, hRead⟩
/-- A marked slot `i` whose data length is not 88, or whose magic is not the escrow magic, is not slot `j`. -/
theorem slot_ne_of_reads {i : Nat} (hi : i < metas.length) {sz : UInt64}
    (hMk : (serializeTx c metas sg ix cfg.govProg).mem (slotOf c metas sg i) = ABI.nonDupMarker)
    (hLen : (serializeTx c metas sg ix cfg.govProg).readU64 (slotOf c metas sg i + ABI.accDataLenOffset) = sz)
    (hNe : sz.toNat ≠ 88 ∨ ∃ m, (serializeTx c metas sg ix cfg.govProg).readU32
      (AccountView.dataPtr (slotOf c metas sg i) + 0) = m ∧ m ≠ GOV_ESCROW_MAGIC) : i ≠ j := by
  rintro rfl
  have hSz := slot_size_of_read hB hi (nonDup_of_mem_marker hB hi hMk) hLen
  have hSzJ : (c.acctOrEmpty (metas[i]'hi).key).data.size = 88 := hkj.symm ▸ hE.size
  obtain h | ⟨m, hm, hne⟩ := hNe
  · omega
  · rw [u64_add_0] at hm
    exact hne (hm.symm.trans (escrow_slot_magic hB hE hj hkj hndj).2.1)
/-- A field write inside the data of such a slot `i` misses the escrow tail of slot `j`. -/
theorem escTail_miss {i : Nat} (hi : i < metas.length) {sz off : UInt64} {w : Nat}
    (hMk : (serializeTx c metas sg ix cfg.govProg).mem (slotOf c metas sg i) = ABI.nonDupMarker)
    (hLen : (serializeTx c metas sg ix cfg.govProg).readU64 (slotOf c metas sg i + ABI.accDataLenOffset) = sz)
    (hNe : sz.toNat ≠ 88 ∨ ∃ m, (serializeTx c metas sg ix cfg.govProg).readU32
      (AccountView.dataPtr (slotOf c metas sg i) + 0) = m ∧ m ≠ GOV_ESCROW_MAGIC)
    (hFit : off.toNat + w ≤ sz.toNat) {x : Ptr} (hx : EscrowTail (slotOf c metas sg j) x)
    (hW : SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg i) + off) w x) : False :=
  have hnd := nonDup_of_mem_marker hB hi hMk
  field_wspan_disj_tail hB hE hi hj (slot_ne_of_reads hB hE hj hkj hndj hi hMk hLen hNe) hkj hnd hndj
    (slot_size_of_read hB hi hnd hLen) hFit hx hW
/-- The slot `k` whose key equals the escrow's stored owner carries `ownerKey`, and its signer flag puts it in `sg`. -/
theorem escrow_owner_signer {k : Nat} (hk : k < metas.length)
    (hMk : (serializeTx c metas sg ix cfg.govProg).mem (slotOf c metas sg k) = ABI.nonDupMarker)
    (hKey : readPubkey (serializeTx c metas sg ix cfg.govProg)
      (AccountView.dataPtr (slotOf c metas sg j) + VoteEscrow.ownerOff) =
      readPubkey (serializeTx c metas sg ix cfg.govProg) (AccountView.keyPtr (slotOf c metas sg k)))
    (hSig : (serializeTx c metas sg ix cfg.govProg).mem (slotOf c metas sg k + ABI.accIsSignerOffset) ≠ 0) :
    (metas[k]'hk).key = ownerKey ∧ ownerKey ∈ sg := by
  have hInfo := serializeTx_slot_info c metas sg ix cfg.govProg hB hk (nonDup_of_mem_marker hB hk hMk)
  have hEo : (VoteEscrow.read (serializeTx c metas sg ix cfg.govProg)
      (AccountView.dataPtr (slotOf c metas sg j))).owner = ownerKey := by
    rw [(escrow_slot_magic hB hE hj hkj hndj).2.2]
    exact hE.owner
  have hK : (metas[k]'hk).key = ownerKey := hInfo.2.2.2.1.symm.trans (hKey.symm.trans hEo)
  exact ⟨hK, hK ▸ hInfo.2.2.2.2.2.2.2.1.mp hSig⟩
theorem op0_initRealm_preserves_tail
    (hOk : handleInitGovRealm ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x → sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := by
  have hLo : 145 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat := (by decide : 145 ≤ STACK_MEM_HI.toNat)
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleInitGovRealm checkRec AccountView.requireNonDup checkSplMint checkSplAccount
    checkUserSplAccount at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
  rw [ha0] at hreq_1 hreq_3 hreq_4 hframe
  refine escrow_slot_tail_eq_of_frame hB hE hj hndj hframe fun x hx hW => ?_
  rcases hW with (((((w | w) | w) | w) | w) | w) | w
  all_goals exact escTail_miss hB hE hj hkj hndj (by omega) hreq_1 hreq_3 (.inr ⟨_, hreq_4, by decide⟩) (by decide) hx w
theorem op3_createProp_preserves_tail
    (hOk : handleCreateProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x → sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := by
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat := (by decide : 41 ≤ STACK_MEM_HI.toNat)
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCreateProposal checkRec checkSized AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
  rw [ha0] at hcursor hreq_1 hreq_3 hreq_4 hframe
  obtain rfl : prop = slotOf c metas sg 1 := nextCursor_eq_slot hB (by omega) hcursor
  refine escrow_slot_tail_eq_of_frame hB hE hj hndj hframe fun x hx hW => ?_
  rcases hW with ((((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w)
  · exact escTail_miss hB hE hj hkj hndj (by omega) hreq_1 hreq_3 (.inr ⟨_, hreq_4, by decide⟩) (by decide) hx w
  all_goals exact escTail_miss hB hE hj hkj hndj (by omega) hreq_5 hreq_8 (.inl (by decide)) (by decide) hx w
theorem op5_finalize_preserves_tail
    (hOk : handleFinalizeProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x → sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := by
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat := (by decide : 41 ≤ STACK_MEM_HI.toNat)
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleFinalizeProposal finalizeEndSlot checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  rw [ha0] at hreq_1 hreq_3 hframe
  exact escrow_slot_tail_eq_of_frame hB hE hj hndj hframe fun x hx hW =>
    escTail_miss hB hE hj hkj hndj (by omega) hreq_1 hreq_3 (.inl (by decide)) (by decide) hx hW
theorem op10_veto_preserves_tail
    (hOk : handleVetoProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x → sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := by
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat := (by decide : 41 ≤ STACK_MEM_HI.toNat)
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleVetoProposal finalizeEndSlot checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  rw [ha0] at hcursor hreq_1 hreq_3 hframe
  obtain rfl : origProp = slotOf c metas sg 1 := nextCursor_eq_slot hB (by omega) hcursor
  refine escrow_slot_tail_eq_of_frame hB hE hj hndj hframe fun x hx hW => ?_
  rcases hW with w | w
  · exact escTail_miss hB hE hj hkj hndj (by omega) hreq_1 hreq_3 (.inl (by decide)) (by decide) hx w
  · exact escTail_miss hB hE hj hkj hndj (by omega) hreq_5 hreq_7 (.inl (by decide)) (by decide) hx w
end
end Percolator.Verify.AbstractGovOpTailA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovOpTailA."
