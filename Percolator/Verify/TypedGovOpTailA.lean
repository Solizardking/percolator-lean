import Percolator.Verify.TypedGovEscrowCpiFrame
import Percolator.Verify.TypedGovernanceSpecs

/-!
# Escrow Tail Preservation for CPI-Free Governance Opcodes (`0, 3, 5, 10`)

Proves that `InitGovRealm` (op 0), `CreateProposal` (op 3), `FinalizeProposal` (op 5), and
`VetoProposal` (op 10) leave `EscrowTail slotJ` (`dataLen` + 88-byte `VoteEscrow` payload)
byte-for-byte unchanged for any live `VoteEscrow` at non-duplicate slot `j`.
-/

namespace Percolator.Verify.TypedGovOpTailA

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame

abbrev slotOf (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (k : Nat) : Ptr :=
  accPtr ACC_MEM_LO (txAccSpecs c metas sg) k

theorem metas_len_ge {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas sg ix) {n k : UInt64} (hn : n = UInt64.ofNat metas.length)
    (hge : n ≥ k) {m : Nat} (hm : m ≤ k.toNat) : m ≤ metas.length := by
  have hk := UInt64.le_iff_toNat_le.mp hge
  have hMl : metas.length ≤ 255 := hB.1
  rw [hn, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hk
  omega

theorem slot_size_of_read {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix) {k : Nat} (hk : k < metas.length)
    (hnd : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    {sz : UInt64}
    (hRd : (serializeTx c metas sg ix pid).readU64 (slotOf c metas sg k + ABI.accDataLenOffset) = sz) :
    (c.acctOrEmpty (metas[k]'hk).key).data.size = sz.toNat := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hk hnd
  have hEq := hInfo.2.2.2.2.2.2.1.symm.trans hRd
  have hSmall := hB.2.1 (metas[k]'hk) (List.getElem_mem hk)
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hN := congrArg UInt64.toNat hEq
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hN
  exact hN

theorem escrow_slot_magic {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false) :
    let s0 := serializeTx c metas sg ix cfg.govProg
    let p := slotOf c metas sg j
    s0.readU64 (p + ABI.accDataLenOffset) = 88 ∧
    s0.readU32 (AccountView.dataPtr p) = GOV_ESCROW_MAGIC ∧
    VoteEscrow.read s0 (AccountView.dataPtr p) = escrowRecord c escrowKey := by
  have hInfo := serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj
  have hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88 := hkj.symm ▸ hE.size
  have hLen : (serializeTx c metas sg ix cfg.govProg).readU64
      (slotOf c metas sg j + ABI.accDataLenOffset) = 88 :=
    hInfo.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat hSz)
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp : SpanValid (AccountView.dataPtr (slotOf c metas sg j)) VoteEscrow.size := by
    have h88 : VoteEscrow.size.toNat = 88 := rfl
    exact ⟨by omega, by omega⟩
  let codec : TypedStructCodec VoteEscrow := svm_codec VoteEscrow
  have hRead : VoteEscrow.read (serializeTx c metas sg ix cfg.govProg)
      (AccountView.dataPtr (slotOf c metas sg j)) = escrowRecord c escrowKey := by
    have hEq := codec.readBytes_eq (ba := (c.acctOrEmpty (metas[j]'hj).key).data) hSp fun k hk => by
      have hCsz : codec.size.toNat = 88 := rfl
      exact (hInfo.2.2.2.2.2.2.2.2.2 k (by omega)).symm
    exact hEq.symm.trans (by
      rw [hkj]
      rfl)
  have hMag : (serializeTx c metas sg ix cfg.govProg).readU32
      (AccountView.dataPtr (slotOf c metas sg j)) = GOV_ESCROW_MAGIC := by
    simpa [VoteEscrow.read, u64_add_0] using (congrArg VoteEscrow.magic hRead).trans hE.magic
  exact ⟨hLen, hMag, hRead⟩

theorem field_wspan_in_data {p : Ptr} {sz off : UInt64} {w : Nat} {x : Ptr}
    (hHi : p.toNat + 88 + sz.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hFit : off.toNat + w ≤ sz.toNat)
    (hx : SymExec.WSpan (AccountView.dataPtr p + off) w x) :
    inSpan (AccountView.dataPtr p) sz x := by
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := p) (by omega)
  have hAdd : (AccountView.dataPtr p + off).toNat = (AccountView.dataPtr p).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  unfold SymExec.WSpan at hx
  rw [hAdd] at hx
  have hXlt := x.toNat_lt
  unfold inSpan
  by_cases hGe : (AccountView.dataPtr p).toNat + off.toNat ≤ x.toNat
  · have hMod : (x.toNat + (2 ^ 64 - ((AccountView.dataPtr p).toNat + off.toNat))) % 2 ^ 64 =
        x.toNat - ((AccountView.dataPtr p).toNat + off.toNat) := by
      have h1 : x.toNat + (2 ^ 64 - ((AccountView.dataPtr p).toNat + off.toNat)) =
          2 ^ 64 + (x.toNat - ((AccountView.dataPtr p).toNat + off.toNat)) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hMod] at hx
    omega
  · have hMod : (x.toNat + (2 ^ 64 - ((AccountView.dataPtr p).toNat + off.toNat))) % 2 ^ 64 =
        x.toNat + (2 ^ 64 - ((AccountView.dataPtr p).toNat + off.toNat)) :=
      Nat.mod_eq_of_lt (by omega)
    rw [hMod] at hx
    omega

theorem field_wspan_disj_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hkj : (metas[j]'hj).key = escrowKey)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {sz off : UInt64} {w : Nat}
    (hSzI : (c.acctOrEmpty (metas[i]'hi).key).data.size = sz.toNat)
    (hFit : off.toNat + w ≤ sz.toNat)
    {x : Ptr} (hx : EscrowTail (slotOf c metas sg j) x)
    (hW : SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg i) + off) w x) : False := by
  have hInfoI := serializeTx_slot_info c metas sg ix cfg.govProg hB hi hndi
  have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88 := hkj.symm ▸ hE.size
  have hHiI : (slotOf c metas sg i).toNat + 88 + sz.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSzI ▸ hInfoI.2.1
  exact nonDup_data_disj_escrowTail (pid := cfg.govProg) hB hi hj hne hndi hndj hSzJ
    (by omega) hx (field_wspan_in_data hHiI hFit hW)

theorem escrow_slot_tail_eq_of_frame {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (_hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {P : Ptr → Prop}
    (hFr : SymExec.SymFrame P (serializeTx c metas sg ix cfg.govProg) sPost)
    (hDisj : ∀ x, EscrowTail (slotOf c metas sg j) x → ¬ P x) :
    ∀ x, EscrowTail (slotOf c metas sg j) x →
      sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := by
  intro x hx
  have hInfo := serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj
  have hSt := escrowTail_ge_stackHi hInfo.1 hx
  have hSp : (serializeTx c metas sg ix cfg.govProg).stackSp = STACK_MEM_HI := rfl
  exact hFr.mem x fun hBad => hBad.elim (by
    rw [hSp]
    omega) (hDisj x hx)

theorem op0_initRealm_preserves_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hOk : handleInitGovRealm ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x →
      sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := by
  have hLo : 145 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 145 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleInitGovRealm checkRec AccountView.requireNonDup checkSplMint checkSplAccount
    checkUserSplAccount at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
  have h0lt : 0 < metas.length := by omega
  rw [ha0] at hreq_1 hreq_3 hreq_4 hframe
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have h0ne : 0 ≠ j := by
    intro hEq
    subst hEq
    have hMag := (escrow_slot_magic hB hE hj hkj hndj).2.1
    have hZero : (serializeTx c metas sg ix cfg.govProg).readU32
        (AccountView.dataPtr (slotOf c metas sg 0)) = 0 := by
      simpa [u64_add_0] using hreq_4
    have hBad : GOV_ESCROW_MAGIC = 0 := hMag.symm.trans hZero
    cases hBad
  refine escrow_slot_tail_eq_of_frame hB hE hj hndj hframe fun x hx hW => ?_
  rcases hW with (((((w | w) | w) | w) | w) | w) | w
  all_goals exact field_wspan_disj_tail hB hE h0lt hj h0ne hkj hnd0 hndj hSz0 (by decide) hx w

theorem op3_createProp_preserves_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hOk : handleCreateProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x →
      sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := by
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCreateProposal checkRec checkSized AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hreq_3 hreq_4 hframe
  have ha1 : prop = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_8
  have h0ne : 0 ≠ j := by
    intro hEq
    subst hEq
    have hMag := (escrow_slot_magic hB hE hj hkj hndj).2.1
    have hRlm : (serializeTx c metas sg ix cfg.govProg).readU32
        (AccountView.dataPtr (slotOf c metas sg 0)) = GOV_REALM_MAGIC := by
      simpa [u64_add_0] using hreq_4
    have hBad : GOV_ESCROW_MAGIC = GOV_REALM_MAGIC := hMag.symm.trans hRlm
    cases hBad
  have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88 := hkj.symm ▸ hE.size
  have h1ne : 1 ≠ j := by
    intro hEq
    subst hEq
    have h144 : GovProposal.size.toNat = 144 := rfl
    omega
  refine escrow_slot_tail_eq_of_frame hB hE hj hndj hframe fun x hx hW => ?_
  rcases hW with ((((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w)
  · exact field_wspan_disj_tail hB hE h0lt hj h0ne hkj hnd0 hndj hSz0 (by decide) hx w
  all_goals exact field_wspan_disj_tail hB hE h1lt hj h1ne hkj hnd1 hndj hSz1 (by decide) hx w

theorem op5_finalize_preserves_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hOk : handleFinalizeProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x →
      sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := by
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleFinalizeProposal finalizeEndSlot checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  have h0lt : 0 < metas.length := by omega
  rw [ha0] at hreq_1 hreq_3 hframe
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88 := hkj.symm ▸ hE.size
  have h0ne : 0 ≠ j := by
    intro hEq
    subst hEq
    have h144 : GovProposal.size.toNat = 144 := rfl
    omega
  refine escrow_slot_tail_eq_of_frame hB hE hj hndj hframe fun x hx hW => ?_
  exact field_wspan_disj_tail hB hE h0lt hj h0ne hkj hnd0 hndj hSz0 (by decide) hx hW

theorem op10_veto_preserves_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hOk : handleVetoProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x →
      sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := by
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleVetoProposal finalizeEndSlot checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hreq_3 hframe
  have ha1 : origProp = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_7
  have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88 := hkj.symm ▸ hE.size
  have h144 : GovProposal.size.toNat = 144 := rfl
  have h0ne : 0 ≠ j := by
    intro hEq
    subst hEq
    omega
  have h1ne : 1 ≠ j := by
    intro hEq
    subst hEq
    omega
  refine escrow_slot_tail_eq_of_frame hB hE hj hndj hframe fun x hx hW => ?_
  rcases hW with w0 | w1
  · exact field_wspan_disj_tail hB hE h0lt hj h0ne hkj hnd0 hndj hSz0 (by decide) hx w0
  · exact field_wspan_disj_tail hB hE h1lt hj h1ne hkj hnd1 hndj hSz1 (by decide) hx w1

end Percolator.Verify.TypedGovOpTailA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovOpTailA."
