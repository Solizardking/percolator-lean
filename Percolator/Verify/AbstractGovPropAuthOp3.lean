import Percolator.Verify.AbstractGovPropAuthBase

/-! # Governance Proposal Authorization Step for Op `3` (`CreateProposal`) -/

namespace Percolator.Verify.AbstractGovPropAuthOp3

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.AbstractGovVaultStepA1
open Percolator.Verify.AbstractGovToIncDefs Percolator.Verify.AbstractGovPropAuthBase

private def createPropPre (input : Ptr) :
    SolanaM (UInt64 × AccountView × LeanSVM.ByteSlice × Ptr × AccountView × UInt8 × UInt8 ×
      UInt64 × UInt64 × UInt64 × UInt64) := do
  let (n, realm, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 75) Err.invalidInstructionData
  let prop ← AccountView.nextCursor realm
  let mint ← AccountView.nextCursor prop
  checkRec realm progId GovRealm.size GOV_REALM_MAGIC
  checkSized prop progId GovProposal.size
  SolanaM.require (← AccountView.isSigner prop) Err.missingRequiredSignature
  AccountView.requireNonDup mint GErr.aliased
  SolanaM.require (← AccountView.isWritable realm) Err.invalidAccountData
  let rData := AccountView.dataPtr realm
  let pData := AccountView.dataPtr prop
  SolanaM.require ((← GovProposal.get_magic pData) == 0) Err.accountAlreadyInitialized
  GovRealm.require_mint rData (AccountView.keyPtr mint) GErr.mintMismatch
  SolanaM.require ((← AccountView.dataLen mint) >= 82) GErr.mintMismatch
  let liveSupply ← loadU64 (AccountView.dataPtr mint) 36
  SolanaM.require (liveSupply > 0) GErr.badParams
  let proposalId ← GovRealm.get_nextProposalId rData
  let period ← GovRealm.get_votingPeriodSlots rData
  let actionKind ← loadU8 ix.ptr 1
  let targetKind ← loadU8 ix.ptr 2
  let newValue ← loadU64 ix.ptr 3
  let nowSlot ← getClockSlot
  let endSlot ← checkedAdd64 nowSlot period
  let nextId ← checkedAdd64 proposalId 1
  GovRealm.set_nextProposalId rData nextId
  GovProposal.set_magic pData GOV_PROP_MAGIC
  GovProposal.set_passed pData 0
  return (n, realm, ix, progId, prop, actionKind, targetKind, proposalId, newValue, endSlot, liveSupply)

private def createPropTail (realm prop : AccountView) (ixPtr : Ptr) (actionKind targetKind : UInt8)
    (proposalId newValue endSlot liveSupply : UInt64) : SolanaM Unit := do
  let pData := AccountView.dataPtr prop
  GovProposal.set_actionKind pData actionKind
  GovProposal.set_targetKind pData targetKind
  GovProposal.copy_realm pData (AccountView.keyPtr realm)
  GovProposal.set_proposalId pData proposalId
  GovProposal.copy_targetKey pData (ixPtr + 11)
  GovProposal.copy_receiptProgram pData (ixPtr + 43)
  GovProposal.set_newValue pData newValue
  GovProposal.set_votingEndSlot pData endSlot
  GovProposal.set_snapshotSupply pData liveSupply
  GovProposal.set_yesVotes pData 0

private theorem handleCreateProposal_eq_split (input : Ptr) :
    handleCreateProposal input = (createPropPre input >>= fun t =>
      createPropTail t.2.1 t.2.2.2.2.1 t.2.2.1.ptr t.2.2.2.2.2.1 t.2.2.2.2.2.2.1
        t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2) := by
  funext s
  unfold handleCreateProposal createPropPre createPropTail
  simp only [bind_assoc, pure_bind]

private theorem createProp_post_passed_zero {input : Ptr} {s s' : SvmState}
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCreateProposal input s = .ok () s') :
    ∃ n realm ix progId prop, Input.parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      AccountView.nextCursor realm s = .ok prop s ∧
      (GovProposal.read s (AccountView.dataPtr prop)).magic = 0 ∧
      (SpanValid (AccountView.dataPtr prop) GovProposal.size →
        (GovProposal.read s' (AccountView.dataPtr prop)).passed = 0) := by
  rw [handleCreateProposal_eq_split] at h
  obtain ⟨t, sP, hPre, hTail⟩ := (bind_ok_iff ..).mp h
  unfold createPropPre checkRec checkSized at hPre
  simp only [bind_assoc] at hPre
  svm_symexec hPre
  cases hret
  have hP0 : sP.mem (AccountView.dataPtr prop + GovProposal.passedOff) = 0 := by
    rw [hs₄]
    exact mem_writeU8_same ..
  have hSpP : sP.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hstack.2
    omega
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, hparse, hcursor, hreq_9, fun hSP => ?_⟩
  clear hframe
  dsimp only at hTail
  unfold createPropTail at hTail
  svm_symexec hTail
  have h144 : GovProposal.size.toNat = 144 := rfl
  have h4 : GovProposal.passedOff.toNat = 4 := rfl
  have hNW := hSP.2
  have hLoP := hSP.1
  have hP4 : (AccountView.dataPtr prop + GovProposal.passedOff).toNat =
      (AccountView.dataPtr prop).toNat + 4 := u64_add_toNat_noWrap (by omega)
  have hDisjOff : ∀ (off : UInt64) (len : Nat), 5 ≤ off.toNat → off.toNat + len ≤ 144 →
      ¬ SymExec.WSpan (AccountView.dataPtr prop + off) len (AccountView.dataPtr prop + GovProposal.passedOff) := by
    intro off len ho1 ho2 w
    unfold SymExec.WSpan at w
    have hO : (AccountView.dataPtr prop + off).toNat = (AccountView.dataPtr prop).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    rw [hP4, hO] at w
    omega
  have hEq : s'.mem (AccountView.dataPtr prop + GovProposal.passedOff) =
      sP.mem (AccountView.dataPtr prop + GovProposal.passedOff) := by
    refine hframe.mem _ fun hBad => hBad.elim (by omega) fun hW => ?_
    rcases hW with ((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w
    all_goals exact hDisjOff _ _ (by decide) (by decide) w
  exact hEq.trans hP0

theorem op3_prop_auth_step {cfg : GovRealmCfg} {c0 c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hInv : PropAuthInv cfg c0 c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleCreateProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    PropAuthInv cfg c0 (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) := by
  have hOkOrig := hOk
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
  rw [ha0] at hcursor hreq_1 hreq_3 hframe
  have ha1 : prop = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_8
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
  have hHi0 : (slotOf c metas sg 0).toNat + 88 + GovRealm.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + GovProposal.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz1 ▸ hInfo1.2.1
  have hBodyNe : ∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      0 ≠ j → 1 ≠ j →
      ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := fun j hj hndj h0j h1j =>
    slotBody_eq_of_frame hB hj hndj hframe fun x hx hW => by
      rcases hW with ((((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w)
      · exact field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj h0j hnd0 hndj hSz0 (by decide) hx w
      all_goals exact (field_wspan_disj_slotBody (pid := cfg.govProg) hB h1lt hj h1j hnd1 hndj hSz1
        (by decide) hx w)
  have hSameOf : ∀ k, (metas[0]'h0lt).key ≠ k → (metas[1]'h1lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h0 h1 =>
    commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj =>
      hkj ▸ hBodyNe j hj hndj (fun e => by
        subst e
        exact h0 hkj) (fun e => by
        subst e
        exact h1 hkj)
  have hD01 := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h0lt h1lt (by decide) hnd0 hnd1
  rw [hSz0, hSz1] at hD01
  have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
  have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
  dsimp only [slotOf] at hPD0 hPD1 hHi0 hHi1
  have hLen0 : ((commitTx c metas sg sPost).acctOrEmpty (metas[0]'h0lt).key).data.size = 88 := by
    have hHdr := read_slot_owner_len_of_data_frame hB h0lt hnd0 hframe fun x hx1 hx2 hW => by
      dsimp only [slotOf] at hx1 hx2
      rcases hW with ((((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w)
      · have hIn := field_wspan_in_data hHi0 (by decide) w
        unfold inSpan at hIn
        rw [hPD0] at hIn
        omega
      all_goals
        have hIn := field_wspan_in_data hHi1 (by decide) w
        unfold inSpan at hIn
        rw [hPD1] at hIn
        have h144 : GovProposal.size.toNat = 144 := rfl
        rcases hD01 with hd | hd
        all_goals omega
    rcases commitTx_accts_cases c metas sg sPost (metas[0]'h0lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · unfold Chain.acctOrEmpty
      rw [hEq]
      exact hSz0
    · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
      subst hj0
      unfold Chain.acctOrEmpty
      rw [hSlot, readChainAcctFromSlot_size, hHdr.2.trans (congrArg UInt64.ofNat hSz0)]
      decide
  obtain ⟨_, r', _, _, p', hp', hc', hPreMag, hPostPassed⟩ := createProp_post_passed_zero hLo hHi hOkOrig
  have hEq0 := hp'.symm.trans hparse
  injection hEq0 with hTup _
  have hrEq : r' = v.2.1 := congrArg (fun x => x.2.1) hTup
  subst hrEq
  rw [ha0] at hc'
  cases hc'.symm.trans hcursor
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLo1 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 1).toNat := hInfo1.1
  have hSP1 : SpanValid (AccountView.dataPtr (slotOf c metas sg 1)) GovProposal.size := by
    have h144 : GovProposal.size.toNat = 144 := rfl
    dsimp only [slotOf] at hLo1 ⊢
    exact ⟨by omega, by omega⟩
  have hP0 := hPostPassed hSP1
  have hPreProp := govProp_pre_read_from_slot (pid := cfg.govProg) hB h1lt hnd1 hSz1
  have hPreMag1 : (propRecord c (metas[1]'h1lt).key).magic = 0 := hPreProp ▸ hPreMag
  have hLen1P : sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset) = 144 := by
    have hHdr := read_slot_owner_len_of_data_frame hB h1lt hnd1 hframe fun x hx1 hx2 hW => by
      dsimp only [slotOf] at hx1 hx2
      rcases hW with ((((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w)
      · have hIn := field_wspan_in_data hHi0 (by decide) w
        unfold inSpan at hIn
        rw [hPD0] at hIn
        have h88 : GovRealm.size.toNat = 88 := rfl
        rcases hD01 with hd | hd
        all_goals omega
      all_goals
        have hIn := field_wspan_in_data hHi1 (by decide) w
        unfold inSpan at hIn
        rw [hPD1] at hIn
        omega
    exact hHdr.2.trans (congrArg UInt64.ofNat hSz1)
  refine ⟨fun k hL hNV => ?_, fun k hL _ hP2 => ?_⟩
  · by_cases h0k : (metas[0]'h0lt).key = k
    · subst h0k
      have h144 := hL.size
      omega
    by_cases h1k : (metas[1]'h1lt).key = k
    · subst h1k
      rcases commitTx_accts_cases c metas sg sPost (metas[1]'h1lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · have hM := hL.magic
        unfold propRecord Chain.acctOrEmpty at hM
        rw [hEq] at hM
        have hPreM : (propRecord c (metas[1]'h1lt).key).magic = GOV_PROP_MAGIC := hM
        rw [hPreMag1] at hPreM
        cases hPreM
      · have hj1 : j = 1 := txAccSpecs_nonDup_unique c metas sg hj h1lt hndj hnd1 hkj
        subst hj1
        left
        unfold propRecord Chain.acctOrEmpty
        rw [hSlot, govProp_read_from_slot (pid := cfg.govProg) hB h1lt hnd1 _ hLen1P]
        exact hP0
    · have hEq := hSameOf k h0k h1k
      have hL0 := govPropLive_of_owner_data hL hEq.1.symm hEq.2.symm
      have hR : propRecord (commitTx c metas sg sPost) k = propRecord c k := by
        unfold propRecord
        rw [hEq.2]
      rw [hR] at hNV ⊢
      exact hInv k hL0 hNV
  · by_cases h0k : (metas[0]'h0lt).key = k
    · subst h0k
      have h144 := hL.size
      have h88 : GovRealm.size.toNat = 88 := rfl
      omega
    by_cases h1k : (metas[1]'h1lt).key = k
    · subst h1k
      have hM := hL.magic
      rw [hPreMag1] at hM
      cases hM
    · have hEq := hSameOf k h0k h1k
      exact vetoTerminal_of_owner_data hL hP2 hEq.1 hEq.2

end Percolator.Verify.AbstractGovPropAuthOp3

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovPropAuthOp3."
