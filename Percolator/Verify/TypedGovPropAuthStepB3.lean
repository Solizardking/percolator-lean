import Percolator.Verify.TypedGovPropAuthStepA

/-! # Governance Proposal Authorization Steps for Ops `5` and `10` (`FinalizeProposal`, `VetoProposal`) -/

namespace Percolator.Verify.TypedGovPropAuthStepB3

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovVaultStepA1 Percolator.Verify.TypedGovPropAuthStepA

theorem op5_prop_auth_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hInv : PropAuthInv cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleFinalizeProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    PropAuthInv cfg (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) := by
  have hOkOrig := hOk
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨_, _, p', _, _, r', m', hp', hc1', hc2', hFin⟩ :=
    gov_finalize_requires_strict_majority_and_window ACC_MEM_LO _ sPost hLo hHi hOkOrig
  unfold handleFinalizeProposal finalizeEndSlot checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  cases hp'.symm.trans hparse
  cases hc1'.symm.trans hcursor
  cases hc2'.symm.trans hcursor_1
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  have h0lt : 0 < metas.length := by omega
  rw [ha0] at hreq_1 hreq_3 hframe hFin
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
  have hHi0 : (slotOf c metas sg 0).toNat + 88 + GovProposal.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
  have hSameOf : ∀ k, (metas[0]'h0lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h0k =>
    commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj =>
      hkj ▸ slotBody_eq_of_frame hB hj hndj hframe fun x hx hW =>
        field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj (fun e => h0k (e ▸ hkj))
          hnd0 hndj hSz0 (by decide) hx hW
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
  have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
  have h144 : GovProposal.size.toNat = 144 := rfl
  have hSP0 : SpanValid (AccountView.dataPtr (slotOf c metas sg 0)) GovProposal.size := ⟨by omega, by omega⟩
  have hPre0 := govProp_pre_read_from_slot (pid := cfg.govProg) hB h0lt hnd0 hSz0
  rcases hFin with ⟨-, -, -, hWin, hActNV, hPreP0, hMaj, hMajH, hPostFn⟩
  have hPost0 := (hPostFn hSP0).1
  have hHdr0 := read_slot_owner_len_of_data_frame hB h0lt hnd0 hframe fun x hx1 hx2 hW => by
    have hIn := field_wspan_in_data hHi0 (by decide) hW
    unfold inSpan at hIn
    rw [hPD0] at hIn
    omega
  have hLen0P : sPost.readU64 (slotOf c metas sg 0 + ABI.accDataLenOffset) = 144 :=
    hHdr0.2.trans (congrArg UInt64.ofNat hSz0)
  refine ⟨fun k hL hNV => ?_, fun k hL _ hP2 => ?_⟩
  · by_cases h0k : (metas[0]'h0lt).key = k
    · subst h0k
      rcases commitTx_accts_cases c metas sg sPost (metas[0]'h0lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · left
        have hPre : propRecord (commitTx c metas sg sPost) (metas[0]'h0lt).key = propRecord c (metas[0]'h0lt).key := by
          unfold propRecord Chain.acctOrEmpty
          rw [hEq]
        rw [hPre, ← hPre0]
        exact hPreP0
      · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
        subst hj0
        have hRec : propRecord (commitTx c metas sg sPost) (metas[0]'h0lt).key =
            { propRecord c (metas[0]'h0lt).key with passed := 1 } := by
          unfold propRecord Chain.acctOrEmpty
          rw [hSlot, govProp_read_from_slot (pid := cfg.govProg) hB h0lt hnd0 _ hLen0P, hPost0, hPre0]
          rfl
        right
        left
        refine ⟨by rw [hRec], ?_⟩
        have hPayEq : propPayload (propRecord (commitTx c metas sg sPost) (metas[0]'h0lt).key) =
            propPayload (propRecord c (metas[0]'h0lt).key) := by
          unfold propPayload
          rw [hRec]
        rw [hPayEq, ← hPre0]
        exact PropFinalizeWitness.mk (serializeTx c metas sg ix cfg.govProg).slot.toNat
          (GovRealm.read (serializeTx c metas sg ix cfg.govProg) (AccountView.dataPtr r')).votingPeriodSlots.toNat
          ((serializeTx c metas sg ix cfg.govProg).readU64 (AccountView.dataPtr m' + 36)).toNat
          (GovProposal.read (serializeTx c metas sg ix cfg.govProg)
            (AccountView.dataPtr (slotOf c metas sg 0))).yesVotes.toNat
          hActNV hWin hMaj hMajH
    · have hEq := hSameOf k h0k
      have hL0 := govPropLive_of_owner_data hL hEq.1.symm hEq.2.symm
      have hR : propRecord (commitTx c metas sg sPost) k = propRecord c k := by
        unfold propRecord
        rw [hEq.2]
      rw [hR] at hNV ⊢
      exact hInv k hL0 hNV
  · by_cases h0k : (metas[0]'h0lt).key = k
    · subst h0k
      rw [← hPre0] at hP2
      rw [hPreP0] at hP2
      cases hP2
    · have hEq := hSameOf k h0k
      exact vetoTerminal_of_owner_data hL hP2 hEq.1 hEq.2

theorem op10_prop_auth_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hInv : PropAuthInv cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleVetoProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    PropAuthInv cfg (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) := by
  have hOkOrig := hOk
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨_, _, vp', _, _, op', r', m', hp', hc1', hc2', hc3', hVet⟩ :=
    gov_veto_requires_strict_veto_majority_and_window ACC_MEM_LO _ sPost hLo hHi hOkOrig
  unfold handleVetoProposal finalizeEndSlot checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  cases hp'.symm.trans hparse
  cases hc1'.symm.trans hcursor
  cases hc2'.symm.trans hcursor_1
  cases hc3'.symm.trans hcursor_2
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hreq_3 hframe hVet
  have ha1 : op' = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_7
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
  have hHi0 : (slotOf c metas sg 0).toNat + 88 + GovProposal.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + GovProposal.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz1 ▸ hInfo1.2.1
  have hD01 := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h0lt h1lt (by decide) hnd0 hnd1
  rw [hSz0, hSz1] at hD01
  have hSameOf : ∀ k, (metas[0]'h0lt).key ≠ k → (metas[1]'h1lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h0 h1 =>
    commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj =>
      hkj ▸ slotBody_eq_of_frame hB hj hndj hframe fun x hx hW => by
        rcases hW with w0 | w1
        · exact field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj (fun e => h0 (e ▸ hkj))
            hnd0 hndj hSz0 (by decide) hx w0
        · exact field_wspan_disj_slotBody (pid := cfg.govProg) hB h1lt hj (fun e => h1 (e ▸ hkj))
            hnd1 hndj hSz1 (by decide) hx w1
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
  have hLo1 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 1).toNat := hInfo1.1
  have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
  have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
  dsimp only [slotOf] at hPD0 hPD1 hHi0 hHi1 hLo0 hLo1
  have h144 : GovProposal.size.toNat = 144 := rfl
  have hDisj01 : spansDisjoint (AccountView.dataPtr (slotOf c metas sg 0)) GovProposal.size
      (AccountView.dataPtr (slotOf c metas sg 1)) GovProposal.size := by
    dsimp only [slotOf]
    unfold spansDisjoint
    rcases hD01 with h | h
    · left
      omega
    · right
      omega
  rcases hVet with ⟨-, -, -, -, hVpKind, -, -, -, hOpP1, -, -, -, -, -, hPostFn⟩
  have hSP0 : SpanValid (AccountView.dataPtr (slotOf c metas sg 0)) GovProposal.size := by
    dsimp only [slotOf]
    exact ⟨by omega, by omega⟩
  have hSP1 : SpanValid (AccountView.dataPtr (slotOf c metas sg 1)) GovProposal.size := by
    dsimp only [slotOf]
    exact ⟨by omega, by omega⟩
  have hPosts := hPostFn hSP0 hSP1 hDisj01
  have hPre0 := govProp_pre_read_from_slot (pid := cfg.govProg) hB h0lt hnd0 hSz0
  have hPre1 := govProp_pre_read_from_slot (pid := cfg.govProg) hB h1lt hnd1 hSz1
  have hHdr : ∀ m (hm : m < metas.length)
      (hndm : ((txAccSpecs c metas sg)[m]'((txAccSpecs_length c metas sg).symm ▸ hm)).isDup = false),
      (m = 0 ∨ m = 1) →
      sPost.readU64 (slotOf c metas sg m + ABI.accDataLenOffset) = 144 := fun m hm hndm hm01 => by
    have hHdrM := read_slot_owner_len_of_data_frame hB hm hndm hframe fun x hx1 hx2 hW => by
      dsimp only [slotOf] at hx1 hx2
      rcases hW with w0 | w1
      · have hIn := field_wspan_in_data hHi0 (by decide) w0
        unfold inSpan at hIn
        rw [hPD0] at hIn
        rcases hm01 with rfl | rfl
        · omega
        · rcases hD01 with hd | hd
          · omega
          · omega
      · have hIn := field_wspan_in_data hHi1 (by decide) w1
        unfold inSpan at hIn
        rw [hPD1] at hIn
        rcases hm01 with rfl | rfl
        · rcases hD01 with hd | hd
          · omega
          · omega
        · omega
    rcases hm01 with rfl | rfl
    · exact hHdrM.2.trans (congrArg UInt64.ofNat hSz0)
    · exact hHdrM.2.trans (congrArg UInt64.ofNat hSz1)
  refine ⟨fun k hL hNV => ?_, fun k hL hNV hP2 => ?_⟩
  · by_cases h0k : (metas[0]'h0lt).key = k
    · subst h0k
      rcases commitTx_accts_cases c metas sg sPost (metas[0]'h0lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · have hPre : propRecord (commitTx c metas sg sPost) (metas[0]'h0lt).key = propRecord c (metas[0]'h0lt).key := by
          unfold propRecord Chain.acctOrEmpty
          rw [hEq]
        rw [hPre, ← hPre0] at hNV
        exact absurd hVpKind hNV
      · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
        subst hj0
        unfold propRecord Chain.acctOrEmpty at hNV
        rw [hSlot, govProp_read_from_slot (pid := cfg.govProg) hB h0lt hnd0 _ (hHdr 0 h0lt hnd0 (Or.inl rfl)),
          hPosts.1] at hNV
        exact absurd hVpKind hNV
    by_cases h1k : (metas[1]'h1lt).key = k
    · subst h1k
      rcases commitTx_accts_cases c metas sg sPost (metas[1]'h1lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · have hEq' : ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).owner =
            (c.acctOrEmpty (metas[1]'h1lt).key).owner ∧
            ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data =
            (c.acctOrEmpty (metas[1]'h1lt).key).data := by
          simp only [Chain.acctOrEmpty, hEq, and_self]
        have hL0 := govPropLive_of_owner_data hL hEq'.1.symm hEq'.2.symm
        have hR : propRecord (commitTx c metas sg sPost) (metas[1]'h1lt).key = propRecord c (metas[1]'h1lt).key := by
          unfold propRecord
          rw [hEq'.2]
        rw [hR] at hNV ⊢
        exact hInv _ hL0 hNV
      · have hj1 : j = 1 := txAccSpecs_nonDup_unique c metas sg hj h1lt hndj hnd1 hkj
        subst hj1
        right
        right
        unfold propRecord Chain.acctOrEmpty
        rw [hSlot, govProp_read_from_slot (pid := cfg.govProg) hB h1lt hnd1 _ (hHdr 1 h1lt hnd1 (Or.inr rfl)),
          hPosts.2.1]
    · have hEq := hSameOf k h0k h1k
      have hL0 := govPropLive_of_owner_data hL hEq.1.symm hEq.2.symm
      have hR : propRecord (commitTx c metas sg sPost) k = propRecord c k := by
        unfold propRecord
        rw [hEq.2]
      rw [hR] at hNV ⊢
      exact hInv k hL0 hNV
  · by_cases h0k : (metas[0]'h0lt).key = k
    · subst h0k
      rw [← hPre0] at hNV
      exact absurd hVpKind hNV
    by_cases h1k : (metas[1]'h1lt).key = k
    · subst h1k
      rw [← hPre1] at hP2
      rw [hOpP1] at hP2
      cases hP2
    · have hEq := hSameOf k h0k h1k
      exact vetoTerminal_of_owner_data hL hP2 hEq.1 hEq.2

end Percolator.Verify.TypedGovPropAuthStepB3

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovPropAuthStepB3."
