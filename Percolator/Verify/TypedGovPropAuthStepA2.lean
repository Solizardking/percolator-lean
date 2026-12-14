import Percolator.Verify.TypedGovPropAuthStepA

/-! # Governance Proposal Authorization Steps for Close Opcodes (`7, 8, 9`) -/

namespace Percolator.Verify.TypedGovPropAuthStepA2

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovDrainFrame
open Percolator.Verify.TypedGovSlotFrame Percolator.Verify.TypedGovVaultStepA1
open Percolator.Verify.TypedGovPropAuthStepA

theorem op7_prop_auth_step {cfg : GovRealmCfg} {c0 c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hInv : PropAuthInv cfg c0 c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleCloseVoteEscrow ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    PropAuthInv cfg c0 (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) := by
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCloseVoteEscrow checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hreq_3 hframe hOk
  have ha1 : owner = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : dest = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
  have hHi0 : (slotOf c metas sg 0).toNat + 88 + VoteEscrow.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
  have hSpPre : s₃.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hstack.2
    omega
  have hDmk : ∀ d, d < metas.length →
      s₃.mem (slotOf c metas sg d) = (serializeTx c metas sg ix cfg.govProg).mem (slotOf c metas sg d) := by
    intro d hd
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.govProg hB
    have hDle : d ≤ (txAccSpecs c metas sg).length := by
      rw [txAccSpecs_length]
      omega
    have hLoD : ACC_MEM_LO.toNat ≤ (slotOf c metas sg d).toNat := by
      rw [hv.accPtr_toNat hDle]
      omega
    refine hframe.mem _ fun hBad => hBad.elim (by omega) fun hW => ?_
    have hIn : inSpan (AccountView.dataPtr (slotOf c metas sg 0)) VoteEscrow.size (slotOf c metas sg d) := by
      rcases hW with w | w
      all_goals exact field_wspan_in_data hHi0 (by decide) w
    exact slot_marker_outside_data (pid := cfg.govProg) hB h0lt hd hnd0 hSz0 hIn
  have hFinish : ∀ d (hd : d < metas.length),
      drainClosedAccount (slotOf c metas sg 0) (slotOf c metas sg d) s₃ = .ok () sPost →
      PropAuthInv cfg c0 (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) := by
    intro d hd hDr
    have hndd := drainClosed_nonDup_dest (pid := cfg.govProg) hB hd (hDmk d hd) hDr
    refine propAuth_of_non144_only hInv fun k hk => ?_
    by_cases h0k : (metas[0]'h0lt).key = k
    · subst h0k
      rcases hk with hPre | hPost
      · have h88 : VoteEscrow.size.toNat = 88 := rfl
        omega
      · rcases commitTx_accts_cases c metas sg sPost (metas[0]'h0lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
        · have hPre : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 144 := by
            simpa [Chain.acctOrEmpty, hEq] using hPost
          have h88 : VoteEscrow.size.toNat = 88 := rfl
          omega
        · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
          subst hj0
          have hDrS := drainClosed_self_dead (pid := cfg.govProg) hB h0lt hd hnd0 hSpPre (hDmk d hd) hDr
          have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
          have hMidLen := read_slot_owner_len_of_data_frame hB h0lt hnd0 hframe fun x hx1 hx2 hW => by
            have hIn : inSpan (AccountView.dataPtr (slotOf c metas sg 0)) VoteEscrow.size x := by
              rcases hW with w | w
              all_goals exact field_wspan_in_data hHi0 (by decide) w
            unfold inSpan at hIn
            rw [hPD0] at hIn
            omega
          unfold Chain.acctOrEmpty at hPost
          rw [hSlot, readChainAcctFromSlot_size, hDrS.1.trans (hMidLen.2.trans (congrArg UInt64.ofNat hSz0))] at hPost
          have h88 : (UInt64.ofNat VoteEscrow.size.toNat).toNat = 88 := rfl
          omega
    · exact commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj x hx => by
        have h0j : 0 ≠ j := fun e => h0k (e ▸ hkj)
        have hMid := slotBody_eq_of_frame hB hj hndj hframe (fun y hy hW => by
          rcases hW with w | w
          all_goals exact field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj h0j hnd0 hndj hSz0 (by decide) hy w)
          x (hkj ▸ hx)
        exact (drainClosed_preserves_slotBody (pid := cfg.govProg) hB h0lt hd hj hnd0 hndd hndj h0j hSpPre
          hDr x (hkj ▸ hx)).trans hMid
  unfold resolveDrainDest at hOk
  simp only [bind_assoc] at hOk
  svm_symexec +split hOk
  · exact hFinish 2 h2lt hOk
  · exact hFinish 1 h1lt hOk

theorem op8_prop_auth_step {cfg : GovRealmCfg} {c0 c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hInv : PropAuthInv cfg c0 c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleCloseVoteRecord ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    PropAuthInv cfg c0 (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) := by
  have hLo : 145 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 145 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCloseVoteRecord checkRec checkPdaKey AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  have hClose : ∀ {sPre : SvmState} (n : UInt64) (a0 prop voter dest : AccountView)
      (ixS : LeanSVM.ByteSlice) (pidPtr : Ptr),
      Input.parseIxOnly ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) =
        .ok (n, a0, ixS, pidPtr) (serializeTx c metas sg ix cfg.govProg) →
      n ≥ 4 →
      AccountView.nextCursor a0 (serializeTx c metas sg ix cfg.govProg) =
        .ok prop (serializeTx c metas sg ix cfg.govProg) →
      AccountView.nextCursor prop (serializeTx c metas sg ix cfg.govProg) =
        .ok voter (serializeTx c metas sg ix cfg.govProg) →
      AccountView.nextCursor voter (serializeTx c metas sg ix cfg.govProg) =
        .ok dest (serializeTx c metas sg ix cfg.govProg) →
      (serializeTx c metas sg ix cfg.govProg).readU8 a0 = ABI.nonDupMarker →
      (serializeTx c metas sg ix cfg.govProg).readU64 (a0 + ABI.accDataLenOffset) = VoteRecord.size →
      sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      SymExec.SymFrame (SymExec.WSpan (AccountView.dataPtr a0 + VoteRecord.votedOff) 1)
        (serializeTx c metas sg ix cfg.govProg) sPre →
      (resolveDrainDest voter dest 2 GErr.aliased >>= fun target =>
        drainClosedAccount a0 target) sPre = .ok () sPost →
      PropAuthInv cfg c0 (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) := by
    intro sPre n a0 prop voter dest ixS pidPtr hp hn4 hc0 hc1 hc2 hmk0 hlen0 hSpP hFrP hRun
    obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hp
    subst ha0
    have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hn4 (by decide)
    have h0lt : 0 < metas.length := by omega
    have h1lt : 1 < metas.length := by omega
    have h2lt : 2 < metas.length := by omega
    have h3lt : 3 < metas.length := by omega
    have ha1 : prop = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hc0
    subst ha1
    have ha2 : voter = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hc1
    subst ha2
    have ha3 : dest = slotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hc2
    subst ha3
    have hnd0 := nonDup_of_mem_marker hB h0lt hmk0
    have hSz0 := slot_size_of_read hB h0lt hnd0 hlen0
    have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
    have hHi0 : (slotOf c metas sg 0).toNat + 88 + VoteRecord.size.toNat +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
    have hDmk : ∀ d, d < metas.length →
        sPre.mem (slotOf c metas sg d) = (serializeTx c metas sg ix cfg.govProg).mem (slotOf c metas sg d) := by
      intro d hd
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.govProg hB
      have hDle : d ≤ (txAccSpecs c metas sg).length := by
        rw [txAccSpecs_length]
        omega
      have hLoD : ACC_MEM_LO.toNat ≤ (slotOf c metas sg d).toNat := by
        rw [hv.accPtr_toNat hDle]
        omega
      refine hFrP.mem _ fun hBad => hBad.elim (by omega) fun hW => ?_
      exact slot_marker_outside_data (pid := cfg.govProg) hB h0lt hd hnd0 hSz0
        (field_wspan_in_data hHi0 (by decide) hW)
    have hFinish : ∀ d (hd : d < metas.length),
        drainClosedAccount (slotOf c metas sg 0) (slotOf c metas sg d) sPre = .ok () sPost →
        PropAuthInv cfg c0 (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) := by
      intro d hd hDr
      have hndd := drainClosed_nonDup_dest (pid := cfg.govProg) hB hd (hDmk d hd) hDr
      refine propAuth_of_non144_only hInv fun k hk => ?_
      by_cases h0k : (metas[0]'h0lt).key = k
      · subst h0k
        rcases hk with hPre | hPost
        · have h80 : VoteRecord.size.toNat = 80 := rfl
          omega
        · rcases commitTx_accts_cases c metas sg sPost (metas[0]'h0lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
          · have hPre : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 144 := by
              simpa [Chain.acctOrEmpty, hEq] using hPost
            have h80 : VoteRecord.size.toNat = 80 := rfl
            omega
          · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
            subst hj0
            have hDrS := drainClosed_self_dead (pid := cfg.govProg) hB h0lt hd hnd0 hSpP (hDmk d hd) hDr
            have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
            have hMidLen := read_slot_owner_len_of_data_frame hB h0lt hnd0 hFrP fun x hx1 hx2 hW => by
              have hIn := field_wspan_in_data hHi0 (by decide) hW
              unfold inSpan at hIn
              rw [hPD0] at hIn
              omega
            unfold Chain.acctOrEmpty at hPost
            rw [hSlot, readChainAcctFromSlot_size, hDrS.1.trans (hMidLen.2.trans (congrArg UInt64.ofNat hSz0))] at hPost
            have h80 : (UInt64.ofNat VoteRecord.size.toNat).toNat = 80 := rfl
            omega
      · exact commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj x hx => by
          have h0j : 0 ≠ j := fun e => h0k (e ▸ hkj)
          have hMid := slotBody_eq_of_frame hB hj hndj hFrP
            (fun y hy hW => field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj h0j hnd0 hndj
              hSz0 (by decide) hy hW)
            x (hkj ▸ hx)
          exact (drainClosed_preserves_slotBody (pid := cfg.govProg) hB h0lt hd hj hnd0 hndd hndj h0j hSpP
            hDr x (hkj ▸ hx)).trans hMid
    unfold resolveDrainDest at hRun
    simp only [bind_assoc] at hRun
    svm_symexec +split hRun
    · exact hFinish 3 h3lt hRun
    · exact hFinish 2 h2lt hRun
  svm_symexec +split hOk
  all_goals try exact hLo
  all_goals try exact hHi
  all_goals
    exact hClose _ _ _ _ _ _ _ hparse hreq hcursor hcursor_1 hcursor_2 hreq_1 hreq_3
      (by
        have := hstack.2
        omega) hframe hOk

end Percolator.Verify.TypedGovPropAuthStepA2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovPropAuthStepA2."
