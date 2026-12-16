import Percolator.Verify.AbstractGovPropAuthClose

/-! # Governance Proposal Authorization Steps for Ops `8` and `9` (`CloseVoteRecord`, `CloseProposal`) -/

namespace Percolator.Verify.AbstractGovPropAuthCloseB

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovDrainFrame
open Percolator.Verify.TypedGovSlotFrame Percolator.Verify.AbstractGovVaultStepA1
open Percolator.Verify.AbstractGovToIncDefs Percolator.Verify.AbstractGovPropAuthBase
open Percolator.Verify.AbstractGovPropAuthClose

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
        .ok (n, a0, ixS, pidPtr) (serializeTx c metas sg ix cfg.govProg) → n ≥ 4 →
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
    have ⟨h0lt, h1lt, h2lt, h3lt⟩ :
        0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length :=
      ⟨by omega, by omega, by omega, by omega⟩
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
    have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
    have hMidLen := (read_slot_owner_len_of_data_frame hB h0lt hnd0 hFrP fun x _ _ hW => by
      have hIn := field_wspan_in_data hHi0 (by decide) hW
      unfold inSpan at hIn
      rw [hPD0] at hIn
      omega).2.trans (congrArg UInt64.ofNat hSz0)
    have hFinish : ∀ d (hd : d < metas.length),
        drainClosedAccount (slotOf c metas sg 0) (slotOf c metas sg d) sPre = .ok () sPost →
        PropAuthInv cfg c0 (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) :=
      fun d hd hDr => drain_non144_propAuth hInv hB h0lt hd hnd0 hFrP hSpP hSz0 (by decide)
        (fun j hj hndj h0j x hx hW => field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj h0j
          hnd0 hndj hSz0 (by decide) hx hW) (hDmk d hd) hDr hMidLen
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

theorem op9_prop_auth_step {cfg : GovRealmCfg} {c0 c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hInv : PropAuthInv cfg c0 c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleCloseProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    PropAuthInv cfg c0 (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) := by
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCloseProposal checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  have ⟨h0lt, h1lt, h2lt⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length :=
    ⟨by omega, by omega, by omega⟩
  rw [ha0] at hcursor hreq_1 hreq_3 hreq_10 hOk
  have ha1 : realm = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : dest = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hS1Abv : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      s₁.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := fun x hx =>
    hframe.mem x fun hBad => hBad.elim (by
      have hSp : (serializeTx c metas sg ix cfg.govProg).stackSp = STACK_MEM_HI := rfl
      rw [hSp]
      omega) False.elim
  have hSp1 : s₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hstack.2
    omega
  have hDmk2 : s₁.mem (slotOf c metas sg 2) =
      (serializeTx c metas sg ix cfg.govProg).mem (slotOf c metas sg 2) := by
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.govProg hB
    have h2le : 2 ≤ (txAccSpecs c metas sg).length := by
      rw [txAccSpecs_length]
      omega
    have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := by
      rw [hv.accPtr_toNat h2le]
      omega
    exact hS1Abv _ (by omega)
  have hnd2 := drainClosed_nonDup_dest (pid := cfg.govProg) hB h2lt hDmk2 hOk
  have hSameOf : ∀ k, (metas[0]'h0lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h0k =>
    commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj x hx => by
      have hInfoJ := serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj
      exact (drainClosed_preserves_slotBody (pid := cfg.govProg) hB h0lt h2lt hj hnd0 hnd2 hndj
        (fun e => h0k (e ▸ hkj)) hSp1 hOk x (hkj ▸ hx)).trans
        (hS1Abv x (slotBody_ge_stackHi hInfoJ.1 (hkj ▸ hx)))
  have hPreProp := govProp_pre_read_from_slot (pid := cfg.govProg) hB h0lt hnd0 hSz0
  refine ⟨fun k hL hNV => ?_, fun k hL hNV hP2 => ?_⟩
  · by_cases h0k : (metas[0]'h0lt).key = k
    · subst h0k
      rcases commitTx_accts_cases c metas sg sPost (metas[0]'h0lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · have hEq' : ((commitTx c metas sg sPost).acctOrEmpty (metas[0]'h0lt).key).owner =
            (c.acctOrEmpty (metas[0]'h0lt).key).owner ∧
            ((commitTx c metas sg sPost).acctOrEmpty (metas[0]'h0lt).key).data =
            (c.acctOrEmpty (metas[0]'h0lt).key).data := by
          simp only [Chain.acctOrEmpty, hEq, and_self]
        have hL0 := govPropLive_of_owner_data hL hEq'.1.symm hEq'.2.symm
        have hR : propRecord (commitTx c metas sg sPost) (metas[0]'h0lt).key =
            propRecord c (metas[0]'h0lt).key := by
          unfold propRecord
          rw [hEq'.2]
        rw [hR] at hNV ⊢
        exact hInv _ hL0 hNV
      · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
        subst hj0
        have hDrS := drainClosed_self_dead (pid := cfg.govProg) hB h0lt h2lt hnd0 hSp1 hDmk2 hOk
        have hM := hL.magic
        unfold propRecord Chain.acctOrEmpty at hM
        rw [hSlot] at hM
        have hB4 : ∀ i : Nat, i < 4 → byteArrayRead (readChainAcctFromSlot sPost (metas[0]'h0lt).key
            (slotOf c metas sg 0)
            (((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isExecutable != 0)).data i =
            sPost.mem (AccountView.dataPtr (slotOf c metas sg 0) + UInt64.ofNat i) := fun i hi =>
          readChainAcctFromSlot_byte sPost _ _ _ i (by
            have hSz := hL.size
            unfold Chain.acctOrEmpty at hSz
            rw [hSlot] at hSz
            dsimp only at hSz
            rw [readChainAcctFromSlot_size] at hSz
            dsimp only [slotOf]
            omega)
        have hMagDead : byteArrayReadU32 (readChainAcctFromSlot sPost (metas[0]'h0lt).key
            (slotOf c metas sg 0)
            (((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isExecutable != 0)).data 0 =
            DEAD_MAGIC := by
          unfold byteArrayReadU32
          rw [hB4 0 (by decide), hB4 1 (by decide), hB4 2 (by decide), hB4 3 (by decide)]
          simpa [SvmState.readU32, u64_add_0] using hDrS.2
        have hEq0 : (GovProposal.readBytes (readChainAcctFromSlot sPost (metas[0]'h0lt).key
            (slotOf c metas sg 0)
            (((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isExecutable !=
              0)).data).magic = DEAD_MAGIC := hMagDead
        rw [hEq0] at hM
        cases hM
    · have hEq := hSameOf k h0k
      have hL0 := govPropLive_of_owner_data hL hEq.1.symm hEq.2.symm
      have hR : propRecord (commitTx c metas sg sPost) k = propRecord c k := by
        unfold propRecord
        rw [hEq.2]
      rw [hR] at hNV ⊢
      exact hInv k hL0 hNV
  · by_cases h0k : (metas[0]'h0lt).key = k
    · subst h0k
      have hCond : (propRecord c (metas[0]'h0lt).key).passed = 0 ∨
          (propRecord c (metas[0]'h0lt).key).actionKind = 3 := by
        rw [← hPreProp]
        simpa [GovProposal.read, Bool.or_eq_true, beq_iff_eq] using hreq_10
      rcases hCond with hP0 | hK3
      · rw [hP2] at hP0
        cases hP0
      · exact absurd hK3 hNV
    · have hEq := hSameOf k h0k
      exact vetoTerminal_of_owner_data hL hP2 hEq.1 hEq.2

end Percolator.Verify.AbstractGovPropAuthCloseB

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovPropAuthCloseB."
