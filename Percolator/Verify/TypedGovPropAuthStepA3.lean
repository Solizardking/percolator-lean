import Percolator.Verify.TypedGovPropAuthStepA

/-! # Governance Proposal Authorization Steps for Ops `6` and `9` (`AllocVoteRecord`, `CloseProposal`) -/

namespace Percolator.Verify.TypedGovPropAuthStepA3

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovDrainFrame
open Percolator.Verify.TypedGovSlotFrame Percolator.Verify.TypedGovAllocAllFrame
open Percolator.Verify.TypedGovVaultStepA1 Percolator.Verify.TypedGovPropAuthStepA

theorem op6_prop_auth_step {cfg : GovRealmCfg} {c0 c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hInv : PropAuthInv cfg c0 c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleAllocVoteRecord ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    PropAuthInv cfg c0 (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) := by
  unfold handleAllocVoteRecord at hOk
  obtain ⟨⟨payer, voteRec, sysProg, progId, lamports, buf⟩, mid, hPref, hTail⟩ := (bind_ok_iff ..).mp hOk
  have hPrefOrig := hPref
  have hMidHand : mid.cpiHandler = defaultCpiHandler :=
    cpiHandlerFree_preserves_cpiHandler
      (TypedGovCpiDisjoint.gov_dispatch_cpi_exhaustive ACC_MEM_LO).2.2.2.2.2.2.2.2.2.2.1 hPrefOrig
  have hLo : 616 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 616 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold allocVotePrefix allocPrefix AccountView.requireNonDup at hPref
  simp only [bind_assoc] at hPref
  svm_symexec hPref
  cases hret
  obtain ⟨hn, ha0, -, hPid⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hTail
  have ha1 : voteRec = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : sysProg = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_2
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_3
  have hMidAbv : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      mid.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := fun x hx =>
    hframe.mem x fun hBad => hBad.elim (by
      have hSp : (serializeTx c metas sg ix cfg.govProg).stackSp = STACK_MEM_HI := rfl
      rw [hSp]
      omega) False.elim
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.govProg hB h2lt hnd2
  have hMidSys : accKey mid (slotOf c metas sg 2) = systemProgId := by
    have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := hInfo2.1
    have hHi2 : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hK8 : (AccountView.keyPtr (slotOf c metas sg 2)).toNat = (slotOf c metas sg 2).toNat + 8 := by
      have : ABI.accKeyOffset.toNat = 8 := rfl
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), this]
    have hEq := slot_pubkey_eq_of_mem_agree (s1 := mid) (s2 := serializeTx c metas sg ix cfg.govProg)
      (p := AccountView.keyPtr (slotOf c metas sg 2)) (by omega) fun x h1 h2 => hMidAbv x (by omega)
    exact hEq.trans hsysProg
  obtain ⟨hProgLo, hProgNW, hProgDisj⟩ := parseIxOnly_progId_disj hB hparse
  have hProgVal : readPubkey mid v.2.2.snd = cfg.govProg :=
    (slot_pubkey_eq_of_mem_agree (p := v.2.2.snd) (Nat.le_of_lt hProgNW)
      fun x h1 h2 => hMidAbv x (Nat.le_trans hProgLo h1)).trans hPid
  have hAll := fun j (hj : j < metas.length) hndj =>
    allocTail_slotBody_or_zero (pid := cfg.govProg) hB hWf.govNeSys (by decide) hj hndj hLen3 hnd0 hnd1 hnd2
      hMidAbv hMidHand (by
        have := hstack.1
        omega) (by
        have := hstack.2
        omega) hMidSys hProgLo hProgNW hProgVal
      (fun x h1 h2 => hProgDisj 0 h0lt hnd0 x h1 h2)
      (fun x h1 h2 => hProgDisj 1 h1lt hnd1 x h1 h2) hTail
  have hSz1 : (c.acctOrEmpty (metas[1]'h1lt).key).data.size = 0 := (hAll 1 h1lt hnd1).1
  have hSameOf : ∀ k, (metas[1]'h1lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h1k =>
    commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj =>
      hkj ▸ (hAll j hj hndj).2.1 (fun e => h1k (e ▸ hkj))
  refine ⟨fun k hL hNV => ?_, fun k hL _ hP2 => ?_⟩
  · by_cases h1k : (metas[1]'h1lt).key = k
    · subst h1k
      rcases commitTx_accts_cases c metas sg sPost (metas[1]'h1lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · have hPre : (c.acctOrEmpty (metas[1]'h1lt).key).data.size = 144 := by
          simpa [Chain.acctOrEmpty, hEq] using hL.size
        omega
      · have hj1 : j = 1 := txAccSpecs_nonDup_unique c metas sg hj h1lt hndj hnd1 hkj
        subst hj1
        have hZ := (hAll 1 h1lt hnd1).2.2
        have hDl : (sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset)).toNat = 144 := by
          have hS := hL.size
          unfold Chain.acctOrEmpty at hS
          rw [hSlot] at hS
          dsimp only at hS
          rw [readChainAcctFromSlot_size] at hS
          exact hS
        have hDlA : (sPost.readU64
            (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset)).toNat = 144 := hDl
        have hByte : ∀ b, b < 4 →
            byteArrayRead ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data b = 0 := fun b hb => by
          unfold Chain.acctOrEmpty
          rw [hSlot]
          dsimp only
          rw [readChainAcctFromSlot_byte sPost _ _ _ b (by omega)]
          exact hZ b hb (by omega)
        have hRd0 : byteArrayReadU32 ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data 0 = 0 := by
          unfold byteArrayReadU32
          rw [hByte 0 (by decide), hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
          rfl
        have hBad : GOV_PROP_MAGIC = 0 := hL.magic.symm.trans hRd0
        cases hBad
    · have hEq := hSameOf k h1k
      have hL0 := govPropLive_of_owner_data hL hEq.1.symm hEq.2.symm
      have hR : propRecord (commitTx c metas sg sPost) k = propRecord c k := by
        unfold propRecord
        rw [hEq.2]
      rw [hR] at hNV ⊢
      exact hInv k hL0 hNV
  · by_cases h1k : (metas[1]'h1lt).key = k
    · subst h1k
      have h144 := hL.size
      omega
    · have hEq := hSameOf k h1k
      exact vetoTerminal_of_owner_data hL hP2 hEq.1 hEq.2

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
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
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
        (fun e => h0k (e ▸ hkj)) hSp1 hOk x (hkj ▸ hx)).trans (hS1Abv x (slotBody_ge_stackHi hInfoJ.1 (hkj ▸ hx)))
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
        have hR : propRecord (commitTx c metas sg sPost) (metas[0]'h0lt).key = propRecord c (metas[0]'h0lt).key := by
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
            (((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isExecutable != 0)).data).magic =
            DEAD_MAGIC := hMagDead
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

end Percolator.Verify.TypedGovPropAuthStepA3

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovPropAuthStepA3."
