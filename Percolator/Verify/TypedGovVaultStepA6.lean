import Percolator.Verify.TypedGovVaultStepA5

/-!
# Governance Vault, Realm, and Escrow-Ledger Preservation for Ops `8` and `9`

Proves that `CloseVoteRecord` (op 8) and `CloseProposal` (op 9) preserve `GovRealmLive cfg`,
`splTokenAmount c cfg.vaultKey`, and `liveEscrowAmt cfg c k` for every key `k : Pubkey`.
-/

namespace Percolator.Verify.TypedGovVaultStepA6

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovOpTailA Percolator.Verify.TypedGovDrainFrame
open Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovVaultStepA1

theorem op8_closeVoteRec_vault_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleCloseVoteRecord ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧
    splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
    ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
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
      readPubkey (serializeTx c metas sg ix cfg.govProg) (AccountView.ownerPtr a0) =
        readPubkey (serializeTx c metas sg ix cfg.govProg) pidPtr →
      (serializeTx c metas sg ix cfg.govProg).readU64 (a0 + ABI.accDataLenOffset) = VoteRecord.size →
      sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      SymExec.SymFrame (SymExec.WSpan (AccountView.dataPtr a0 + VoteRecord.votedOff) 1)
        (serializeTx c metas sg ix cfg.govProg) sPre →
      (resolveDrainDest voter dest 2 GErr.aliased >>= fun target =>
        drainClosedAccount a0 target) sPre = .ok () sPost →
      let c' := commitTx c metas sg sPost
      GovRealmLive cfg c' ∧
      splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
      ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
    intro sPre n a0 prop voter dest ixS pidPtr hp hn4 hc0 hc1 hc2 hmk0 hown0 hlen0 hSpP hFrP hRun
    obtain ⟨hn, ha0, -, hPid⟩ := parseIxOnly_slot0 hB hp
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
        let c' := commitTx c metas sg sPost
        GovRealmLive cfg c' ∧
        splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
        ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
      intro d hd hDr
      have hndd := drainClosed_nonDup_dest (pid := cfg.govProg) hB hd (hDmk d hd) hDr
      have hBodyNe : ∀ j (hj : j < metas.length),
          ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
          0 ≠ j →
          ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
            sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := fun j hj hndj h0j x hx => by
        have hMid := slotBody_eq_of_frame hB hj hndj hFrP
          (fun y hy hW => field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj h0j hnd0 hndj
            hSz0 (by decide) hy hW)
          x hx
        exact (drainClosed_preserves_slotBody (pid := cfg.govProg) hB h0lt hd hj hnd0 hndd hndj h0j hSpP
          hDr x hx).trans hMid
      have hSameOf : ∀ k, (metas[0]'h0lt).key ≠ k →
          ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
          ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h0k =>
        commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj =>
          hkj ▸ hBodyNe j hj hndj (fun e => h0k (e ▸ hkj))
      have hOwn0 : (c.acctOrEmpty (metas[0]'h0lt).key).owner = cfg.govProg :=
        hInfo0.2.2.2.2.1.symm.trans (hown0.trans hPid)
      have h0NeR : (metas[0]'h0lt).key ≠ cfg.realmKey := fun e => by
        have := e ▸ hSz0
        rw [hR.realmSize] at this
        cases this
      have hR' := hSameOf cfg.realmKey h0NeR
      have hM' := hSameOf cfg.mintKey (fun e => hWf.govNeSpl (hOwn0.symm.trans (e ▸ hR.mintOwner)))
      have hV' := hSameOf cfg.vaultKey (fun e => hWf.govNeSpl (hOwn0.symm.trans (e ▸ hR.vaultOwner)))
      refine ⟨govRealmLive_of_same_accts hR (commitTx_isSome_of_isSome _ _ _ _ _ hR.realmExists) hR'.1 hR'.2
          (commitTx_isSome_of_isSome _ _ _ _ _ hR.mintExists) hM'.1 hM'.2
          (commitTx_isSome_of_isSome _ _ _ _ _ hR.vaultExists) hV'.1 hV'.2,
        by
          unfold splTokenAmount
          rw [hV'.2], fun k => ?_⟩
      by_cases h0k : (metas[0]'h0lt).key = k
      · subst h0k
        have hPre0 : liveEscrowAmt cfg c (metas[0]'h0lt).key = 0 :=
          liveEscrowAmt_zero_of_size_ne (by
            rw [hSz0]
            decide)
        rw [hPre0]
        rcases commitTx_accts_cases c metas sg sPost (metas[0]'h0lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
        · simp only [liveEscrowAmt, Chain.acctOrEmpty, hEq]
          exact hPre0
        · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
          subst hj0
          have hDrS := drainClosed_self_dead (pid := cfg.govProg) hB h0lt hd hnd0 hSpP (hDmk d hd) hDr
          have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
          have hMidLen := read_slot_owner_len_of_data_frame hB h0lt hnd0 hFrP fun x hx1 hx2 hW => by
            have hIn := field_wspan_in_data hHi0 (by decide) hW
            unfold inSpan at hIn
            rw [hPD0] at hIn
            omega
          refine liveEscrowAmt_zero_of_size_ne ?_
          unfold Chain.acctOrEmpty
          rw [hSlot, readChainAcctFromSlot_size, hDrS.1.trans (hMidLen.2.trans (congrArg UInt64.ofNat hSz0))]
          decide
      · exact liveEscrowAmt_eq_of_owner_data (hSameOf k h0k).1 (hSameOf k h0k).2
    unfold resolveDrainDest at hRun
    simp only [bind_assoc] at hRun
    svm_symexec +split hRun
    · exact hFinish 3 h3lt hRun
    · exact hFinish 2 h2lt hRun
  svm_symexec +split hOk
  all_goals try exact hLo
  all_goals try exact hHi
  all_goals
    exact hClose v.1 v.2.1 prop voter dest v.2.2.1 v.2.2.2 hparse hreq hcursor hcursor_1 hcursor_2
      hreq_1 hreq_2 hreq_3 (by
        have := hstack.2
        omega) hframe hOk

theorem op9_closeProp_vault_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleCloseProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧
    splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
    ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCloseProposal checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, hPid⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hreq_2 hreq_3 hOk
  have ha1 : realm = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : dest = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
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
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
  have hBodyNe : ∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      0 ≠ j →
      ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x := fun j hj hndj h0j x hx => by
    have hInfoJ := serializeTx_slot_info c metas sg ix cfg.govProg hB hj hndj
    exact (drainClosed_preserves_slotBody (pid := cfg.govProg) hB h0lt h2lt hj hnd0 hnd2 hndj h0j hSp1
      hOk x hx).trans (hS1Abv x (slotBody_ge_stackHi hInfoJ.1 hx))
  have hSameOf : ∀ k, (metas[0]'h0lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h0k =>
    commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj =>
      hkj ▸ hBodyNe j hj hndj (fun e => h0k (e ▸ hkj))
  have hOwn0 : (c.acctOrEmpty (metas[0]'h0lt).key).owner = cfg.govProg :=
    hInfo0.2.2.2.2.1.symm.trans (hreq_2.trans hPid)
  have h0NeR : (metas[0]'h0lt).key ≠ cfg.realmKey := fun e => by
    have := e ▸ hSz0
    rw [hR.realmSize] at this
    cases this
  have hR' := hSameOf cfg.realmKey h0NeR
  have hM' := hSameOf cfg.mintKey (fun e => hWf.govNeSpl (hOwn0.symm.trans (e ▸ hR.mintOwner)))
  have hV' := hSameOf cfg.vaultKey (fun e => hWf.govNeSpl (hOwn0.symm.trans (e ▸ hR.vaultOwner)))
  refine ⟨govRealmLive_of_same_accts hR (commitTx_isSome_of_isSome _ _ _ _ _ hR.realmExists) hR'.1 hR'.2
      (commitTx_isSome_of_isSome _ _ _ _ _ hR.mintExists) hM'.1 hM'.2
      (commitTx_isSome_of_isSome _ _ _ _ _ hR.vaultExists) hV'.1 hV'.2,
    by
      unfold splTokenAmount
      rw [hV'.2], fun k => ?_⟩
  by_cases h0k : (metas[0]'h0lt).key = k
  · subst h0k
    have hPre0 : liveEscrowAmt cfg c (metas[0]'h0lt).key = 0 :=
      liveEscrowAmt_zero_of_size_ne (by
        rw [hSz0]
        decide)
    rw [hPre0]
    rcases commitTx_accts_cases c metas sg sPost (metas[0]'h0lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · simp only [liveEscrowAmt, Chain.acctOrEmpty, hEq]
      exact hPre0
    · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
      subst hj0
      have hDrS := drainClosed_self_dead (pid := cfg.govProg) hB h0lt h2lt hnd0 hSp1 hDmk2 hOk
      have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
      have hHi0 : (slotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hL0 : (slotOf c metas sg 0 + ABI.accDataLenOffset).toNat = (slotOf c metas sg 0).toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), h80]
      have hS1Len : s₁.readU64 (slotOf c metas sg 0 + ABI.accDataLenOffset) =
          (serializeTx c metas sg ix cfg.govProg).readU64 (slotOf c metas sg 0 + ABI.accDataLenOffset) :=
        slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 => hS1Abv x (by omega)
      refine liveEscrowAmt_zero_of_size_ne ?_
      unfold Chain.acctOrEmpty
      rw [hSlot, readChainAcctFromSlot_size,
        hDrS.1.trans (hS1Len.trans (hInfo0.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat hSz0)))]
      decide
  · exact liveEscrowAmt_eq_of_owner_data (hSameOf k h0k).1 (hSameOf k h0k).2

end Percolator.Verify.TypedGovVaultStepA6

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovVaultStepA6."
