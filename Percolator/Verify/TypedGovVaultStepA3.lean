import Percolator.Verify.TypedGovVaultStepA2

/-!
# Governance Vault, Realm, and Escrow-Ledger Preservation for Ops `4, 5, 10`

Proves that `CastVote` (op 4), `FinalizeProposal` (op 5), and `VetoProposal` (op 10)
preserve `GovRealmLive cfg`, `splTokenAmount c cfg.vaultKey`, and `liveEscrowAmt cfg c k`
for every key `k : Pubkey`.
-/

namespace Percolator.Verify.TypedGovVaultStepA3

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovOpTailA Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovVaultStepA1

theorem op5_finalize_vault_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (_hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleFinalizeProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧
    splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
    ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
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
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
  have hHi0 : (slotOf c metas sg 0).toNat + 88 + GovProposal.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
  have hSameOf : ∀ k, (metas[0]'h0lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hne =>
    commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj =>
      hkj ▸ slotBody_eq_of_frame hB hj hndj hframe fun x hx hW =>
        field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj (fun h0j => hne (h0j ▸ hkj))
          hnd0 hndj hSz0 (by decide) hx hW
  have hNeSz : ∀ k, (c.acctOrEmpty k).data.size ≠ 144 → (metas[0]'h0lt).key ≠ k := fun k hne hEq =>
    hne (hEq ▸ hSz0)
  have hR' := hSameOf cfg.realmKey (hNeSz _ (by
    rw [hR.realmSize]
    decide))
  have hM' := hSameOf cfg.mintKey (hNeSz _ (by
    rw [hR.mintSize]
    decide))
  have hV' := hSameOf cfg.vaultKey (hNeSz _ (by
    rw [hR.vaultSize]
    decide))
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
    · unfold liveEscrowAmt Chain.acctOrEmpty
      rw [hEq]
      exact hPre0
    · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
      subst hj0
      have hHdr := read_slot_owner_len_of_data_frame hB h0lt hnd0 hframe fun x hx1 hx2 hW => by
        have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
        have hIn := field_wspan_in_data hHi0 (by decide) hW
        unfold inSpan at hIn
        rw [hPD0] at hIn
        omega
      refine liveEscrowAmt_zero_of_size_ne ?_
      unfold Chain.acctOrEmpty
      rw [hSlot, readChainAcctFromSlot_size, hHdr.2.trans (congrArg UInt64.ofNat hSz0)]
      decide
  · exact liveEscrowAmt_eq_of_owner_data (hSameOf k h0k).1 (hSameOf k h0k).2

theorem op10_veto_vault_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (_hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleVetoProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧
    splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
    ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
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
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
  have hHi0 : (slotOf c metas sg 0).toNat + 88 + GovProposal.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
  have hHi1 : (slotOf c metas sg 1).toNat + 88 + GovProposal.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz1 ▸ hInfo1.2.1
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
  have hR' := hSameOf cfg.realmKey (fun e => by
      have := hR.realmSize
      rw [← e, hSz0] at this
      cases this)
    (fun e => by
      have := hR.realmSize
      rw [← e, hSz1] at this
      cases this)
  have hM' := hSameOf cfg.mintKey (fun e => by
      have := hR.mintSize
      rw [← e, hSz0] at this
      cases this)
    (fun e => by
      have := hR.mintSize
      rw [← e, hSz1] at this
      cases this)
  have hV' := hSameOf cfg.vaultKey (fun e => by
      have := hR.vaultSize
      rw [← e, hSz0] at this
      cases this)
    (fun e => by
      have := hR.vaultSize
      rw [← e, hSz1] at this
      cases this)
  have hD01 := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h0lt h1lt (by decide) hnd0 hnd1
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
    · unfold liveEscrowAmt Chain.acctOrEmpty
      rw [hEq]
      exact hPre0
    · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
      subst hj0
      have hHdr := read_slot_owner_len_of_data_frame hB h0lt hnd0 hframe fun x hx1 hx2 hW => by
        have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
        have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
        rcases hW with w0 | w1
        · have hIn := field_wspan_in_data hHi0 (by decide) w0
          unfold inSpan at hIn
          rw [hPD0] at hIn
          omega
        · have hIn := field_wspan_in_data hHi1 (by decide) w1
          unfold inSpan at hIn
          rw [hPD1] at hIn
          rcases hD01 with hd | hd
          all_goals
            unfold slotOf at *
            omega
      refine liveEscrowAmt_zero_of_size_ne ?_
      unfold Chain.acctOrEmpty
      rw [hSlot, readChainAcctFromSlot_size, hHdr.2.trans (congrArg UInt64.ofNat hSz0)]
      decide
  · by_cases h1k : (metas[1]'h1lt).key = k
    · subst h1k
      have hPre1 : liveEscrowAmt cfg c (metas[1]'h1lt).key = 0 :=
        liveEscrowAmt_zero_of_size_ne (by
          rw [hSz1]
          decide)
      rw [hPre1]
      rcases commitTx_accts_cases c metas sg sPost (metas[1]'h1lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · unfold liveEscrowAmt Chain.acctOrEmpty
        rw [hEq]
        exact hPre1
      · have hj1 : j = 1 := txAccSpecs_nonDup_unique c metas sg hj h1lt hndj hnd1 hkj
        subst hj1
        have hHdr := read_slot_owner_len_of_data_frame hB h1lt hnd1 hframe fun x hx1 hx2 hW => by
          have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
          have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
          rcases hW with w0 | w1
          · have hIn := field_wspan_in_data hHi0 (by decide) w0
            unfold inSpan at hIn
            rw [hPD0] at hIn
            rcases hD01 with hd | hd
            all_goals
              unfold slotOf at *
              omega
          · have hIn := field_wspan_in_data hHi1 (by decide) w1
            unfold inSpan at hIn
            rw [hPD1] at hIn
            omega
        refine liveEscrowAmt_zero_of_size_ne ?_
        unfold Chain.acctOrEmpty
        rw [hSlot, readChainAcctFromSlot_size, hHdr.2.trans (congrArg UInt64.ofNat hSz1)]
        decide
    · exact liveEscrowAmt_eq_of_owner_data (hSameOf k h0k h1k).1 (hSameOf k h0k h1k).2

end Percolator.Verify.TypedGovVaultStepA3

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovVaultStepA3."
