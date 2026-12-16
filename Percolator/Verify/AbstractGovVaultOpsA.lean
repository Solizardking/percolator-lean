import Percolator.Verify.AbstractGovVaultStepA1

/-!
# Governance Vault, Realm, and Escrow-Ledger Preservation for Ops `3, 5, 10`

Shared `vault_pres_two_non_escrow` helper plus vault-preservation proofs for
`FinalizeProposal` (op 5), `VetoProposal` (op 10), and `CreateProposal` (op 3).
-/

namespace Percolator.Verify.AbstractGovVaultOpsA

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractGovOpTailA Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.AbstractGovVaultStepA1

theorem vault_pres_two_non_escrow {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {sPost : SvmState} (hR : GovRealmLive cfg c)
    {k1 k2 : Pubkey} (hk1 : k1 ≠ cfg.realmKey ∧ k1 ≠ cfg.mintKey ∧ k1 ≠ cfg.vaultKey)
    (hk2 : k2 ≠ cfg.realmKey ∧ k2 ≠ cfg.mintKey ∧ k2 ≠ cfg.vaultKey)
    (hSame : ∀ k, k1 ≠ k → k2 ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (hE1 : liveEscrowAmt cfg (commitTx c metas sg sPost) k1 = 0 ∧ liveEscrowAmt cfg c k1 = 0)
    (hE2 : liveEscrowAmt cfg (commitTx c metas sg sPost) k2 = 0 ∧ liveEscrowAmt cfg c k2 = 0) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧ splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
    ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
  have hR' := hSame cfg.realmKey hk1.1 hk2.1
  have hM' := hSame cfg.mintKey hk1.2.1 hk2.2.1
  have hV' := hSame cfg.vaultKey hk1.2.2 hk2.2.2
  refine ⟨govRealmLive_of_same_accts hR (commitTx_isSome_of_isSome _ _ _ _ _ hR.realmExists) hR'.1 hR'.2
      (commitTx_isSome_of_isSome _ _ _ _ _ hR.mintExists) hM'.1 hM'.2
      (commitTx_isSome_of_isSome _ _ _ _ _ hR.vaultExists) hV'.1 hV'.2,
    by
      unfold splTokenAmount
      rw [hV'.2], fun k => ?_⟩
  by_cases h1 : k1 = k
  · exact h1 ▸ hE1.1.trans hE1.2.symm
  · by_cases h2 : k2 = k
    · exact h2 ▸ hE2.1.trans hE2.2.symm
    · exact liveEscrowAmt_eq_of_owner_data (hSame k h1 h2).1 (hSame k h1 h2).2

theorem liveEscrow_zero_of_slot_sz (cfg : GovRealmCfg) {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    {sz : Nat} (hSz : (c.acctOrEmpty (metas[i]'hi).key).data.size = sz) (hNe88 : sz ≠ 88)
    (hLen : sPost.readU64 (slotOf c metas sg i + ABI.accDataLenOffset) = UInt64.ofNat sz) :
    liveEscrowAmt cfg (commitTx c metas sg sPost) (metas[i]'hi).key = 0 ∧
    liveEscrowAmt cfg c (metas[i]'hi).key = 0 := by
  have hPre : liveEscrowAmt cfg c (metas[i]'hi).key = 0 :=
    liveEscrowAmt_zero_of_size_ne (by
      rw [hSz]
      exact hNe88)
  refine ⟨?_, hPre⟩
  rcases commitTx_accts_cases c metas sg sPost (metas[i]'hi).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
  · unfold liveEscrowAmt Chain.acctOrEmpty
    rw [hEq]
    exact hPre
  · have hji : j = i := txAccSpecs_nonDup_unique c metas sg hj hi hndj hnd hkj
    subst hji
    refine liveEscrowAmt_zero_of_size_ne ?_
    unfold Chain.acctOrEmpty
    rw [hSlot, readChainAcctFromSlot_size, hLen, UInt64.toNat_ofNat']
    have hSmall := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hNe88

theorem govRealm_read_from_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {k : Pubkey} {sPost : SvmState} (exec : Bool)
    (hLen : sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88) :
    GovRealm.readBytes (readChainAcctFromSlot sPost k (slotOf c metas sg j) exec).data =
      GovRealm.read sPost (AccountView.dataPtr (slotOf c metas sg j)) := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp : SpanValid (AccountView.dataPtr (slotOf c metas sg j)) GovRealm.size := by
    have : GovRealm.size.toNat = 88 := rfl
    exact ⟨by omega, by omega⟩
  let codec : TypedStructCodec GovRealm := svm_codec GovRealm
  have hCsz : codec.size.toNat = 88 := rfl
  exact codec.readBytes_eq hSp fun idx hidx =>
    readChainAcctFromSlot_byte sPost k (slotOf c metas sg j) exec idx (by
      rw [hLen]
      have : (88 : UInt64).toNat = 88 := rfl
      omega)

theorem op5_finalize_vault_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (_hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleFinalizeProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧ splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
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
  have hSameOf : ∀ k, (metas[0]'h0lt).key ≠ k → (metas[0]'h0lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hne _ =>
    commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj =>
      hkj ▸ slotBody_eq_of_frame hB hj hndj hframe fun x hx hW =>
        field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj (fun h0j => hne (h0j ▸ hkj))
          hnd0 hndj hSz0 (by decide) hx hW
  have hk0 : (metas[0]'h0lt).key ≠ cfg.realmKey ∧ (metas[0]'h0lt).key ≠ cfg.mintKey ∧
      (metas[0]'h0lt).key ≠ cfg.vaultKey := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have h := e ▸ hSz0
      rw [hR.realmSize] at h
      exact absurd h (by decide)
    · have h := e ▸ hSz0
      rw [hR.mintSize] at h
      exact absurd h (by decide)
    · have h := e ▸ hSz0
      rw [hR.vaultSize] at h
      exact absurd h (by decide)
  have hLen0 : sPost.readU64 (slotOf c metas sg 0 + ABI.accDataLenOffset) = UInt64.ofNat 144 := by
    have hHdr := read_slot_owner_len_of_data_frame hB h0lt hnd0 hframe fun x hx1 hx2 hW => by
      have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
      have hIn := field_wspan_in_data hHi0 (by decide) hW
      unfold inSpan at hIn
      rw [hPD0] at hIn
      omega
    exact hHdr.2.trans (congrArg UInt64.ofNat hSz0)
  have hE0 := liveEscrow_zero_of_slot_sz cfg hB h0lt hnd0 hSz0 (by decide) hLen0
  exact vault_pres_two_non_escrow hR hk0 hk0 hSameOf hE0 hE0

theorem op10_veto_vault_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (_hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleVetoProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧ splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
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
  have hD01 := serializeTx_nonDup_disj_slots c metas sg ix cfg.govProg hB h0lt h1lt (by decide) hnd0 hnd1
  have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
  have hPD1 := dataPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
  have hLenOf : ∀ i (hi : i < metas.length)
      (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false),
      (i = 0 ∨ i = 1) → (c.acctOrEmpty (metas[i]'hi).key).data.size = 144 →
      sPost.readU64 (slotOf c metas sg i + ABI.accDataLenOffset) = UInt64.ofNat 144 := fun i hi hndi hi01 hSz =>
    (read_slot_owner_len_of_data_frame hB hi hndi hframe fun x hx1 hx2 hW => by
      rcases hW with w0 | w1
      · have hIn := field_wspan_in_data hHi0 (by decide) w0
        unfold inSpan at hIn
        rw [hPD0] at hIn
        rcases hi01 with rfl | rfl
        · omega
        · rcases hD01 with hd | hd
          all_goals
            unfold slotOf at *
            omega
      · have hIn := field_wspan_in_data hHi1 (by decide) w1
        unfold inSpan at hIn
        rw [hPD1] at hIn
        rcases hi01 with rfl | rfl
        · rcases hD01 with hd | hd
          all_goals
            unfold slotOf at *
            omega
        · omega).2.trans (congrArg UInt64.ofNat hSz)
  have hNe3 : ∀ i (hi : i < metas.length),
      (c.acctOrEmpty (metas[i]'hi).key).data.size = 144 →
      (metas[i]'hi).key ≠ cfg.realmKey ∧ (metas[i]'hi).key ≠ cfg.mintKey ∧
        (metas[i]'hi).key ≠ cfg.vaultKey := fun i hi hSz => by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have h := e ▸ hSz
      rw [hR.realmSize] at h
      exact absurd h (by decide)
    · have h := e ▸ hSz
      rw [hR.mintSize] at h
      exact absurd h (by decide)
    · have h := e ▸ hSz
      rw [hR.vaultSize] at h
      exact absurd h (by decide)
  have h144 : GovProposal.size.toNat = 144 := rfl
  exact vault_pres_two_non_escrow hR (hNe3 0 h0lt (h144 ▸ hSz0)) (hNe3 1 h1lt (h144 ▸ hSz1))
    hSameOf
    (liveEscrow_zero_of_slot_sz cfg hB h0lt hnd0 hSz0 (by decide)
      (hLenOf 0 h0lt hnd0 (Or.inl rfl) hSz0))
    (liveEscrow_zero_of_slot_sz cfg hB h1lt hnd1 hSz1 (by decide)
      (hLenOf 1 h1lt hnd1 (Or.inr rfl) hSz1))

end Percolator.Verify.AbstractGovVaultOpsA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovVaultOpsA."
