import Percolator.Verify.AbstractGovVaultOpsA
import Percolator.Verify.TypedGovDrainFrame

/-!
# Governance Vault, Realm, and Escrow-Ledger Preservation for Account-Close Ops (`7, 8, 9`)

Proves `drain_slot0_vault_step` and `op7_closeEscrow_vault_step` (`CloseVoteEscrow` op 7).
-/

namespace Percolator.Verify.AbstractGovVaultClose

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractGovOpTailA Percolator.Verify.TypedGovDrainFrame
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.AbstractGovVaultStepA1 Percolator.Verify.AbstractGovVaultOpsA

theorem drain_slot0_vault_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sMid sPost : SvmState}
    (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (h0lt : 0 < metas.length) {d : Nat} (hd : d < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    {P : Ptr → Prop} (hFr : SymExec.SymFrame P (serializeTx c metas sg ix cfg.govProg) sMid)
    (hSpMid : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOut0 : ∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      0 ≠ j → ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ P x)
    (hDmk : sMid.mem (slotOf c metas sg d) = (serializeTx c metas sg ix cfg.govProg).mem (slotOf c metas sg d))
    (hDr : drainClosedAccount (slotOf c metas sg 0) (slotOf c metas sg d) sMid = .ok () sPost)
    (hk0 : (metas[0]'h0lt).key ≠ cfg.realmKey ∧ (metas[0]'h0lt).key ≠ cfg.mintKey ∧
      (metas[0]'h0lt).key ≠ cfg.vaultKey)
    (hE0 : liveEscrowAmt cfg (commitTx c metas sg sPost) (metas[0]'h0lt).key = 0 ∧
      liveEscrowAmt cfg c (metas[0]'h0lt).key = 0) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧ splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
    ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
  have hndd := drainClosed_nonDup_dest (pid := cfg.govProg) hB hd hDmk hDr
  have hSameOf : ∀ k, (metas[0]'h0lt).key ≠ k → (metas[0]'h0lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h0k _ =>
    commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj x hx =>
      (drainClosed_preserves_slotBody (pid := cfg.govProg) hB h0lt hd hj hnd0 hndd hndj
        (fun e => h0k (e ▸ hkj)) hSpMid hDr x (hkj ▸ hx)).trans
        (slotBody_eq_of_frame hB hj hndj hFr (hOut0 j hj hndj (fun e => h0k (e ▸ hkj))) x (hkj ▸ hx))
  exact vault_pres_two_non_escrow hR hk0 hk0 hSameOf hE0 hE0

theorem op7_closeEscrow_vault_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleCloseVoteEscrow ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧ splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
    ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
  have hLo : 41 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 41 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleCloseVoteEscrow checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, hPid⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  rw [ha0] at hcursor hreq_1 hreq_2 hreq_3 hreq_4 hreq_8 hframe hOk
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
  have hOwn0 : (c.acctOrEmpty (metas[0]'h0lt).key).owner = cfg.govProg :=
    hInfo0.2.2.2.2.1.symm.trans (hreq_2.trans hPid)
  have h0NeR : (metas[0]'h0lt).key ≠ cfg.realmKey := fun e => by
    have hM := slot_magic_from_data (pid := cfg.govProg) hB h0lt hnd0 (by
      rw [hSz0]
      decide)
    have hE : byteArrayReadU32 (c.acctOrEmpty (metas[0]'h0lt).key).data 0 = GOV_ESCROW_MAGIC :=
      hM.symm.trans (by simpa [u64_add_0] using hreq_4)
    rw [e] at hE
    cases hR.realmMagic.symm.trans hE
  have hk0 : (metas[0]'h0lt).key ≠ cfg.realmKey ∧ (metas[0]'h0lt).key ≠ cfg.mintKey ∧
      (metas[0]'h0lt).key ≠ cfg.vaultKey :=
    ⟨h0NeR, fun e => hWf.govNeSpl (hOwn0.symm.trans (e ▸ hR.mintOwner)),
     fun e => hWf.govNeSpl (hOwn0.symm.trans (e ▸ hR.vaultOwner))⟩
  have hPre0 : liveEscrowAmt cfg c (metas[0]'h0lt).key = 0 := by
    have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
    have hSp0 : SpanValid (AccountView.dataPtr (slotOf c metas sg 0)) VoteEscrow.size := ⟨by omega, by omega⟩
    let eCodec : TypedStructCodec VoteEscrow := svm_codec VoteEscrow
    have hPreEsc : VoteEscrow.read (serializeTx c metas sg ix cfg.govProg)
        (AccountView.dataPtr (slotOf c metas sg 0)) =
        VoteEscrow.readBytes (c.acctOrEmpty (metas[0]'h0lt).key).data :=
      (eCodec.readBytes_eq (ba := (c.acctOrEmpty (metas[0]'h0lt).key).data) hSp0 fun idx hidx =>
        (hInfo0.2.2.2.2.2.2.2.2.2 idx (by
          have : eCodec.size.toNat = 88 := rfl
          have h88 : VoteEscrow.size.toNat = 88 := rfl
          omega)).symm).symm
    have hPreAmt : (VoteEscrow.readBytes (c.acctOrEmpty (metas[0]'h0lt).key).data).amount = 0 :=
      hPreEsc ▸ hreq_8
    simp only [liveEscrowAmt, hPreAmt]
    split
    · rfl
    · rfl
  have hFinish : ∀ d (hd : d < metas.length),
      drainClosedAccount (slotOf c metas sg 0) (slotOf c metas sg d) s₃ = .ok () sPost →
      let c' := commitTx c metas sg sPost
      GovRealmLive cfg c' ∧ splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
      ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := fun d hd hDr => by
    have hPost0 : liveEscrowAmt cfg (commitTx c metas sg sPost) (metas[0]'h0lt).key = 0 := by
      rcases commitTx_accts_cases c metas sg sPost (metas[0]'h0lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · simp only [liveEscrowAmt, Chain.acctOrEmpty, hEq]
        exact hPre0
      · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
        subst hj0
        have hDrS := drainClosed_self_dead (pid := cfg.govProg) hB h0lt hd hnd0 hSpPre (hDmk d hd) hDr
        have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
        have hLen0 : sPost.readU64 (slotOf c metas sg 0 + ABI.accDataLenOffset) = 88 := by
          have hMidLen := read_slot_owner_len_of_data_frame hB h0lt hnd0 hframe fun x hx1 hx2 hW => by
            have hIn : inSpan (AccountView.dataPtr (slotOf c metas sg 0)) VoteEscrow.size x := by
              rcases hW with w | w
              all_goals exact field_wspan_in_data hHi0 (by decide) w
            unfold inSpan at hIn
            rw [hPD0] at hIn
            omega
          exact hDrS.1.trans (hMidLen.2.trans (congrArg UInt64.ofNat hSz0))
        refine liveEscrowAmt_zero_of_magic_ne fun hBad => ?_
        have hRd := escrowTail_read_from_slot (pid := cfg.govProg) (k := (metas[0]'h0lt).key) hB h0lt hnd0
          (((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isExecutable != 0) hLen0
        unfold Chain.acctOrEmpty at hBad
        rw [hSlot, hRd] at hBad
        have hMagDead : (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg 0))).magic =
            DEAD_MAGIC := by simpa [VoteEscrow.read, u64_add_0] using hDrS.2
        rw [hMagDead] at hBad
        cases hBad
    refine drain_slot0_vault_step hR hB h0lt hd hnd0 hframe hSpPre (fun j hj hndj h0j x hx hW => by
      rcases hW with w | w
      all_goals exact (field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj h0j hnd0 hndj
        hSz0 (by decide) hx w)) (hDmk d hd) hDr hk0 ⟨hPost0, hPre0⟩
  unfold resolveDrainDest at hOk
  simp only [bind_assoc] at hOk
  svm_symexec +split hOk
  · exact hFinish 2 h2lt hOk
  · exact hFinish 1 h1lt hOk

end Percolator.Verify.AbstractGovVaultClose

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovVaultClose."
