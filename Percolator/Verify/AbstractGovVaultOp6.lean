import Percolator.Verify.AbstractGovVaultOpsA
import Percolator.Verify.TypedGovAllocAllFrame

/-!
# Governance Vault, Realm, and Escrow-Ledger Preservation for Op `6` (`AllocVoteRecord`)

Proves vault/realm/escrow-ledger preservation for `AllocVoteRecord` (op 6).
-/

namespace Percolator.Verify.AbstractGovVaultOp6

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractGovOpTailA Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovAllocAllFrame
open Percolator.Verify.AbstractGovVaultStepA1 Percolator.Verify.AbstractGovVaultOpsA

theorem op6_allocVote_vault_step {cfg : GovRealmCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleAllocVoteRecord ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    GovRealmLive cfg c' ∧ splTokenAmount c' cfg.vaultKey = splTokenAmount c cfg.vaultKey ∧
    ∀ k, liveEscrowAmt cfg c' k = liveEscrowAmt cfg c k := by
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
    exact (slot_pubkey_eq_of_mem_agree (s1 := mid) (s2 := serializeTx c metas sg ix cfg.govProg)
      (p := AccountView.keyPtr (slotOf c metas sg 2)) (by omega)
      fun x h1 _ => hMidAbv x (by omega)).trans hsysProg
  obtain ⟨hProgLo, hProgNW, hProgDisj⟩ := parseIxOnly_progId_disj hB hparse
  have hProgVal : readPubkey mid v.2.2.snd = cfg.govProg :=
    (slot_pubkey_eq_of_mem_agree (p := v.2.2.snd) (Nat.le_of_lt hProgNW)
      fun x h1 _ => hMidAbv x (Nat.le_trans hProgLo h1)).trans hPid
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
  have hSameOf : ∀ k, (metas[1]'h1lt).key ≠ k → (metas[1]'h1lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h1k _ =>
    commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj =>
      hkj ▸ (hAll j hj hndj).2.1 (fun e => h1k (e ▸ hkj))
  have hk1 : (metas[1]'h1lt).key ≠ cfg.realmKey ∧ (metas[1]'h1lt).key ≠ cfg.mintKey ∧
      (metas[1]'h1lt).key ≠ cfg.vaultKey := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have h := e ▸ hSz1
      rw [hR.realmSize] at h
      exact absurd h (by decide)
    · have h := e ▸ hSz1
      rw [hR.mintSize] at h
      exact absurd h (by decide)
    · have h := e ▸ hSz1
      rw [hR.vaultSize] at h
      exact absurd h (by decide)
  have hPre1 : liveEscrowAmt cfg c (metas[1]'h1lt).key = 0 :=
    liveEscrowAmt_zero_of_size_ne (by
      rw [hSz1]
      decide)
  have hPost1 : liveEscrowAmt cfg (commitTx c metas sg sPost) (metas[1]'h1lt).key = 0 := by
    rcases commitTx_accts_cases c metas sg sPost (metas[1]'h1lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · simp only [liveEscrowAmt, Chain.acctOrEmpty, hEq]
      exact hPre1
    · have hj1 : j = 1 := txAccSpecs_nonDup_unique c metas sg hj h1lt hndj hnd1 hkj
      subst hj1
      have hZ := (hAll 1 h1lt hnd1).2.2
      by_cases hLen88 : ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data.size = 88
      · refine liveEscrowAmt_zero_of_magic_ne fun hMag => ?_
        have hDl : (sPost.readU64 (slotOf c metas sg 1 + ABI.accDataLenOffset)).toNat = 88 := by
          unfold Chain.acctOrEmpty at hLen88
          rw [hSlot, readChainAcctFromSlot_size] at hLen88
          exact hLen88
        have hByte : ∀ b, b < 4 →
            byteArrayRead ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data b = 0 := fun b hb => by
          unfold Chain.acctOrEmpty
          rw [hSlot]
          rw [readChainAcctFromSlot_byte sPost (metas[1]'h1lt).key (slotOf c metas sg 1)
            (((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ h1lt)).isExecutable != 0) b
            (by omega)]
          exact hZ b hb (by omega)
        have hRd0 : byteArrayReadU32 ((commitTx c metas sg sPost).acctOrEmpty (metas[1]'h1lt).key).data 0 = 0 := by
          unfold byteArrayReadU32
          rw [hByte 0 (by decide), hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
          rfl
        cases hMag.symm.trans hRd0
      · exact liveEscrowAmt_zero_of_size_ne hLen88
  exact vault_pres_two_non_escrow hR hk1 hk1 hSameOf ⟨hPost1, hPre1⟩ ⟨hPost1, hPre1⟩

end Percolator.Verify.AbstractGovVaultOp6

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovVaultOp6."
