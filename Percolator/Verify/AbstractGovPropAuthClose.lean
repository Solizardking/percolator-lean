import Percolator.Verify.AbstractGovPropAuthBase
import Percolator.Verify.TypedGovDrainFrame

/-!
# Governance Proposal Authorization Steps for Ops `6, 7, 8, 9`

Proves `PropAuthInv` and `VetoTerminalStep` preservation for `AllocVoteRecord` (6),
`CloseVoteEscrow` (7), `CloseVoteRecord` (8), and `CloseProposal` (9).
-/

namespace Percolator.Verify.AbstractGovPropAuthClose

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovDrainFrame
open Percolator.Verify.TypedGovSlotFrame Percolator.Verify.TypedGovAllocAllFrame
open Percolator.Verify.AbstractGovVaultStepA1
open Percolator.Verify.AbstractGovToIncDefs Percolator.Verify.AbstractGovPropAuthBase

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
  have ⟨h0lt, h1lt, h2lt⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length :=
    ⟨by omega, by omega, by omega⟩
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
        cases hL.magic.symm.trans hRd0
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

theorem drain_non144_propAuth {cfg : GovRealmCfg} {c0 c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sMid sPost : SvmState}
    (hInv : PropAuthInv cfg c0 c) (hB : AgaveTxBounds c metas sg ix)
    (h0lt : 0 < metas.length) {d : Nat} (hd : d < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    {P : Ptr → Prop} (hFr : SymExec.SymFrame P (serializeTx c metas sg ix cfg.govProg) sMid)
    (hSpMid : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {sz : UInt64} (hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = sz.toNat) (hNe144 : sz.toNat ≠ 144)
    (hOut0 : ∀ j (hj : j < metas.length),
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      0 ≠ j → ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ P x)
    (hDmk : sMid.mem (slotOf c metas sg d) = (serializeTx c metas sg ix cfg.govProg).mem (slotOf c metas sg d))
    (hDr : drainClosedAccount (slotOf c metas sg 0) (slotOf c metas sg d) sMid = .ok () sPost)
    (hMidLen : sMid.readU64 (slotOf c metas sg 0 + ABI.accDataLenOffset) = UInt64.ofNat sz.toNat) :
    PropAuthInv cfg c0 (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) := by
  have hndd := drainClosed_nonDup_dest (pid := cfg.govProg) hB hd hDmk hDr
  refine propAuth_of_non144_only hInv fun k hk => ?_
  by_cases h0k : (metas[0]'h0lt).key = k
  · subst h0k
    rcases hk with hPre | hPost
    · omega
    · rcases commitTx_accts_cases c metas sg sPost (metas[0]'h0lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
      · have hPre : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 144 := by
          simpa [Chain.acctOrEmpty, hEq] using hPost
        omega
      · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
        subst hj0
        have hDrS := drainClosed_self_dead (pid := cfg.govProg) hB h0lt hd hnd0 hSpMid hDmk hDr
        unfold Chain.acctOrEmpty at hPost
        rw [hSlot, readChainAcctFromSlot_size, hDrS.1.trans hMidLen, UInt64.toNat_ofNat'] at hPost
        have hSmall := hB.2.1 (metas[0]'h0lt) (List.getElem_mem h0lt)
        have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
        rw [Nat.mod_eq_of_lt (by omega)] at hPost
        exact absurd hPost hNe144
  · exact commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj x hx =>
      (drainClosed_preserves_slotBody (pid := cfg.govProg) hB h0lt hd hj hnd0 hndd hndj
        (fun e => h0k (e ▸ hkj)) hSpMid hDr x (hkj ▸ hx)).trans
        (slotBody_eq_of_frame hB hj hndj hFr (hOut0 j hj hndj (fun e => h0k (e ▸ hkj))) x (hkj ▸ hx))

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
  have ⟨h0lt, h1lt, h2lt⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length :=
    ⟨by omega, by omega, by omega⟩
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
  have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
  have hMidLen := (read_slot_owner_len_of_data_frame hB h0lt hnd0 hframe fun x _ _ hW => by
    have hIn : inSpan (AccountView.dataPtr (slotOf c metas sg 0)) VoteEscrow.size x := by
      rcases hW with w | w
      all_goals exact field_wspan_in_data hHi0 (by decide) w
    unfold inSpan at hIn
    rw [hPD0] at hIn
    omega).2.trans (congrArg UInt64.ofNat hSz0)
  have hFinish : ∀ d (hd : d < metas.length),
      drainClosedAccount (slotOf c metas sg 0) (slotOf c metas sg d) s₃ = .ok () sPost →
      PropAuthInv cfg c0 (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) :=
    fun d hd hDr => drain_non144_propAuth hInv hB h0lt hd hnd0 hframe hSpPre hSz0 (by decide)
      (fun j hj hndj h0j x hx hW => by
        rcases hW with w | w
        all_goals exact (field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj h0j hnd0 hndj
          hSz0 (by decide) hx w)) (hDmk d hd) hDr hMidLen
  unfold resolveDrainDest at hOk
  simp only [bind_assoc] at hOk
  svm_symexec +split hOk
  · exact hFinish 2 h2lt hOk
  · exact hFinish 1 h1lt hOk

end Percolator.Verify.AbstractGovPropAuthClose

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovPropAuthClose."
