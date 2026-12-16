import Percolator.Verify.AbstractGovPropAuthBase

/-! # Governance Proposal Authorization Step for Op `5` (`FinalizeProposal`) -/

namespace Percolator.Verify.AbstractGovPropAuthOp5

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.AbstractGovVaultStepA1
open Percolator.Verify.AbstractGovToIncDefs Percolator.Verify.AbstractGovPropAuthBase

private theorem govRealm_pre_read {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = 88) :
    GovRealm.read (serializeTx c metas sg ix pid) (AccountView.dataPtr (slotOf c metas sg j)) =
      GovRealm.readBytes (c.acctOrEmpty (metas[j]'hj).key).data := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + 88 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hSz ▸ hInfo.2.1
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  let codec : TypedStructCodec GovRealm := svm_codec GovRealm
  have hCsz : codec.size.toNat = 88 := rfl
  have hSp : SpanValid (AccountView.dataPtr (slotOf c metas sg j)) GovRealm.size := by
    have : GovRealm.size.toNat = 88 := rfl
    exact ⟨by omega, by omega⟩
  exact (codec.readBytes_eq (ba := (c.acctOrEmpty (metas[j]'hj).key).data) hSp
    fun idx hidx => (hInfo.2.2.2.2.2.2.2.2.2 idx (by omega)).symm).symm

private theorem govMintSupply_pre_read {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = 82) :
    (serializeTx c metas sg ix pid).readU64 (AccountView.dataPtr (slotOf c metas sg j) + 36) =
      govMintSupply c (metas[j]'hj).key := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + 82 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hSz ▸ hInfo.2.1
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have h36 : (36 : UInt64).toNat = 36 := rfl
  have hB8 : ∀ i : Nat, i < 8 →
      (serializeTx c metas sg ix pid).mem (AccountView.dataPtr (slotOf c metas sg j) + 36 + UInt64.ofNat i) =
      byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data (36 + i) := fun i hi => by
    have hEq : AccountView.dataPtr (slotOf c metas sg j) + 36 + UInt64.ofNat i =
        AccountView.dataPtr (slotOf c metas sg j) + UInt64.ofNat (36 + i) :=
      UInt64.toNat_inj.mp (by
        rw [u64_add_ofNat_toNat_noWrap (by
          rw [u64_add_toNat_noWrap (by omega)]
          omega), u64_add_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
        omega)
    rw [hEq]
    exact hInfo.2.2.2.2.2.2.2.2.2 (36 + i) (by omega)
  have hB4 : ∀ i : Nat, i < 4 →
      (serializeTx c metas sg ix pid).mem (AccountView.dataPtr (slotOf c metas sg j) + 36 + 4 + UInt64.ofNat i) =
      byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data (36 + 4 + i) := fun i hi => by
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have hA36 : (AccountView.dataPtr (slotOf c metas sg j) + 36).toNat =
        (AccountView.dataPtr (slotOf c metas sg j)).toNat + 36 := u64_add_toNat_noWrap (by omega)
    have hA40 : (AccountView.dataPtr (slotOf c metas sg j) + 36 + 4).toNat =
        (AccountView.dataPtr (slotOf c metas sg j)).toNat + 40 := by
      rw [u64_add_toNat_noWrap (by omega), hA36]
      omega
    have hEq : AccountView.dataPtr (slotOf c metas sg j) + 36 + 4 + UInt64.ofNat i =
        AccountView.dataPtr (slotOf c metas sg j) + 36 + UInt64.ofNat (4 + i) :=
      UInt64.toNat_inj.mp (by
        rw [u64_add_ofNat_toNat_noWrap (by omega), hA40,
          u64_add_ofNat_toNat_noWrap (by omega), hA36]
        omega)
    rw [hEq, Nat.add_assoc]
    exact hB8 (4 + i) (by omega)
  unfold govMintSupply byteArrayReadU64 byteArrayReadU32 SvmState.readU64 SvmState.readU32
  have h0 : AccountView.dataPtr (slotOf c metas sg j) + 36 =
      AccountView.dataPtr (slotOf c metas sg j) + 36 + UInt64.ofNat 0 := (u64_add_0 _).symm
  have h40 : AccountView.dataPtr (slotOf c metas sg j) + 36 + 4 =
      AccountView.dataPtr (slotOf c metas sg j) + 36 + 4 + UInt64.ofNat 0 := (u64_add_0 _).symm
  have h1 : (1 : UInt64) = UInt64.ofNat 1 := rfl
  have h2 : (2 : UInt64) = UInt64.ofNat 2 := rfl
  have h3 : (3 : UInt64) = UInt64.ofNat 3 := rfl
  rw [h1, h2, h3]
  rw [hB8 1 (by decide), hB8 2 (by decide), hB8 3 (by decide),
    hB4 1 (by decide), hB4 2 (by decide), hB4 3 (by decide)]
  rw [h40, hB4 0 (by decide)]
  rw [h0, hB8 0 (by decide)]

theorem op5_prop_auth_step {cfg : GovRealmCfg} {c0 c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hR : GovRealmLive cfg c) (hTr : CompiledGovTrace cfg c0 c)
    (hInv : PropAuthInv cfg c0 c) (hB : AgaveTxBounds c metas sg ix)
    (hDisp : GovernanceModule.dispatch ACC_MEM_LO
      (serializeTx c metas sg ix cfg.govProg) = .ok () sPost)
    (hOk : handleFinalizeProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    PropAuthInv cfg c0 (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) := by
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
  have ⟨h0lt, h1lt, h2lt⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length :=
    ⟨by omega, by omega, by omega⟩
  rw [ha0] at hcursor hreq_1 hreq_3 hframe hFin
  have ha1 : r' = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : m' = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_5
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_9
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_7
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
  have hInfo1 := serializeTx_slot_info c metas sg ix cfg.govProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.govProg hB h2lt hnd2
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
  have hPre1 := govRealm_pre_read (pid := cfg.govProg) hB h1lt hnd1 hSz1
  rcases hFin with ⟨hPRlm, hRMnt, -, hWin, hActNV, hPreP0, hMaj, hMajH, hPostFn⟩
  have hPost0 := (hPostFn hSP0).1
  have hHdr0 := read_slot_owner_len_of_data_frame hB h0lt hnd0 hframe fun x _ _ hW => by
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
        have hPre : propRecord (commitTx c metas sg sPost) (metas[0]'h0lt).key =
            propRecord c (metas[0]'h0lt).key := by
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
        have hOwnPre : (c.acctOrEmpty (metas[0]'h0lt).key).owner = cfg.govProg := by
          have hO := hL.ownerProg
          unfold Chain.acctOrEmpty at hO
          rw [hSlot, readChainAcctFromSlot_owner, hHdr0.1] at hO
          exact hO
        have hLivePre : GovPropLive cfg (metas[0]'h0lt).key c :=
          ⟨hOwnPre, hSz0, by simpa [hRec] using hL.magic, by simpa [hRec] using hL.realm⟩
        have h1Eq : (metas[1]'h1lt).key = cfg.realmKey := by
          rw [← hInfo1.2.2.2.1, ← hPRlm, hPre0]
          exact hLivePre.realm
        have h2Eq : (metas[2]'h2lt).key = cfg.mintKey := by
          rw [← hInfo2.2.2.2.1, ← hRMnt, hPre1, h1Eq]
          exact hR.realmMint
        have hSup2 : (serializeTx c metas sg ix cfg.govProg).readU64
            (AccountView.dataPtr (slotOf c metas sg 2) + 36) = govMintSupply c cfg.mintKey :=
          (govMintSupply_pre_read (pid := cfg.govProg) hB h2lt hnd2 (h2Eq ▸ hR.mintSize)).trans (by rw [h2Eq])
        have hPayEq : propPayload (propRecord (commitTx c metas sg sPost) (metas[0]'h0lt).key) =
            propPayload (propRecord c (metas[0]'h0lt).key) := by
          unfold propPayload
          rw [hRec]
        rw [hPre0] at hWin hActNV hPreP0 hMaj hMajH
        rw [hPre1, h1Eq] at hWin
        rw [hSup2] at hMaj hMajH
        right
        left
        refine ⟨by rw [hRec], ?_⟩
        rw [hPayEq]
        exact PropFinalizeWitness.mk c metas sg ix sPost hTr hB hDisp hOkOrig
          hLivePre hPreP0 (by rw [hRec]) rfl hActNV hWin hMaj hMajH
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

end Percolator.Verify.AbstractGovPropAuthOp5

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovPropAuthOp5."
