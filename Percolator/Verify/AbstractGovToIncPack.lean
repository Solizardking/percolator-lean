import Percolator.Verify.AbstractGovToIncDefs

/-!
# Op-4 (`ApplyGovProposal`) `ApplyGeometry` & `commitTx` Post-State Pack

Lifts compiled `IncentivesModule.dispatch` Op 4 (`actionKind = 2`) through
`incentives_applyGov_cpi_free_timelocked_and_schedule_immutable` and `commitTx` to expose
`CpiHandlerFree`, `AppliedProposal.applied = 1`, `GovStep`, `GovSafe`, and `WritesOnly`.
-/

namespace Percolator.Verify.AbstractGovToIncPack

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovernanceSpecs Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSlotFrame Percolator.Verify.TypedIncSafetyDefs
open Percolator.Verify.AbstractGovToIncDefs

private theorem applyGov_geometry {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    (h0lt : 0 < metas.length) (h2lt : 2 < metas.length) (h3lt : 3 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ h2lt)).isDup = false)
    (hnd3 : ((txAccSpecs c metas sg)[3]'((txAccSpecs_length c metas sg).symm ▸ h3lt)).isDup = false) :
    ApplyGeometry (slotOf c metas sg 0) (slotOf c metas sg 2) (slotOf c metas sg 3) :=
  let fit0 := Nat.le_trans (by decide : IncentiveConfig.size.toNat ≤ ABI.maxPermittedDataIncrease.toNat)
    (Nat.le_add_left _ _)
  let fit2 := Nat.le_trans (by decide : AppliedProposal.size.toNat ≤ ABI.maxPermittedDataIncrease.toNat)
    (Nat.le_add_left _ _)
  let fit3 := Nat.le_trans (by decide : IncentiveTarget.size.toNat ≤ ABI.maxPermittedDataIncrease.toNat)
    (Nat.le_add_left _ _)
  ⟨slot_dataSpan_valid (pid := pid) hB h0lt hnd0 fit0,
   slot_dataSpan_valid (pid := pid) hB h2lt hnd2 fit2,
   slot_dataSpan_valid (pid := pid) hB h3lt hnd3 fit3,
   slots_dataSpan_disj (pid := pid) hB h2lt h0lt (by decide) hnd2 hnd0 fit2 fit0,
   slots_dataSpan_disj (pid := pid) hB h2lt h3lt (by decide) hnd2 hnd3 fit2 fit3,
   slots_dataSpan_disj (pid := pid) hB h3lt h0lt (by decide) hnd3 hnd0 fit3 fit0⟩

private theorem header_len_not_in_dataSpan {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j k : Nat} (hj : j < metas.length) (hk : k < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    {lenK : UInt64}
    (hLenK : lenK.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size + ABI.maxPermittedDataIncrease.toNat)
    {x : UInt64}
    (hx : (slotOf c metas sg j).toNat + 80 ≤ x.toNat ∧ x.toNat < (slotOf c metas sg j).toNat + 88) :
    ¬ inSpan (AccountView.dataPtr (slotOf c metas sg k)) lenK x := by
  have hHiK : (slotOf c metas sg k).toNat + 88 + (c.acctOrEmpty (metas[k]'hk).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (serializeTx_slot_info c metas sg ix pid hB hk hndk).2.1
  have hPDK := dataPtr_toNat_of_lt (a := slotOf c metas sg k) (by omega)
  intro hIn
  unfold inSpan at hIn
  rw [hPDK] at hIn
  by_cases hEq : j = k
  · subst hEq
    omega
  · have hSp := serializeTx_nonDup_disj_slots c metas sg ix pid hB hj hk hEq hndj hndk
    dsimp only [slotOf] at hIn hx hHiK ⊢
    rcases hSp with hL | hR
    · omega
    · omega

private theorem applyGov_slot_dataLen_preserved_ne3 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    (h0lt : 0 < metas.length) (h2lt : 2 < metas.length) (h3lt : 3 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ h2lt)).isDup = false)
    (hnd3 : ((txAccSpecs c metas sg)[3]'((txAccSpecs_length c metas sg).symm ▸ h3lt)).isDup = false)
    (hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = IncentiveConfig.size.toNat)
    (hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = AppliedProposal.size.toNat)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hWr : WritesOnly (serializeTx c metas sg ix pid) sPost
      [(AccountView.dataPtr (slotOf c metas sg 0), IncentiveConfig.size),
       (AccountView.dataPtr (slotOf c metas sg 2), AppliedProposal.size),
       (AccountView.dataPtr (slotOf c metas sg 3), IncentiveTarget.size)]) :
    sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) =
      (serializeTx c metas sg ix pid).readU64 (slotOf c metas sg j + ABI.accDataLenOffset) := by
  have hInfoJ := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hHiJ : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoJ.2.1
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hLOff : (slotOf c metas sg j + ABI.accDataLenOffset).toNat = (slotOf c metas sg j).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80]
  exact slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 => by
    rw [hLOff] at hx1 hx2
    have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hLoJ : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfoJ.1
    refine hWr x (by omega) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact header_len_not_in_dataSpan (pid := pid) hB hj h0lt hndj hnd0
        (hSz0 ▸ Nat.le_add_right _ _) ⟨hx1, hx2⟩
    · exact header_len_not_in_dataSpan (pid := pid) hB hj h2lt hndj hnd2
        (hSz2 ▸ Nat.le_add_right _ _) ⟨hx1, hx2⟩
    · exact header_len_not_in_dataSpan (pid := pid) hB hj h3lt hndj hnd3
        (Nat.le_trans (by decide : IncentiveTarget.size.toNat ≤ ABI.maxPermittedDataIncrease.toNat)
          (Nat.le_add_left _ _)) ⟨hx1, hx2⟩

private theorem read_slot_struct_pre {T : Type} (codec : TypedStructCodec T)
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (hB : AgaveTxBounds c metas sg ix) {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = codec.size.toNat) :
    codec.read (serializeTx c metas sg ix pid) (AccountView.dataPtr (slotOf c metas sg j)) =
      codec.readBytes (c.acctOrEmpty (metas[j]'hj).key).data := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hSp := slot_dataSpan_valid (pid := pid) hB hj hndj (by
    rw [hSz]
    exact Nat.le_add_right _ _)
  exact (codec.readBytes_eq (ba := (c.acctOrEmpty (metas[j]'hj).key).data) hSp
    fun idx hidx => (hInfo.2.2.2.2.2.2.2.2.2 idx (by omega)).symm).symm

private theorem applyGov_commit_slot {T : Type} (codec : TypedStructCodec T) {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (h0lt : 0 < metas.length) (h2lt : 2 < metas.length)
    (h3lt : 3 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ h2lt)).isDup = false)
    (hnd3 : ((txAccSpecs c metas sg)[3]'((txAccSpecs_length c metas sg).symm ▸ h3lt)).isDup = false)
    (hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = IncentiveConfig.size.toNat)
    (hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = AppliedProposal.size.toNat)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hWrMeta : metaIsWritable metas (metas[j]'hj).key = true)
    (hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = codec.size.toNat)
    (hLenJ : (serializeTx c metas sg ix pid).readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = codec.size)
    (hWr : WritesOnly (serializeTx c metas sg ix pid) sPost
      [(AccountView.dataPtr (slotOf c metas sg 0), IncentiveConfig.size),
       (AccountView.dataPtr (slotOf c metas sg 2), AppliedProposal.size),
       (AccountView.dataPtr (slotOf c metas sg 3), IncentiveTarget.size)]) :
    codec.readBytes ((commitTx c metas sg sPost).acctOrEmpty (metas[j]'hj).key).data =
      codec.read sPost (AccountView.dataPtr (slotOf c metas sg j)) := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hCommit := commitTx_writable_at_slot c metas sg sPost hWrMeta hj rfl hndj
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp : SpanValid (AccountView.dataPtr (slotOf c metas sg j)) codec.size :=
    ⟨by omega, by
      rw [hPD]
      omega⟩
  have hLenPost := (applyGov_slot_dataLen_preserved_ne3 hB h0lt h2lt h3lt hnd0 hnd2 hnd3 hSz0 hSz2
    hj hndj hWr).trans hLenJ
  unfold Chain.acctOrEmpty
  rw [hCommit]
  exact codec.readBytes_eq hSp fun idx hidx =>
    readChainAcctFromSlot_byte sPost (metas[j]'hj).key (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)
      (c.acctOrEmpty (metas[j]'hj).key).executable idx (by
        change idx < (sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset)).toNat
        rw [hLenPost]
        exact hidx)

/-- Lifts compiled `IncentivesModule.dispatch` Op 4 (`actionKind = 2`) through
    `incentives_applyGov_cpi_free_timelocked_and_schedule_immutable` and `commitTx`. -/
theorem applyGov_commit_rate {incProg incCfgKey : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hM0 : metas[0]?.map TxAccMeta.key = some incCfgKey)
    (hTgtNonDup : ∀ h3 : 3 < metas.length,
      ((txAccSpecs c metas sg)[3]'((txAccSpecs_length c metas sg).symm ▸ h3)).isDup = false)
    (hOp4 : byteArrayRead ix 0 = 4)
    (hDisp : IncentivesModule.dispatch ACC_MEM_LO (serializeTx c metas sg ix incProg) = .ok () sPost)
    (hKind2 : ∀ h1 : 1 < metas.length, (propRecord c (metas[1]'h1).key).actionKind = 2) :
    let sPre := serializeTx c metas sg ix incProg
    let c' := commitTx c metas sg sPost
    CpiHandlerFree (IncentivesModule.handleApplyGovProposal ACC_MEM_LO) ∧
    ∃ (h1 : 1 < metas.length) (h2 : 2 < metas.length) (h3 : 3 < metas.length),
      let propKey := (metas[1]'h1).key
      let appliedKey := (metas[2]'h2).key
      let targetKey := (metas[3]'h3).key
      let cfgV := slotOf c metas sg 0
      let applied := slotOf c metas sg 2
      let target := slotOf c metas sg 3
      let cRec := IncentiveConfig.readBytes (c.acctOrEmpty incCfgKey).data
      let cRec' := IncentiveConfig.readBytes (c'.acctOrEmpty incCfgKey).data
      let pRec := propRecord c propKey
      let cur := currentEpoch sPre cfgV
      (AppliedProposal.readBytes (c'.acctOrEmpty appliedKey).data).applied = 1 ∧
      GovStep cRec cRec' (IncentiveTarget.read sPre (AccountView.dataPtr target)) pRec cur ∧
      GovSafe cRec cRec' cur ∧
      (pRec.actionKind = 0 → weightOf (IncentiveTarget.readBytes (c'.acctOrEmpty targetKey).data) =
        ⟨0, pRec.newValue, cur + cRec.activationDelayEpochs⟩) ∧
      (pRec.actionKind = 1 → weightOf (IncentiveTarget.readBytes (c'.acctOrEmpty targetKey).data) =
        (weightOf (IncentiveTarget.readBytes (c.acctOrEmpty targetKey).data)).apply
          cur cRec.activationDelayEpochs pRec.newValue) ∧
      WritesOnly sPre sPost [(AccountView.dataPtr cfgV, IncentiveConfig.size),
        (AccountView.dataPtr applied, AppliedProposal.size),
        (AccountView.dataPtr target, IncentiveTarget.size)] := by
  obtain ⟨-, hRoute⟩ := incOpPrefix_serializeTx hB hDisp
  rw [hOp4] at hRoute
  have hApply : handleApplyGovProposal ACC_MEM_LO (serializeTx c metas sg ix incProg) = .ok () sPost := by
    simpa [incRoute] using hRoute
  have hLo : 249 ≤ (serializeTx c metas sg ix incProg).stackSp.toNat :=
    show 249 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix incProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨hCpiFree, n, cfgV, ixS, pidV, propV, applied, target, hp, hc1, hc2, hc3, hApp⟩ :=
    incentives_applyGov_cpi_free_timelocked_and_schedule_immutable ACC_MEM_LO _ sPost hLo hHi hApply
  have hApply2 := hApply
  unfold handleApplyGovProposal applyDeadlineSlot checkRec checkSized checkPdaKey
    AccountView.requireNonDup at hApply2
  simp only [bind_assoc] at hApply2
  svm_symexec hApply2
  cases hp.symm.trans hparse
  cases hc1.symm.trans hcursor
  cases hc2.symm.trans hcursor_1
  cases hc3.symm.trans hcursor_2
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
  have ⟨h0lt, h1lt, h2lt, h3lt⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧
      3 < metas.length := ⟨by omega, by omega, by omega, by omega⟩
  have h0Eq : (metas[0]'h0lt).key = incCfgKey := by
    rw [List.getElem?_eq_getElem h0lt] at hM0
    exact Option.some.inj hM0
  rw [ha0] at hcursor hreq_1 hreq_3 hreq_5 hApp
  have ha1 : propV = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : applied = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have ha3 : target = slotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hcursor_2
  subst ha3
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_6
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_7
  have hnd3 := hTgtNonDup h3lt
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSz1 := slot_size_of_read hB h1lt hnd1 hreq_12
  have hSz2 := slot_size_of_read hB h2lt hnd2 hreq_10
  have hInfo0 := serializeTx_slot_info c metas sg ix incProg hB h0lt hnd0
  have hInfo2 := serializeTx_slot_info c metas sg ix incProg hB h2lt hnd2
  have hPreCfg : IncentiveConfig.read _ _ = IncentiveConfig.readBytes (c.acctOrEmpty (metas[0]'h0lt).key).data :=
    read_slot_struct_pre (svm_codec IncentiveConfig) (pid := incProg) hB h0lt hnd0 hSz0
  have hPreProp : GovProposal.read _ _ = GovProposal.readBytes (c.acctOrEmpty (metas[1]'h1lt).key).data :=
    read_slot_struct_pre (svm_codec GovProposal) (pid := incProg) hB h1lt hnd1 hSz1
  have hGeo := applyGov_geometry (pid := incProg) hB h0lt h2lt h3lt hnd0 hnd2 hnd3
  obtain ⟨hMark, hStep, hSafe, _, _, hWr⟩ := hApp.2.2.2.2.2.2.2.2.2.2.2.2 hGeo
  have hPostCfg := applyGov_commit_slot (svm_codec IncentiveConfig) (pid := incProg) hB h0lt h2lt h3lt
    hnd0 hnd2 hnd3 hSz0 hSz2 h0lt hnd0 (hInfo0.2.2.2.2.2.2.2.2.1.mp hreq_5) hSz0 hreq_3 hWr
  have hPostApp := applyGov_commit_slot (svm_codec AppliedProposal) (pid := incProg) hB h0lt h2lt h3lt
    hnd0 hnd2 hnd3 hSz0 hSz2 h2lt hnd2 (hInfo2.2.2.2.2.2.2.2.2.1.mp hreq_8) hSz2 hreq_10 hWr
  rw [h0Eq] at hPostCfg
  rw [hPreCfg, h0Eq] at hStep hSafe
  rw [← (show IncentiveConfig.readBytes _ = IncentiveConfig.read _ _ from hPostCfg)] at hStep hSafe
  rw [hPreProp] at hStep
  have hk2 := hKind2 h1lt
  exact ⟨hCpiFree, h1lt, h2lt, h3lt,
    (show AppliedProposal.readBytes _ = AppliedProposal.read _ _ from hPostApp) ▸ hMark, hStep, hSafe,
    fun h0 => absurd (hk2.symm.trans h0) (by decide),
    fun h1 => absurd (hk2.symm.trans h1) (by decide), hWr⟩

end Percolator.Verify.AbstractGovToIncPack

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovToIncPack."
