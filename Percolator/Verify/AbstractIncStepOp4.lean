import Percolator.Verify.AbstractIncStepCfgTail

/-! # Incentives Safety Step for Op `4` (`ApplyGovProposal`) -/

namespace Percolator.Verify.AbstractIncStepOp4

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDrainFrame
open Percolator.Verify.TypedIncCfgPrefix Percolator.Verify.AbstractIncStepCfgTail

private def applyPre (input : Ptr) :
    SolanaM (AccountView × AccountView × AccountView × Ptr × UInt8 × UInt8 ×
      UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
      UInt64 × UInt64 × Bool) := do
  let (n, cfg, _, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let prop ← AccountView.nextCursor cfg
  let applied ← AccountView.nextCursor prop
  let target ← AccountView.nextCursor applied
  checkRec cfg progId IncentiveConfig.size INC_CFG_MAGIC
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  AccountView.requireNonDup prop IErr.notGovernance
  checkSized applied progId AppliedProposal.size
  let cData := AccountView.dataPtr cfg
  let pData := AccountView.dataPtr prop
  let aData := AccountView.dataPtr applied
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr prop) (cData + IncentiveConfig.govProgramOff))
    IErr.notGovernance
  SolanaM.require ((← AccountView.dataLen prop) == GovProposal.size) IErr.notGovernance
  SolanaM.require ((← GovProposal.get_magic pData) == GOV_PROP_MAGIC) IErr.notGovernance
  SolanaM.require (← pubkeyEq (pData + GovProposal.realmOff) (cData + IncentiveConfig.govRealmOff))
    IErr.notGovernance
  SolanaM.require ((← GovProposal.get_passed pData) == 1) IErr.notPassed
  let actionKind ← GovProposal.get_actionKind pData
  let targetKind ← GovProposal.get_targetKind pData
  let newValue ← GovProposal.get_newValue pData
  let proposalId ← GovProposal.get_proposalId pData
  let votingEndSlot ← GovProposal.get_votingEndSlot pData
  let epochLen ← IncentiveConfig.get_epochLenSlots cData
  let genesis ← IncentiveConfig.get_genesisSlot cData
  let delay ← IncentiveConfig.get_activationDelayEpochs cData
  let maxTargets ← IncentiveConfig.get_maxTargets cData
  let count ← IncentiveConfig.get_targetCount cData
  let active ← IncentiveConfig.get_activeMintBps cData
  let pending ← IncentiveConfig.get_pendingMintBps cData
  let activate ← IncentiveConfig.get_pendingMintActivateEpoch cData
  let appliedFlag ← AppliedProposal.get_applied aData
  checkPdaKey applied progId TAG_INC_APPLIED (AccountView.keyPtr cfg) (AccountView.keyPtr prop) 32
  if actionKind == 0 then
    checkPdaKey target progId TAG_INC_TARGET (AccountView.keyPtr cfg) (pData + GovProposal.targetKeyOff) 32
  let nowSlot ← getClockSlot
  let deadline ← applyDeadlineSlot votingEndSlot delay epochLen
  SolanaM.require (appliedFlag == 0) IErr.alreadyApplied
  SolanaM.require (epochLen > 0 && nowSlot >= genesis) IErr.epochNotOpen
  SolanaM.require (delay >= 1 && newValue <= IncentivesModule.BPS_DEN) IErr.badParams
  SolanaM.require (nowSlot < deadline) IErr.proposalExpired
  let currentEpoch := (nowSlot - genesis) / epochLen
  let graceOver := (nowSlot - genesis) % epochLen >= submitGraceSlots epochLen
  let activateEpoch ← checkedAdd64 currentEpoch delay
  AppliedProposal.set_magic aData INC_APPLIED_MAGIC
  AppliedProposal.set_applied aData 1
  AppliedProposal.copy_cfg aData (AccountView.keyPtr cfg)
  AppliedProposal.copy_proposalKey aData (AccountView.keyPtr prop)
  AppliedProposal.set_proposalId aData proposalId
  return (cfg, prop, target, progId, actionKind, targetKind, newValue, proposalId,
    maxTargets, count, active, pending, activate, currentEpoch, activateEpoch, 0, graceOver)

private theorem handleApplyGov_eq (input : Ptr) (s : SvmState) :
    handleApplyGovProposal input s =
      (applyPre input >>= fun r =>
        let (cfg, prop, target, progId, actionKind, targetKind, newValue, proposalId,
          maxTargets, count, active, pending, activate, currentEpoch, activateEpoch, _, graceOver) := r
        let cData := AccountView.dataPtr cfg
        let pData := AccountView.dataPtr prop
        if actionKind == 0 then
          applyAddTarget cfg target progId pData count maxTargets newValue activateEpoch proposalId targetKind
        else if actionKind == 1 then
          applySetWeight cfg target progId pData newValue currentEpoch activateEpoch proposalId graceOver
        else if actionKind == 2 then do
          SolanaM.require (promotable activate currentEpoch graceOver) IErr.graceOpen
          IncentiveConfig.set_activeMintBps cData (effValue active pending activate currentEpoch)
          IncentiveConfig.set_pendingMintBps cData newValue
          IncentiveConfig.set_pendingMintActivateEpoch cData activateEpoch
          IncentiveConfig.set_pendingMintPropId cData proposalId
        else
          SolanaM.fail IErr.badParams) s := by
  unfold handleApplyGovProposal applyPre
  have hIf : ∀ {α β : Type} (p : Prop) [Decidable p] (m1 m2 : SolanaM α) (f : α → SolanaM β),
      ((if p then m1 else m2) >>= f) = if p then (m1 >>= f) else (m2 >>= f) := fun p _ m1 m2 f => by
    by_cases hp : p
    · simp only [hp, ↓reduceIte]
    · simp only [hp, ↓reduceIte]
  have hPure : ∀ {α β : Type} (a : α) (f : α → SolanaM β), (pure a >>= f) = f a := fun _ _ => rfl
  simp only [bind_assoc, hIf, hPure]

theorem op4_applyGov_safety_step {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleApplyGovProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    IncCfgLive cfg c' ∧
    splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
    IncPoolsSafe cfg c' ∧
    (∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∧
    (∀ k, (c.acctOrEmpty k).data.size = 160 ∨ (c'.acctOrEmpty k).data.size = 160 →
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) ∧
    IncPoolFrozen cfg c c' := by
  rw [handleApplyGov_eq] at hOk
  obtain ⟨r, sMid, hPre, hTail⟩ := (bind_ok_iff ..).mp hOk
  rcases r with ⟨cfgA, propA, targetA, progId, actionKind, targetKind, newValue, proposalId,
    maxTargets, count, active, pending, activate, currentEpoch, activateEpoch, z0, graceOver⟩
  have hPreInfo : cfgA = slotOf c metas sg 0 ∧
      ∃ (h0lt : 0 < metas.length) (h2lt : 2 < metas.length) (h3lt : 3 < metas.length),
        targetA = slotOf c metas sg 3 ∧
        ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false ∧
        ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ h2lt)).isDup = false ∧
        (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208 ∧
        (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 80 ∧
        SymExec.SymFrame (fun x => inSpan (AccountView.dataPtr (slotOf c metas sg 2)) 80 x)
          (serializeTx c metas sg ix cfg.incProg) sMid := by
    have hLo : 250 ≤ (serializeTx c metas sg ix cfg.incProg).stackSp.toNat :=
      show 250 ≤ STACK_MEM_HI.toNat by decide
    have hHi : (serializeTx c metas sg ix cfg.incProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
    unfold applyPre applyDeadlineSlot checkRec checkSized checkPdaKey AccountView.requireNonDup at hPre
    simp only [bind_assoc] at hPre
    svm_symexec +split hPre
    all_goals
      cases hret
      rcases v with ⟨n0, a0, ix0, pid0⟩
      obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
      have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
      have h0lt : 0 < metas.length := by omega
      have h1lt : 1 < metas.length := by omega
      have h2lt : 2 < metas.length := by omega
      have h3lt : 3 < metas.length := by omega
      subst ha0
      have ha1 : propA = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
      subst ha1
      have ha2 : applied = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
      subst ha2
      have ha3 : targetA = slotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hcursor_2
      subst ha3
      have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
      have hnd2 := nonDup_of_mem_marker hB h2lt hreq_7
      have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
      have hSz2 := slot_size_of_read hB h2lt hnd2 hreq_10
      have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
      have hHi2 : (slotOf c metas sg 2).toNat + 88 + AppliedProposal.size.toNat +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz2 ▸ hInfo2.2.1
      refine ⟨rfl, h0lt, h2lt, h3lt, rfl, hnd0, hnd2, hSz0, hSz2,
        ⟨fun x hx => hframe.mem x fun hb => hb.elim (fun h1 => hx (Or.inl h1)) (fun hw => hx (Or.inr ?_)),
         hframe.spLe, hframe.slotEq⟩⟩
      rcases hw with (((w | w) | w) | w) | w
      all_goals exact field_wspan_in_data (sz := AppliedProposal.size) hHi2 (by decide) w
  obtain ⟨rfl, h0lt, h2lt, h3lt, rfl, hnd0, hnd2, hSz0, hSz2, hFrMid⟩ := hPreInfo
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0
  have hHi0 : (slotOf c metas sg 0).toNat + 88 + IncentiveConfig.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have h' : (slotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
    have : IncentiveConfig.size.toNat = 208 := rfl
    omega
  have h80 : UInt64.ofNat (c.acctOrEmpty (metas[2]'h2lt).key).data.size = AppliedProposal.size := by
    rw [hSz2]
    rfl
  dsimp only at hTail
  by_cases hk0 : actionKind == 0
  · simp only [hk0, ↓reduceIte] at hTail
    unfold applyAddTarget checkSized AccountView.requireNonDup at hTail
    simp only [bind_assoc] at hTail
    svm_symexec hTail
    obtain ⟨hnd3, hSz3⟩ := target_nonDup_size_after_applied hB h2lt h3lt hnd2 hSz2 hFrMid (fun _ h => h) hreq hreq_3
    have hInfo3 := serializeTx_slot_info c metas sg ix cfg.incProg hB h3lt hnd3
    have hHi3 : (slotOf c metas sg 3).toNat + 88 + IncentiveTarget.size.toNat +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
      have h' : (slotOf c metas sg 3).toNat + 88 + (c.acctOrEmpty (metas[3]'h3lt).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo3.2.1
      have : IncentiveTarget.size.toNat = 144 := rfl
      omega
    have h144 : UInt64.ofNat (c.acctOrEmpty (metas[3]'h3lt).key).data.size = IncentiveTarget.size := by
      rw [hSz3]
      rfl
    have hComp := SymExec.SymFrame.trans hFrMid hframe
    refine finish_cfg_tail_frame hC hPS hB h0lt hnd0 hSz0 hComp fun x hw => ?_
    rcases hw with hA | hT
    · exact Or.inr ⟨2, h2lt, hnd2, Or.inl hSz2, h80.symm ▸ hA⟩
    · rcases hT with ((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w
      · exact Or.inr ⟨3, h3lt, hnd3, Or.inr hSz3, h144.symm ▸ field_wspan_in_data hHi3 (by decide) w⟩
      · exact Or.inr ⟨3, h3lt, hnd3, Or.inr hSz3, h144.symm ▸ field_wspan_in_data hHi3 (by decide) w⟩
      · exact Or.inr ⟨3, h3lt, hnd3, Or.inr hSz3, h144.symm ▸ field_wspan_in_data hHi3 (by decide) w⟩
      · exact Or.inr ⟨3, h3lt, hnd3, Or.inr hSz3, h144.symm ▸ field_wspan_in_data hHi3 (by decide) w⟩
      · exact Or.inr ⟨3, h3lt, hnd3, Or.inr hSz3, h144.symm ▸ field_wspan_in_data hHi3 (by decide) w⟩
      · exact Or.inr ⟨3, h3lt, hnd3, Or.inr hSz3, h144.symm ▸ field_wspan_in_data hHi3 (by decide) w⟩
      · exact Or.inr ⟨3, h3lt, hnd3, Or.inr hSz3, h144.symm ▸ field_wspan_in_data hHi3 (by decide) w⟩
      · exact Or.inr ⟨3, h3lt, hnd3, Or.inr hSz3, h144.symm ▸ field_wspan_in_data hHi3 (by decide) w⟩
      · exact Or.inr ⟨3, h3lt, hnd3, Or.inr hSz3, h144.symm ▸ field_wspan_in_data hHi3 (by decide) w⟩
      · exact Or.inr ⟨3, h3lt, hnd3, Or.inr hSz3, h144.symm ▸ field_wspan_in_data hHi3 (by decide) w⟩
      · exact Or.inl (cfg_wspan_tail hHi0 (by decide) (by decide) w)
      · exact Or.inl (cfg_wspan_tail hHi0 (by decide) (by decide) w)
  · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hTail
    by_cases hk1 : actionKind == 1
    · simp only [hk1, ↓reduceIte] at hTail
      unfold applySetWeight checkRec AccountView.requireNonDup at hTail
      simp only [bind_assoc] at hTail
      svm_symexec hTail
      obtain ⟨hnd3, hSz3⟩ :=
        target_nonDup_size_after_applied hB h2lt h3lt hnd2 hSz2 hFrMid (fun _ h => h) hreq hreq_2
      have hInfo3 := serializeTx_slot_info c metas sg ix cfg.incProg hB h3lt hnd3
      have hHi3 : (slotOf c metas sg 3).toNat + 88 + IncentiveTarget.size.toNat +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
        have h' : (slotOf c metas sg 3).toNat + 88 + (c.acctOrEmpty (metas[3]'h3lt).key).data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo3.2.1
        have : IncentiveTarget.size.toNat = 144 := rfl
        omega
      have h144 : UInt64.ofNat (c.acctOrEmpty (metas[3]'h3lt).key).data.size = IncentiveTarget.size := by
        rw [hSz3]
        rfl
      have hComp := SymExec.SymFrame.trans hFrMid hframe
      refine finish_cfg_tail_frame hC hPS hB h0lt hnd0 hSz0 hComp fun x hw => ?_
      rcases hw with hA | hT
      · exact Or.inr ⟨2, h2lt, hnd2, Or.inl hSz2, h80.symm ▸ hA⟩
      · rcases hT with (((w | w) | w) | w) | w
        · exact Or.inr ⟨3, h3lt, hnd3, Or.inr hSz3, h144.symm ▸ field_wspan_in_data hHi3 (by decide) w⟩
        · exact Or.inr ⟨3, h3lt, hnd3, Or.inr hSz3, h144.symm ▸ field_wspan_in_data hHi3 (by decide) w⟩
        · exact Or.inr ⟨3, h3lt, hnd3, Or.inr hSz3, h144.symm ▸ field_wspan_in_data hHi3 (by decide) w⟩
        · exact Or.inr ⟨3, h3lt, hnd3, Or.inr hSz3, h144.symm ▸ field_wspan_in_data hHi3 (by decide) w⟩
        · exact Or.inl (cfg_wspan_tail hHi0 (by decide) (by decide) w)
    · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hTail
      by_cases hk2 : actionKind == 2
      · simp only [hk2, ↓reduceIte] at hTail
        svm_symexec hTail
        have hComp := SymExec.SymFrame.trans hFrMid hframe
        refine finish_cfg_tail_frame hC hPS hB h0lt hnd0 hSz0 hComp fun x hw => ?_
        rcases hw with hA | hT
        · exact Or.inr ⟨2, h2lt, hnd2, Or.inl hSz2, h80.symm ▸ hA⟩
        · rcases hT with ((w | w) | w) | w
          all_goals exact Or.inl (cfg_wspan_tail hHi0 (by decide) (by decide) w)
      · simp only [hk2, Bool.false_eq_true, ↓reduceIte] at hTail
        cases hTail

end Percolator.Verify.AbstractIncStepOp4

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncStepOp4."
