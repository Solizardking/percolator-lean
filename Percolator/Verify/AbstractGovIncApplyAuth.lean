import Percolator.Verify.AbstractGovPropAuthTrace
import Percolator.Verify.AbstractGovIncApplyTgt

/-!
# Universal Governance → Incentives Op-4 (`ApplyGovProposal`) Authorization

Proves `compiled_gov_proposal_to_incentives_apply_authorized`: for ANY succeeding compiled
`IncentivesModule.dispatch` Op 4 (`ApplyGovProposal`) on ANY `CompiledGovTrace`-reachable state
(`actionKind ∈ {0, 1, 2}`), proves genuine `PropFinalizeWitness`, `AppliedProposal`, `GovStep`,
`GovSafe`, BOTH target-weight updates (`actionKind = 0` and `actionKind = 1`), rate update
(`actionKind = 2`), and `WritesOnly`.
-/

namespace Percolator.Verify.AbstractGovIncApplyAuth

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.AbstractGovernanceSpecs Percolator.Verify.AbstractIncentivesSpecs
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.AbstractGovToIncDefs
open Percolator.Verify.AbstractGovToIncPack Percolator.Verify.AbstractGovSafetyTrace
open Percolator.Verify.AbstractGovPropAuthBase Percolator.Verify.AbstractGovPropAuthTrace
open Percolator.Verify.AbstractGovIncApplyTgt

/-- **End-to-End Governance → Incentives Proposal-Execution Authorization (All `actionKind ∈ {0, 1, 2}`)**:
    When compiled `IncentivesModule.dispatch` Op 4 (`byteArrayRead ix 0 = 4`) succeeds on a chain
    state `c` reached from genesis by `CompiledGovTrace`, using a governance proposal `metas[1]`
    bound to `cfg`, and commits `c' := commitTx c metas sg sPost`:
    1. `handleApplyGovProposal` is strictly CPI-free (`CpiHandlerFree`),
    2. `metas[1]` is a live non-veto proposal (`actionKind ∈ {0, 1, 2}`, `passed = 1`) carrying a
       genuine `PropFinalizeWitness` for its exact executed payload, and
    3. `ApplyGeometry` is discharged so `c'` exposes the `AppliedProposal` replay mark, validated
       `GovStep`, `GovSafe` (preserving `Frozen` birth parameters), both target-weight update
       equations (`actionKind = 0` and `actionKind = 1`), and the `WritesOnly` frame. -/
theorem compiled_gov_proposal_to_incentives_apply_authorized {cfg : GovRealmCfg}
    {incProg incCfgKey : Pubkey} {c0 c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hGen : GovGenesis cfg c0) (hPGen : GovPropGenesis cfg c0)
    (hTr : CompiledGovTrace cfg c0 c) (hB : AgaveTxBounds c metas sg ix)
    (hM0 : metas[0]?.map TxAccMeta.key = some incCfgKey)
    (hCfgGov : (IncentiveConfig.readBytes (c.acctOrEmpty incCfgKey).data).govProgram = cfg.govProg)
    (hCfgRealm : (IncentiveConfig.readBytes (c.acctOrEmpty incCfgKey).data).govRealm = cfg.realmKey)
    (hTgtNonDup : ∀ h3 : 3 < metas.length,
      ((txAccSpecs c metas sg)[3]'((txAccSpecs_length c metas sg).symm ▸ h3)).isDup = false)
    (hOp4 : byteArrayRead ix 0 = 4)
    (hDisp : IncentivesModule.dispatch ACC_MEM_LO
      (serializeTx c metas sg ix incProg) = .ok () sPost) :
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
      GovPropLive cfg propKey c ∧
      pRec.passed = 1 ∧
      (pRec.actionKind = 0 ∨ pRec.actionKind = 1 ∨ pRec.actionKind = 2) ∧
      PropFinalizeWitness cfg c0 propKey (propPayload pRec) ∧
      (AppliedProposal.readBytes (c'.acctOrEmpty appliedKey).data).applied = 1 ∧
      GovStep cRec cRec' (IncentiveTarget.read sPre (AccountView.dataPtr target)) pRec cur ∧
      GovSafe cRec cRec' cur ∧
      (pRec.actionKind = 0 →
        weightOf (IncentiveTarget.readBytes (c'.acctOrEmpty targetKey).data) =
          ⟨0, pRec.newValue, cur + cRec.activationDelayEpochs⟩) ∧
      (pRec.actionKind = 1 →
        weightOf (IncentiveTarget.readBytes (c'.acctOrEmpty targetKey).data) =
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
  have hInfo1 := serializeTx_slot_info c metas sg ix incProg hB h1lt hnd1
  have hInfo2 := serializeTx_slot_info c metas sg ix incProg hB h2lt hnd2
  have hPreCfg : IncentiveConfig.read (serializeTx c metas sg ix incProg)
      (AccountView.dataPtr (slotOf c metas sg 0)) =
      IncentiveConfig.readBytes (c.acctOrEmpty (metas[0]'h0lt).key).data :=
    read_slot_struct_pre (svm_codec IncentiveConfig) (pid := incProg) hB h0lt hnd0 hSz0
  have hPreProp : GovProposal.read (serializeTx c metas sg ix incProg)
      (AccountView.dataPtr (slotOf c metas sg 1)) = propRecord c (metas[1]'h1lt).key :=
    govProp_pre_read_from_slot (pid := incProg) hB h1lt hnd1 hSz1
  have hLive1 : GovPropLive cfg (metas[1]'h1lt).key c :=
    ⟨by rw [← hInfo1.2.2.2.2.1, hApp.1, hPreCfg, h0Eq]
        exact hCfgGov, hSz1, hPreProp ▸ hApp.2.1,
     by rw [← hPreProp, hApp.2.2.1, hPreCfg, h0Eq]
        exact hCfgRealm⟩
  have hP1 : (propRecord c (metas[1]'h1lt).key).passed = 1 := hPreProp ▸ hApp.2.2.2.1
  have hKind012 : (propRecord c (metas[1]'h1lt).key).actionKind = 0 ∨
      (propRecord c (metas[1]'h1lt).key).actionKind = 1 ∨
      (propRecord c (metas[1]'h1lt).key).actionKind = 2 := by
    rw [← hPreProp]
    have hK : (serializeTx c metas sg ix incProg).readU8
        (AccountView.dataPtr (slotOf c metas sg 1) + GovProposal.actionKindOff) =
        (GovProposal.read (serializeTx c metas sg ix incProg)
          (AccountView.dataPtr (slotOf c metas sg 1))).actionKind := rfl
    split at hApply2
    · rename_i h0
      exact Or.inl (hK ▸ beq_iff_eq.mp h0)
    · split at hApply2
      · rename_i h1
        exact Or.inr (Or.inl (hK ▸ beq_iff_eq.mp h1))
      · split at hApply2
        · rename_i h2
          exact Or.inr (Or.inr (hK ▸ beq_iff_eq.mp h2))
        · have hSp1Lo : 41 ≤ s₁.stackSp.toNat := by
            have := hstack.1
            have hD : 249 ≤ STACK_MEM_HI.toNat := by decide
            omega
          have hSp1Hi : s₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
            have := hstack.2
            omega
          svm_symexec hApply2
          cases hApply2
  have hNV1 : (propRecord c (metas[1]'h1lt).key).actionKind ≠ 3 := fun h3 => by
    rcases hKind012 with h | h | h
    all_goals exact absurd (h.symm.trans h3) (by decide)
  have hWit := compiled_gov_trace_proposal_passed_authorized hWf hGen hPGen hTr hLive1 hNV1 hP1
  have hGeo := applyGov_geometry (pid := incProg) hB h0lt h2lt h3lt hnd0 hnd2 hnd3
  obtain ⟨hMark, hStep, hSafe, hAddW, hSetW, hWr⟩ := hApp.2.2.2.2.2.2.2.2.2.2.2.2 hGeo
  have hPostCfg : IncentiveConfig.readBytes ((commitTx c metas sg sPost).acctOrEmpty (metas[0]'h0lt).key).data =
      IncentiveConfig.read sPost (AccountView.dataPtr (slotOf c metas sg 0)) :=
    applyGov_commit_slot (svm_codec IncentiveConfig) (pid := incProg) hB h0lt h2lt h3lt
      hnd0 hnd2 hnd3 hSz0 hSz2 h0lt hnd0 (hInfo0.2.2.2.2.2.2.2.2.1.mp hreq_5) hSz0 hreq_3 hWr
  have hPostApp : AppliedProposal.readBytes ((commitTx c metas sg sPost).acctOrEmpty (metas[2]'h2lt).key).data =
      AppliedProposal.read sPost (AccountView.dataPtr (slotOf c metas sg 2)) :=
    applyGov_commit_slot (svm_codec AppliedProposal) (pid := incProg) hB h0lt h2lt h3lt
      hnd0 hnd2 hnd3 hSz0 hSz2 h2lt hnd2 (hInfo2.2.2.2.2.2.2.2.2.1.mp hreq_8) hSz2 hreq_10 hWr
  have hTgtCommit :
      (propRecord c (metas[1]'h1lt).key).actionKind = 0 ∨
        (propRecord c (metas[1]'h1lt).key).actionKind = 1 →
      IncentiveTarget.readBytes ((commitTx c metas sg sPost).acctOrEmpty (metas[3]'h3lt).key).data =
        IncentiveTarget.read sPost (AccountView.dataPtr (slotOf c metas sg 3)) ∧
      IncentiveTarget.read (serializeTx c metas sg ix incProg) (AccountView.dataPtr (slotOf c metas sg 3)) =
        IncentiveTarget.readBytes (c.acctOrEmpty (metas[3]'h3lt).key).data := fun hK01 => by
    obtain ⟨hWr3, hSz3⟩ := applyGov_target_wrt_and_size hB h1lt h3lt hnd3 hApply
      (by rcases hK01 with h | h
          · exact Or.inl (hPreProp ▸ h)
          · exact Or.inr (hPreProp ▸ h))
    have hInfo3 := serializeTx_slot_info c metas sg ix incProg hB h3lt hnd3
    have hLen3 : (serializeTx c metas sg ix incProg).readU64
        (slotOf c metas sg 3 + ABI.accDataLenOffset) = IncentiveTarget.size := by
      change (serializeTx c metas sg ix incProg).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3 + ABI.accDataLenOffset) = IncentiveTarget.size
      rw [hInfo3.2.2.2.2.2.2.1, hSz3]
      rfl
    exact ⟨applyGov_commit_slot (svm_codec IncentiveTarget) (pid := incProg) hB h0lt h2lt h3lt
        hnd0 hnd2 hnd3 hSz0 hSz2 h3lt hnd3 hWr3 hSz3 hLen3 hWr,
      read_slot_struct_pre (svm_codec IncentiveTarget) (pid := incProg) hB h3lt hnd3 hSz3⟩
  rw [h0Eq] at hPostCfg
  rw [hPreCfg, h0Eq] at hStep hSafe hAddW hSetW
  rw [← hPostCfg] at hStep hSafe
  rw [hPreProp] at hStep hAddW hSetW
  exact ⟨hCpiFree, h1lt, h2lt, h3lt, hLive1, hP1, hKind012, hWit, hPostApp ▸ hMark, hStep, hSafe,
    fun h0 => (hTgtCommit (Or.inl h0)).1 ▸ hAddW h0,
    fun h1 => (hTgtCommit (Or.inr h1)).1 ▸ (hTgtCommit (Or.inr h1)).2 ▸ hSetW h1, hWr⟩

end Percolator.Verify.AbstractGovIncApplyAuth

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovIncApplyAuth."
