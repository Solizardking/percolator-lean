import Percolator.Verify.TypedGovPropAuthStepA2
import Percolator.Verify.TypedGovPropAuthStepA3
import Percolator.Verify.TypedGovPropAuthStepB1
import Percolator.Verify.TypedGovPropAuthStepB2
import Percolator.Verify.TypedGovPropAuthStepB3
import Percolator.Verify.TypedGovPropAuthStepB4
import Percolator.Verify.TypedGovIncApplyPack

/-!
# Compiled Governance Proposal-Action Authorization & Veto-Terminality Over Traces

Composes all 11 opcodes (`0..10`) of compiled `GovernanceModule.dispatch` over `CompiledGovTrace`
and links passed governance proposals directly into compiled `IncentivesModule.dispatch` Op 4
(`ApplyGovProposal`) + `commitTx` with `ApplyGeometry` discharged (`GovStep`, `GovSafe`,
target-weight updates, and `WritesOnly`).
-/

namespace Percolator.Verify.TypedGovPropAuthTrace

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovDispatchStep Percolator.Verify.TypedGovSafetyTrace
open Percolator.Verify.TypedGovPropAuthStepA Percolator.Verify.TypedGovPropAuthStepA2
open Percolator.Verify.TypedGovPropAuthStepA3 Percolator.Verify.TypedGovPropAuthStepB1
open Percolator.Verify.TypedGovPropAuthStepB2 Percolator.Verify.TypedGovPropAuthStepB3
open Percolator.Verify.TypedGovPropAuthStepB4 Percolator.Verify.TypedGovIncApplyCommit
open Percolator.Verify.TypedGovIncApplyPack

/-- **Master 11-Opcode Compiled `GovernanceModule.dispatch` Proposal-Authorization Step**. -/
theorem gov_dispatch_prop_auth_step {cfg : GovRealmCfg} {c0 c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hR : GovRealmLive cfg c) (hTr : CompiledGovTrace cfg c0 c)
    (hInv : PropAuthInv cfg c0 c) (hB : AgaveTxBounds c metas sg ix)
    (hDisp : GovernanceModule.dispatch ACC_MEM_LO
      (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    PropAuthInv cfg c0 c' ∧ VetoTerminalStep cfg c c' := by
  obtain ⟨_, hRoute⟩ := govOpPrefix_serializeTx hB hDisp
  rcases route_cases hRoute with
    ⟨-, hOp⟩ | ⟨-, hOp⟩ | ⟨-, hOp⟩ | ⟨-, hOp⟩ | ⟨-, hOp⟩ | ⟨-, hOp⟩ |
    ⟨-, hOp⟩ | ⟨-, hOp⟩ | ⟨-, hOp⟩ | ⟨-, hOp⟩ | ⟨-, hOp⟩
  · exact op0_prop_auth_step hInv hB hOp
  · exact op1_prop_auth_step hR hInv hB hOp
  · exact op2_prop_auth_step hR hInv hB hOp
  · exact op3_prop_auth_step hInv hB hOp
  · exact op4_prop_auth_step hInv hB hOp
  · exact op5_prop_auth_step hR hTr hInv hB hDisp hOp
  · exact op6_prop_auth_step hWf hInv hB hOp
  · exact op7_prop_auth_step hInv hB hOp
  · exact op8_prop_auth_step hInv hB hOp
  · exact op9_prop_auth_step hInv hB hOp
  · exact op10_prop_auth_step hInv hB hOp

/-- Genesis precondition for proposal authorization: no pre-passed non-veto proposals exist at `c0`
    (every live non-veto proposal starts with `passed = 0`). -/
def GovPropGenesis (cfg : GovRealmCfg) (c0 : Chain) : Prop :=
  ∀ propKey : Pubkey, GovPropLive cfg propKey c0 →
    (propRecord c0 propKey).actionKind ≠ 3 → (propRecord c0 propKey).passed = 0

/-- **Compiled Trace Proposal-Authorization Invariant**: Over any `CompiledGovTrace` from genesis
    (`GovGenesis` + `GovPropGenesis`), every reachable chain state satisfies `PropAuthInv cfg c0 c`. -/
theorem compiled_gov_trace_propAuthInv {cfg : GovRealmCfg} {c0 c : Chain}
    (hWf : cfg.WellFormed) (hGen : GovGenesis cfg c0) (hPGen : GovPropGenesis cfg c0)
    (hTr : CompiledGovTrace cfg c0 c) : PropAuthInv cfg c0 c := by
  induction hTr with
  | nil => exact fun k hL hNV => Or.inl (hPGen k hL hNV)
  | @step c1 c2 hTr1 hS ih =>
    have hR1 := (compiled_gov_trace_projects_to_escrowTrace hWf hGen hTr1).1
    cases hS with
    | govDispatch metas sg ix sPost hB _ _ hDisp =>
      exact (gov_dispatch_prop_auth_step hWf hR1 hTr1 ih hB hDisp).1
    | slotTick newSlot _ =>
      intro k hL hNV
      have hL1 : GovPropLive cfg k c1 := ⟨hL.ownerProg, hL.size, hL.magic, hL.realm⟩
      exact ih k hL1 hNV
    | externalNonGovTx _ _ _ _ _ hPres _ =>
      intro k hL hNV
      have hEq := hPres k (Or.inr hL.ownerProg)
      have hL1 := govPropLive_of_owner_data hL hEq.1.symm hEq.2.symm
      have hRec : propRecord c2 k = propRecord c1 k := by
        unfold propRecord
        rw [hEq.2]
      rw [hRec] at hNV ⊢
      exact ih k hL1 hNV

/-- **Headline Proposal-Action Authorization Theorem**: Over any compiled Agave `GovernanceModule.dispatch`
    trace from genesis, a live non-veto proposal can ONLY reach `passed = 1` with a genuine
    `PropFinalizeWitness` (compiled `FinalizeProposal` execution on a trace-reachable state `cPre`
    with strict coin-weighted majority inside the finalization window and exact immutable payload). -/
theorem compiled_gov_trace_proposal_passed_authorized {cfg : GovRealmCfg} {c0 c : Chain}
    {propKey : Pubkey} (hWf : cfg.WellFormed) (hGen : GovGenesis cfg c0)
    (hPGen : GovPropGenesis cfg c0) (hTr : CompiledGovTrace cfg c0 c)
    (hLive : GovPropLive cfg propKey c) (hNonVeto : (propRecord c propKey).actionKind ≠ 3)
    (hPassed : (propRecord c propKey).passed = 1) :
    PropFinalizeWitness cfg c0 propKey (propPayload (propRecord c propKey)) := by
  rcases compiled_gov_trace_propAuthInv hWf hGen hPGen hTr propKey hLive hNonVeto with
    h0 | ⟨_, hWit⟩ | h2
  · rw [hPassed] at h0
    cases h0
  · exact hWit
  · rw [hPassed] at h2
    cases h2

/-- **Headline Terminal-Veto Theorem**: Once a live non-veto proposal is vetoed (`passed = 2`),
    every subsequent state along any `CompiledGovTrace` keeps it permanently live with `passed = 2`
    and identical `propPayload` (it can never be un-vetoed, re-passed, or closed). -/
theorem compiled_gov_trace_veto_is_terminal {cfg : GovRealmCfg} {c0 c1 c2 : Chain}
    {propKey : Pubkey} (hWf : cfg.WellFormed) (hGen : GovGenesis cfg c0)
    (hPGen : GovPropGenesis cfg c0)
    (hTr01 : CompiledGovTrace cfg c0 c1) (hTr12 : CompiledGovTrace cfg c1 c2)
    (hLive1 : GovPropLive cfg propKey c1) (hNonVeto1 : (propRecord c1 propKey).actionKind ≠ 3)
    (hVeto1 : (propRecord c1 propKey).passed = 2) :
    GovPropLive cfg propKey c2 ∧
    (propRecord c2 propKey).passed = 2 ∧
    propPayload (propRecord c2 propKey) = propPayload (propRecord c1 propKey) := by
  induction hTr12 with
  | nil => exact ⟨hLive1, hVeto1, rfl⟩
  | @step cA cB hTr1A hS ih =>
    have hTr0A : CompiledGovTrace cfg c0 cA := by
      clear ih hS
      induction hTr1A with
      | nil => exact hTr01
      | step _ hs ih2 => exact CompiledGovTrace.step ih2 hs
    have hRA := (compiled_gov_trace_projects_to_escrowTrace hWf hGen hTr0A).1
    have hInvA := compiled_gov_trace_propAuthInv hWf hGen hPGen hTr0A
    have hNV_A : (propRecord cA propKey).actionKind ≠ 3 := fun hEq =>
      hNonVeto1 ((congrArg PropActionPayload.actionKind ih.2.2).symm.trans hEq)
    cases hS with
    | govDispatch metas sg ix sPost hB _ _ hDisp =>
      have hStep := (gov_dispatch_prop_auth_step hWf hRA hTr0A hInvA hB hDisp).2 propKey ih.1 hNV_A ih.2.1
      exact ⟨hStep.1, hStep.2.1, hStep.2.2.trans ih.2.2⟩
    | slotTick newSlot _ =>
      exact ⟨⟨ih.1.ownerProg, ih.1.size, ih.1.magic, ih.1.realm⟩, ih.2.1, ih.2.2⟩
    | externalNonGovTx _ _ _ _ _ hPres _ =>
      have hEq := hPres propKey (Or.inl ih.1.ownerProg)
      have hT := vetoTerminal_of_owner_data ih.1 ih.2.1 hEq.1 hEq.2
      exact ⟨hT.1, hT.2.1, hT.2.2.trans ih.2.2⟩

/-- **End-to-End Governance → Incentives Proposal-Execution Authorization**:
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
  have hApply := inc_dispatch_op4_handler hB hOp4 hDisp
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
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have h3lt : 3 < metas.length := by omega
  have h0Eq : (metas[0]'h0lt).key = incCfgKey := by
    have hG : metas[0]? = some (metas[0]'h0lt) := List.getElem?_eq_getElem h0lt
    rw [hG] at hM0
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
  have hPreCfg := applyGov_preCfg (pid := incProg) hB h0lt hnd0 hSz0
  have hPreProp := govProp_pre_read_from_slot (pid := incProg) hB h1lt hnd1 hSz1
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
  obtain ⟨hPostCfg, hPostApp, hTgtCommit⟩ := applyGov_commit_pack hB h0lt h1lt h2lt h3lt hnd0 hnd2 hnd3
    (hInfo0.2.2.2.2.2.2.2.2.1.mp hreq_5) (hInfo2.2.2.2.2.2.2.2.2.1.mp hreq_8)
    hSz0 hSz2 hreq_3 hreq_10 hApply hWr
  rw [h0Eq] at hPostCfg
  rw [hPreCfg, h0Eq] at hStep hSafe hAddW hSetW
  rw [← hPostCfg] at hStep hSafe
  rw [hPreProp] at hStep hAddW hSetW
  exact ⟨hCpiFree, h1lt, h2lt, h3lt, hLive1, hP1, hKind012, hWit, hPostApp ▸ hMark, hStep, hSafe,
    fun h0 => (hTgtCommit (Or.inl (hPreProp ▸ h0))).1 ▸ hAddW h0,
    fun h1 => (hTgtCommit (Or.inr (hPreProp ▸ h1))).1 ▸ (hTgtCommit (Or.inr (hPreProp ▸ h1))).2 ▸ hSetW h1,
    hWr⟩

end Percolator.Verify.TypedGovPropAuthTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovPropAuthTrace."
