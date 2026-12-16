import Percolator.Verify.AbstractGovPropAuthCloseB
import Percolator.Verify.AbstractGovPropAuthOp3
import Percolator.Verify.AbstractGovPropAuthOp4
import Percolator.Verify.AbstractGovPropAuthOp5
import Percolator.Verify.AbstractGovPropAuthOp10

/-!
# Compiled Governance Proposal-Action Authorization & Veto-Terminality Over Traces

Composes all 11 opcodes (`0..10`) of compiled `GovernanceModule.dispatch` over
`AbstractGovToIncDefs.CompiledGovTrace`:
- `gov_dispatch_prop_auth_step`
- `GovPropGenesis`
- `compiled_gov_trace_propAuthInv`
- `compiled_gov_trace_proposal_passed_authorized`
- `compiled_gov_trace_veto_is_terminal`
-/

namespace Percolator.Verify.AbstractGovPropAuthTrace

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovDispatchStep
open Percolator.Verify.AbstractGovToIncDefs Percolator.Verify.AbstractGovSafetyTrace
open Percolator.Verify.AbstractGovPropAuthBase
open Percolator.Verify.AbstractGovPropAuthClose Percolator.Verify.AbstractGovPropAuthCloseB
open Percolator.Verify.AbstractGovPropAuthOp3 Percolator.Verify.AbstractGovPropAuthOp4
open Percolator.Verify.AbstractGovPropAuthOp5 Percolator.Verify.AbstractGovPropAuthOp10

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

end Percolator.Verify.AbstractGovPropAuthTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovPropAuthTrace."
