/-
  Percolator.Verify.AbstractBufferShortfallSteps
  Opcode/mode-tagged 21-opcode Core step relations (`Core21OpKind`, `IsBankruptcyOp`,
  `IsBufferAdminOp`, `AbstractCore21TaggedStep`, `CompiledCore21TaggedStep`),
  tag-preserving forward simulation, and pure Layer-2 step shortfall provenance
  (`StepShortfallProvenance`) across ALL 21/21 Core opcodes.
-/
import Percolator.Verify.AbstractBufferShortfallKernels
import Percolator.Verify.AbstractCore21TierA
import Percolator.Verify.TypedLiqCrossState
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractBufferShortfallSteps

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.Kernels.Specs Percolator.Core.SimpleOps Percolator.Core.VaultOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedLiqCrossState
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractCorePoolOps Percolator.Verify.AbstractCorePoolDemo
open Percolator.Verify.AbstractCoreAdminOps Percolator.Verify.AbstractCore14Demo
open Percolator.Verify.AbstractCoreMaintOps Percolator.Verify.AbstractCoreTradeOps
open Percolator.Verify.AbstractCore21TierA Percolator.Verify.AbstractBufferShortfallKernels

/-! ## 1. Opcode/Mode Classification (Replaces State-Pair `hNB`) -/

/-- Opcode/mode classification of an executed 21-opcode Core step.
    Bankruptcy-capable tags carry the step's exact `(targetMkt, vicKey)` pair. -/
inductive Core21OpKind where
  | nonBankruptOther
  | bufferAdmin
  | liquidateMode1
  | liquidateMode0 (targetMkt vicKey : Pubkey)
  | clearDeadLeg (targetMkt pflKey : Pubkey)
  deriving DecidableEq

/-- Target `(mktKey, vicKey)` pair for bankruptcy-capable ops (Op 12 Mode-0 / Op 13). -/
def opBankruptTarget : Core21OpKind → Option (Pubkey × Pubkey)
  | .liquidateMode0 kM kP | .clearDeadLeg kM kP => some (kM, kP)
  | _ => none

/-- Bankruptcy-capable opcode/mode tag: ONLY Op 12 mode 0 (`liquidate`) or Op 13 (`clearDeadLeg`). -/
def IsBankruptcyOp : Core21OpKind → Prop
  | .liquidateMode0 _ _ | .clearDeadLeg _ _ => True
  | _ => False

/-- Buffer-admin / resolved-dust-sweep opcode tag (Op 24/25 `depositBuffer`/`withdrawBuffer`,
    plus Op 16/17 `resolveMarket`/`claimResolved` which sweep orphaned buffer dust). -/
def IsBufferAdminOp : Core21OpKind → Prop
  | .bufferAdmin => True
  | _ => False

/-- Opcode/mode tag for `AbstractCoreOp`. -/
def coreOpKind : AbstractCoreOp → Core21OpKind
  | .resolveMarket .. | .claimResolved .. => .bufferAdmin
  | _ => .nonBankruptOther

/-- Opcode/mode tag for `AbstractPoolOp`. -/
def poolOpKind : AbstractPoolOp → Core21OpKind
  | .depositBuffer .. | .withdrawBuffer .. => .bufferAdmin
  | _ => .nonBankruptOther

/-- Opcode/mode tag for `AbstractMaintOp`. -/
def maintOpKind : AbstractMaintOp → Core21OpKind
  | .clearDeadLeg _ kM kP => .clearDeadLeg kM kP
  | _ => .nonBankruptOther

/-- Opcode/mode tag for `AbstractTradeOp`. -/
def tradeOpKind : AbstractTradeOp → Core21OpKind
  | .liquidate _ _ _ _ true _ => .liquidateMode1
  | .liquidate _ kM kV _ false _ => .liquidateMode0 kM kV
  | _ => .nonBankruptOther

/-- Opcode/mode tag for a compiled Op 12 (`handleLiquidate`) transaction. -/
def liqIxKind (metas : List TxAccMeta) (ix : ByteArray) : Core21OpKind :=
  if liqIxMode ix = 1 then .liquidateMode1
  else .liquidateMode0 (metaKeyOrZero metas 1) (metaKeyOrZero metas 2)

/-! ## 2. Opcode/Mode-Tagged Abstract & Compiled 21-Opcode Steps -/

/-- Opcode/mode-tagged Layer-2 abstract step relation covering ALL 21 Core opcodes. -/
inductive AbstractCore21TaggedStep (dexKey : Pubkey) :
    Core21OpKind → AbstractWorld → AbstractWorld → Prop where
  | core4 {op w w'} : AbstractCoreOpStep op w w' → AbstractCore21TaggedStep dexKey (coreOpKind op) w w'
  | pool {op w w'} : AbstractPoolOpStep op w w' → AbstractCore21TaggedStep dexKey (poolOpKind op) w w'
  | admin {w w'} : AbstractAdminStep w w' → AbstractCore21TaggedStep dexKey .nonBankruptOther w w'
  | maint {op w w'} : AbstractMaintOpStep op w w' → AbstractCore21TaggedStep dexKey (maintOpKind op) w w'
  | trade {op w w'} : AbstractTradeOpStep op w w' → AbstractCore21TaggedStep dexKey (tradeOpKind op) w w'

/-- Opcode/mode-tagged compiled 21-opcode step relation over `AccountDb`. -/
inductive CompiledCore21TaggedStep (progId dexKey : Pubkey) (hCpi : VerifyCpiHandler) :
    Core21OpKind → AccountDb → AccountDb → Prop where
  | op6 {c metas signers ix post} (hV : SingleDexHasVaultSpl progId c (metaKeyOrZero metas 0))
      (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | op7 {c metas signers ix post} (hV : SingleDexHasVaultSpl progId c (metaKeyOrZero metas 0))
      (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | op16 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .bufferAdmin c (commitTx c metas signers post)
  | op17 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .bufferAdmin c (commitTx c metas signers post)
  | op8 {c metas signers ix post} (hV : SingleDexHasVaultSpl progId c (metaKeyOrZero metas 0))
      (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | op9 {c metas signers ix post} (hV : SingleDexHasVaultSpl progId c (metaKeyOrZero metas 0))
      (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | op24 {c metas signers ix post} (hV : SingleDexHasVaultSpl progId c (metaKeyOrZero metas 0))
      (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .bufferAdmin c (commitTx c metas signers post)
  | op25 {c metas signers ix post} (hV : SingleDexHasVaultSpl progId c (metaKeyOrZero metas 0))
      (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .bufferAdmin c (commitTx c metas signers post)
  | op14 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | admin {c c'} : CompiledAdminSliceStep progId hCpi c c' →
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c c'
  | op22 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | op15 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | op13 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi
        (.clearDeadLeg (metaKeyOrZero metas 1) (metaKeyOrZero metas 2)) c (commitTx c metas signers post)
  | op10 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | op11 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | op12 {c metas signers ix post} (hV : SingleDexHasVaultSpl progId c (metaKeyOrZero metas 0))
      (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
      (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi (liqIxKind metas ix) c (commitTx c metas signers post)
  | op23 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi)
      (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)

/-- Every untagged `CompiledCore21Step` lifts to a `CompiledCore21TaggedStep` with its exact tag. -/
theorem compiledCore21Step_toTagged {progId dexKey : Pubkey} {hCpi : VerifyCpiHandler} {c c' : AccountDb}
    (h : CompiledCore21Step progId dexKey hCpi c c') :
    ∃ kind, CompiledCore21TaggedStep progId dexKey hCpi kind c c' := by
  cases h with
  | core14 h14 _ =>
    cases h14 with
    | core9 h9 =>
      cases h9 with
      | core hC =>
        cases hC with
        | op6 hV hB hPol hNe hRun => exact ⟨.nonBankruptOther, .op6 hV hB hPol hNe hRun⟩
        | op7 hV hB hPol hNe hRun => exact ⟨.nonBankruptOther, .op7 hV hB hPol hNe hRun⟩
        | op16 hB hRun => exact ⟨.bufferAdmin, .op16 hB hRun⟩
        | op17 hB hRun => exact ⟨.bufferAdmin, .op17 hB hRun⟩
      | pool hP =>
        cases hP with
        | op8 hV hB hPol hNe hRun => exact ⟨.nonBankruptOther, .op8 hV hB hPol hNe hRun⟩
        | op9 hV hB hPol hNe hRun => exact ⟨.nonBankruptOther, .op9 hV hB hPol hNe hRun⟩
        | op24 hV hB hPol hNe hRun => exact ⟨.bufferAdmin, .op24 hV hB hPol hNe hRun⟩
        | op25 hV hB hPol hNe hRun => exact ⟨.bufferAdmin, .op25 hV hB hPol hNe hRun⟩
        | op14 hB hRun => exact ⟨.nonBankruptOther, .op14 hB hRun⟩
    | admin hAdm => exact ⟨.nonBankruptOther, .admin hAdm⟩
  | maint hM =>
    cases hM with
    | op22 hB hRun => exact ⟨.nonBankruptOther, .op22 hB hRun⟩
    | op15 hB hRun => exact ⟨.nonBankruptOther, .op15 hB hRun⟩
    | op13 hB hRun => exact ⟨_, .op13 hB hRun⟩
  | trade hT _ =>
    cases hT with
    | op10 hB hRun => exact ⟨.nonBankruptOther, .op10 hB hRun⟩
    | op11 hB hRun => exact ⟨.nonBankruptOther, .op11 hB hRun⟩
    | op12 hV hB hPol hRun => exact ⟨_, .op12 hV hB hPol hRun⟩
    | op23 hB hPol hRun => exact ⟨.nonBankruptOther, .op23 hB hPol hRun⟩

private theorem poolStep_of_tag {dexKey : Pubkey} {b : Bool} {w w' : AbstractWorld}
    (h : AbstractPoolTaggedStep b w w') :
    AbstractCore21TaggedStep dexKey (cond b .bufferAdmin .nonBankruptOther) w w' := by
  rcases h with ⟨hT, hOp⟩
  cases ‹AbstractPoolOp› with
  | depositBuffer _ _ _ _ _ | withdrawBuffer _ _ _ _ _ =>
    cases hT
    exact .pool hOp
  | depositInsurance _ _ _ _ _ | withdrawInsurance _ _ _ _ _ | startWindDown _ =>
    cases hT
    exact .pool hOp

private theorem maintStep_of_false {dexKey : Pubkey} {w w' : AbstractWorld}
    (h : AbstractMaintTaggedStep false w w') :
    AbstractCore21TaggedStep dexKey .nonBankruptOther w w' := by
  rcases h with ⟨hT, hOp⟩
  cases ‹AbstractMaintOp› with
  | clearDeadLeg _ _ _ => cases hT
  | setPortfolioMatcher _ _ _ | closePortfolio _ _ | closeMarket _ => exact .maint hOp

private theorem tradeStep_of_none {dexKey : Pubkey} {w w' : AbstractWorld}
    (h : AbstractTradeTaggedStep none w w') :
    AbstractCore21TaggedStep dexKey .nonBankruptOther w w' := by
  rcases h with ⟨hT, hOp⟩
  cases ‹AbstractTradeOp› with
  | liquidate _ _ _ _ _ _ => cases hT
  | refreshLeg _ _ _ | trade _ _ _ _ | tradeWithMatcher _ _ _ _ _ => exact .trade hOp

/-- Tag-preserving Layer-1 forward simulation across ALL 21 Core opcodes. -/
theorem compiled_core21_tagged_refines (progId dexKey : Pubkey) (hCpi : VerifyCpiHandler)
    (kind : Core21OpKind) {c c' : AccountDb} {w : AbstractWorld}
    (hR : AbsRel progId c w) (hStep : CompiledCore21TaggedStep progId dexKey hCpi kind c c') :
    ∃ w', AbsRel progId c' w' ∧ AbstractCore21TaggedStep dexKey kind w w' := by
  cases hStep with
  | op6 hV hB hPol hNe hRun =>
    obtain ⟨w', _, _, _, _, _, hR', hOp⟩ :=
      compiled_op6_refines_op hR (lift_single_vault_spl hR hV) hB hPol hNe hRun
    exact ⟨w', hR', .core4 (op := .depositCollateral _ _ _ _ _) hOp⟩
  | op7 hV hB hPol hNe hRun =>
    obtain ⟨w', _, _, _, _, _, hR', hOp⟩ :=
      compiled_op7_refines_op hR (lift_single_vault_spl hR hV) hB hPol hNe hRun
    exact ⟨w', hR', .core4 (op := .withdrawCollateral _ _ _ _ _) hOp⟩
  | op16 hB hRun =>
    obtain ⟨w', _, _, hR', hOp⟩ := compiled_op16_refines_op hR hB hRun
    exact ⟨w', hR', .core4 (op := .resolveMarket _ _) hOp⟩
  | op17 hB hRun =>
    obtain ⟨w', _, _, _, _, _, hR', hOp⟩ := compiled_op17_refines_op hR hB hRun
    exact ⟨w', hR', .core4 (op := .claimResolved _ _ _ _ _) hOp⟩
  | op8 hV hB hPol hNe hRun =>
    obtain ⟨w', hR', hT⟩ :=
      compiled_op8_refines_abstract hR (lift_single_vault_spl hR hV) hB hPol hNe hRun
    exact ⟨w', hR', poolStep_of_tag hT⟩
  | op9 hV hB hPol hNe hRun =>
    obtain ⟨w', hR', hT⟩ :=
      compiled_op9_refines_abstract hR (lift_single_vault_spl hR hV) hB hPol hNe hRun
    exact ⟨w', hR', poolStep_of_tag hT⟩
  | op24 hV hB hPol hNe hRun =>
    obtain ⟨w', hR', hT⟩ :=
      compiled_op24_refines_abstract hR (lift_single_vault_spl hR hV) hB hPol hNe hRun
    exact ⟨w', hR', poolStep_of_tag hT⟩
  | op25 hV hB hPol hNe hRun =>
    obtain ⟨w', hR', hT⟩ :=
      compiled_op25_refines_abstract hR (lift_single_vault_spl hR hV) hB hPol hNe hRun
    exact ⟨w', hR', poolStep_of_tag hT⟩
  | op14 hB hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op14_refines_abstract hR hB hRun
    exact ⟨w', hR', poolStep_of_tag hT⟩
  | admin hAdm =>
    obtain ⟨w', hR', hA⟩ := compiled_admin_slice_refines progId hCpi c c' w hR hAdm
    exact ⟨w', hR', .admin hA⟩
  | op22 hB hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op22_refines_abstract hR hB hRun
    exact ⟨w', hR', maintStep_of_false hT⟩
  | op15 hB hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op15_refines_abstract hR hB hRun
    exact ⟨w', hR', maintStep_of_false hT⟩
  | @op13 _ metas _ _ _ hB hRun =>
    obtain ⟨w', hR', ⟨hOp⟩⟩ := compiled_op13_refines_at hR hB hRun
    exact ⟨w', hR', .maint (op := .clearDeadLeg _ (metaKeyOrZero metas 1) (metaKeyOrZero metas 2)) hOp⟩
  | op10 hB hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op10_refines_abstract hR hB hRun
    exact ⟨w', hR', tradeStep_of_none hT⟩
  | op11 hB hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op11_refines_abstract hR hB hRun
    exact ⟨w', hR', tradeStep_of_none hT⟩
  | @op12 _ metas _ ix _ hV hB hPol hRun =>
    obtain ⟨w', hR', ⟨hOp⟩⟩ :=
      compiled_op12_refines_at hR (lift_single_vault_spl hR hV) hB hPol hRun
    refine ⟨w', hR', ?_⟩
    unfold liqIxKind
    by_cases h1 : liqIxMode ix = 1
    · simp only [h1, ↓reduceIte]
      exact .trade (op := .liquidate _ (metaKeyOrZero metas 1) (metaKeyOrZero metas 2) _ true _)
        (by simpa [h1] using hOp)
    · simp only [h1, ↓reduceIte]
      exact .trade (op := .liquidate _ (metaKeyOrZero metas 1) (metaKeyOrZero metas 2) _ false _)
        (by simpa [h1] using hOp)
  | op23 hB hPol hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op23_refines_abstract hR hB hPol hRun
    exact ⟨w', hR', tradeStep_of_none hT⟩

end Percolator.Verify.AbstractBufferShortfallSteps

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufferShortfallSteps."
