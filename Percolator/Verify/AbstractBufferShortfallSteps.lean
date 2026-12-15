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
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractCorePoolOps Percolator.Verify.AbstractCorePoolDemo
open Percolator.Verify.AbstractCoreAdminOps Percolator.Verify.AbstractCore14Demo
open Percolator.Verify.AbstractCoreMaintOps Percolator.Verify.AbstractCoreTradeOps
open Percolator.Verify.AbstractCore21TierA Percolator.Verify.AbstractBufferShortfallKernels

/-! ## 1. Opcode/Mode Classification (Replaces State-Pair `hNB`) -/

/-- Opcode/mode classification of an executed 21-opcode Core step. -/
inductive Core21OpKind where
  | nonBankruptOther
  | bufferAdmin
  | liquidateMode1
  | liquidateMode0
  | clearDeadLeg
  deriving DecidableEq

/-- Bankruptcy-capable opcode/mode tag: ONLY Op 12 mode 0 (`liquidate`) or Op 13 (`clearDeadLeg`). -/
def IsBankruptcyOp : Core21OpKind → Prop
  | .liquidateMode0 | .clearDeadLeg => True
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
  | .clearDeadLeg .. => .clearDeadLeg
  | _ => .nonBankruptOther

/-- Opcode/mode tag for `AbstractTradeOp`. -/
def tradeOpKind : AbstractTradeOp → Core21OpKind
  | .liquidate _ _ _ _ true _ => .liquidateMode1
  | .liquidate _ _ _ _ false _ => .liquidateMode0
  | _ => .nonBankruptOther

/-- Opcode/mode tag for a compiled Op 12 (`handleLiquidate`) instruction byte. -/
def liqIxKind (ix : ByteArray) : Core21OpKind :=
  if liqIxMode ix = 1 then .liquidateMode1 else .liquidateMode0

/-! ## 2. Opcode/Mode-Tagged Abstract & Compiled 21-Opcode Steps -/

/-- Opcode/mode-tagged Layer-2 abstract step relation covering ALL 21 Core opcodes. -/
inductive AbstractCore21TaggedStep (dexKey : Pubkey) :
    Core21OpKind → AbstractWorld → AbstractWorld → Prop where
  | core4 {op w w'} : AbstractCoreOpStep op w w' → AbstractCore21TaggedStep dexKey (coreOpKind op) w w'
  | pool {op w w'} : AbstractPoolOpStep op w w' → AbstractCore21TaggedStep dexKey (poolOpKind op) w w'
  | admin {w w'} : AbstractAdminStep w w' → (∀ k d, w'.dex k = some d → k = dexKey) →
      AbstractCore21TaggedStep dexKey .nonBankruptOther w w'
  | maint {op w w'} : AbstractMaintOpStep op w w' → AbstractCore21TaggedStep dexKey (maintOpKind op) w w'
  | trade {op w w'} : AbstractTradeOpStep op w w' → AbstractCore21TaggedStep dexKey (tradeOpKind op) w w'

/-- Opcode/mode-tagged compiled 21-opcode step relation over `AccountDb`. -/
inductive CompiledCore21TaggedStep (progId dexKey : Pubkey) (hCpi : VerifyCpiHandler) :
    Core21OpKind → AccountDb → AccountDb → Prop where
  | op6 {c metas signers ix post} (hV : DexHasVaultSpl progId c) (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | op7 {c metas signers ix post} (hV : DexHasVaultSpl progId c) (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | op16 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .bufferAdmin c (commitTx c metas signers post)
  | op17 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .bufferAdmin c (commitTx c metas signers post)
  | op8 {c metas signers ix post} (hV : DexHasVaultSpl progId c) (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | op9 {c metas signers ix post} (hV : DexHasVaultSpl progId c) (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | op24 {c metas signers ix post} (hV : DexHasVaultSpl progId c) (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .bufferAdmin c (commitTx c metas signers post)
  | op25 {c metas signers ix post} (hV : DexHasVaultSpl progId c) (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .bufferAdmin c (commitTx c metas signers post)
  | op14 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | admin {c c'} : CompiledAdminSliceStep progId hCpi c c' →
      (∀ k a, c'.accts k = some a → IsDexAcct progId a → k = dexKey) →
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c c'
  | op22 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | op15 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | op13 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .clearDeadLeg c (commitTx c metas signers post)
  | op10 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | op11 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)
  | op12 {c metas signers ix post} (hV : TradeDexHasVaultSpl progId c)
      (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
      (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi (liqIxKind ix) c (commitTx c metas signers post)
  | op23 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi)
      (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCore21TaggedStep progId dexKey hCpi .nonBankruptOther c (commitTx c metas signers post)

/-- Every untagged `CompiledCore21Step` lifts to a `CompiledCore21TaggedStep` with its exact tag. -/
theorem compiledCore21Step_toTagged {progId dexKey : Pubkey} {hCpi : VerifyCpiHandler} {c c' : AccountDb}
    (h : CompiledCore21Step progId dexKey hCpi c c') :
    ∃ kind, CompiledCore21TaggedStep progId dexKey hCpi kind c c' := by
  cases h with
  | core14 h14 =>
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
    | admin hAdm hS => exact ⟨.nonBankruptOther, .admin hAdm hS⟩
  | maint hM =>
    cases hM with
    | op22 hB hRun => exact ⟨.nonBankruptOther, .op22 hB hRun⟩
    | op15 hB hRun => exact ⟨.nonBankruptOther, .op15 hB hRun⟩
    | op13 hB hRun => exact ⟨.clearDeadLeg, .op13 hB hRun⟩
  | trade hT =>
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

private theorem maintStep_of_tag {dexKey : Pubkey} {b : Bool} {w w' : AbstractWorld}
    (h : AbstractMaintTaggedStep b w w') :
    AbstractCore21TaggedStep dexKey (cond b .clearDeadLeg .nonBankruptOther) w w' := by
  rcases h with ⟨hT, hOp⟩
  cases ‹AbstractMaintOp› with
  | clearDeadLeg _ _ _ =>
    cases hT
    exact .maint hOp
  | setPortfolioMatcher _ _ _ | closePortfolio _ _ | closeMarket _ =>
    cases hT
    exact .maint hOp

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
  have liftV (hV : DexHasVaultSpl progId c) :
      ∀ k d, w.dex k = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal := fun k d hd => by
    obtain ⟨a, ha, hIs, rfl⟩ := (hR.dexRel k d).mp hd
    obtain ⟨vA, hvLk, hvSpl⟩ := hV k a ha hIs
    exact ⟨vA.splAmount.toNat, (hR.splRel _ _).mpr ⟨vA, hvLk, hvSpl, rfl⟩⟩
  cases hStep with
  | op6 hV hB hPol hNe hRun =>
    obtain ⟨w', _, _, _, _, _, hR', hOp⟩ := compiled_op6_refines_op hR (liftV hV) hB hPol hNe hRun
    exact ⟨w', hR', .core4 (op := .depositCollateral _ _ _ _ _) hOp⟩
  | op7 hV hB hPol hNe hRun =>
    obtain ⟨w', _, _, _, _, _, hR', hOp⟩ := compiled_op7_refines_op hR (liftV hV) hB hPol hNe hRun
    exact ⟨w', hR', .core4 (op := .withdrawCollateral _ _ _ _ _) hOp⟩
  | op16 hB hRun =>
    obtain ⟨w', _, _, hR', hOp⟩ := compiled_op16_refines_op hR hB hRun
    exact ⟨w', hR', .core4 (op := .resolveMarket _ _) hOp⟩
  | op17 hB hRun =>
    obtain ⟨w', _, _, _, _, _, hR', hOp⟩ := compiled_op17_refines_op hR hB hRun
    exact ⟨w', hR', .core4 (op := .claimResolved _ _ _ _ _) hOp⟩
  | op8 hV hB hPol hNe hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op8_refines_abstract hR (liftV hV) hB hPol hNe hRun
    exact ⟨w', hR', poolStep_of_tag hT⟩
  | op9 hV hB hPol hNe hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op9_refines_abstract hR (liftV hV) hB hPol hNe hRun
    exact ⟨w', hR', poolStep_of_tag hT⟩
  | op24 hV hB hPol hNe hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op24_refines_abstract hR (liftV hV) hB hPol hNe hRun
    exact ⟨w', hR', poolStep_of_tag hT⟩
  | op25 hV hB hPol hNe hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op25_refines_abstract hR (liftV hV) hB hPol hNe hRun
    exact ⟨w', hR', poolStep_of_tag hT⟩
  | op14 hB hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op14_refines_abstract hR hB hRun
    exact ⟨w', hR', poolStep_of_tag hT⟩
  | admin hAdm hS =>
    obtain ⟨w', hR', hA⟩ := compiled_admin_slice_refines progId hCpi c c' w hR hAdm
    exact ⟨w', hR', .admin hA fun k d hd => by
      obtain ⟨a, ha, hIs, _⟩ := (hR'.dexRel k d).mp hd
      exact hS k a ha hIs⟩
  | op22 hB hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op22_refines_abstract hR hB hRun
    exact ⟨w', hR', maintStep_of_tag hT⟩
  | op15 hB hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op15_refines_abstract hR hB hRun
    exact ⟨w', hR', maintStep_of_tag hT⟩
  | op13 hB hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op13_refines_abstract hR hB hRun
    exact ⟨w', hR', maintStep_of_tag hT⟩
  | op10 hB hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op10_refines_abstract hR hB hRun
    exact ⟨w', hR', tradeStep_of_none hT⟩
  | op11 hB hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op11_refines_abstract hR hB hRun
    exact ⟨w', hR', tradeStep_of_none hT⟩
  | @op12 _ _ _ ix _ hV hB hPol hRun =>
    obtain ⟨w', hR', ⟨hT, hOp⟩⟩ := compiled_op12_refines_abstract hR (liftV hV) hB hPol hRun
    refine ⟨w', hR', ?_⟩
    cases ‹AbstractTradeOp› with
    | liquidate kD kM kV kVa isTk fee =>
      have hEq := Option.some.inj hT
      subst hEq
      unfold liqIxKind
      by_cases h1 : liqIxMode ix = 1
      · simp only [h1, ↓reduceIte]
        have hOp' : AbstractTradeOpStep (.liquidate kD kM kV kVa true fee) w w' := by
          simpa [h1] using hOp
        exact .trade hOp'
      · simp only [h1, ↓reduceIte]
        have hOp' : AbstractTradeOpStep (.liquidate kD kM kV kVa false fee) w w' := by
          simpa [h1] using hOp
        exact .trade hOp'
    | refreshLeg _ _ _ | trade _ _ _ _ | tradeWithMatcher _ _ _ _ _ => cases hT
  | op23 hB hPol hRun =>
    obtain ⟨w', hR', hT⟩ := compiled_op23_refines_abstract hR hB hPol hRun
    exact ⟨w', hR', tradeStep_of_none hT⟩

end Percolator.Verify.AbstractBufferShortfallSteps

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufferShortfallSteps."
