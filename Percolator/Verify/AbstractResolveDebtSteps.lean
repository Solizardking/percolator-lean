import Percolator.Verify.AbstractExactCoreSpecRefreshLeg
import Percolator.Verify.TypedComposition
import Percolator.Verify.AbstractResolveDebtVault
import Percolator.Verify.AbstractResolveDebtSimple
import Percolator.Verify.AbstractResolveDebtRefresh
import Percolator.Verify.AbstractResolveDebtDmpOps
import Percolator.Verify.AbstractResolveDebtLiq
import Percolator.Verify.AbstractResolveDebtTradeOp
import Percolator.Verify.AbstractResolveDebtMatcherOp

/-!
# Genesis-Derived Debt Trace Steps & All-21-Op Dispatch (Issue #158)

Defines `DebtChainStep` and `DebtChainTrace` carrying exact compiled transaction
metadata/ix for deterministic debt accounting, proves extraction from any
`VaultScopedTrace` over compiled `Core.dispatch` (`ProgramAgaveTrace`), and proves
all 21 compiled `LiveOp`s preserve `DebtChainInv`.
-/

namespace Percolator.Verify.AbstractResolveDebtSteps

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedComposition
open Percolator.Verify.AbstractResolveFrontedDebt Percolator.Verify.AbstractResolveDebtBase
open Percolator.Verify.AbstractResolveDebtVault Percolator.Verify.AbstractResolveDebtSimple
open Percolator.Verify.AbstractResolveDebtRefresh Percolator.Verify.AbstractExactCoreSpecRefreshLeg
open Percolator.Verify.AbstractResolveDebtSlot Percolator.Verify.AbstractResolveDebtDmpOps
open Percolator.Verify.AbstractResolveDebtLiq Percolator.Verify.AbstractResolveDebtTradeOp
open Percolator.Verify.AbstractResolveDebtMatcherOp Percolator.Verify.TypedToken2022Guard

/-- A single compiled step retaining exact transaction metadata and instruction bytes. -/
inductive DebtChainStep (w : TypedWorld) : DebtStepRec → Prop where
  | tick {c c' : AccountDb} (hAccts : c'.accts = c.accts) :
      DebtChainStep w ⟨.idle, c, c', [], ByteArray.empty⟩
  | external {c c' : AccountDb} (ext : Pubkey) (hNe : ext ≠ w.progId)
      (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c') :
      DebtChainStep w ⟨.idle, c, c', [], ByteArray.empty⟩
  | failed (c : AccountDb) :
      DebtChainStep w ⟨.idle, c, c, [], ByteArray.empty⟩
  | live (o : LiveOp) (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler) (sPost : SvmState)
      (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
      (h22 : Token2022NoOwnerEscalation w.progId hCpi)
      (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
      (hOp : byteArrayRead ix 0 = o.code)
      (hDisp : Percolator.Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
      (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
      (hScope : w.VaultSeedScope o metas) :
      DebtChainStep w ⟨.live o, c, commitTx c metas signers sPost, metas, ix⟩

/-- Deterministic relation between a compiled `Core.dispatch` execution and its `DebtStepRec`. -/
def ExecDebtRec (w : TypedWorld) (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (r : DebtStepRec) : Prop :=
  match Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) with
  | .err _ _ => r = ⟨.idle, c, c, [], ByteArray.empty⟩
  | .ok () sPost =>
    ∃ o : LiveOp, byteArrayRead ix 0 = o.code ∧
      r = ⟨.live o, c, commitTx c metas signers sPost, metas, ix⟩

/-- Exact step-by-step alignment between a `ProgramAgaveStep` and its `DebtStepRec`. -/
inductive AgaveStepAligned (w : TypedWorld) :
    {c c' : AccountDb} → {sg : List Pubkey} → w.Step c c' sg → DebtStepRec → Prop where
  | tick {c c' : AccountDb} (hSlot hAccts) :
      AgaveStepAligned w (ProgramAgaveStep.tick (c := c) (c' := c') hSlot hAccts)
        ⟨.idle, c, c', [], ByteArray.empty⟩
  | external {c c' : AccountDb} (ext hNe hExt) :
      AgaveStepAligned w (ProgramAgaveStep.externalTx (c := c) (c' := c') ext hNe hExt)
        ⟨.idle, c, c', [], ByteArray.empty⟩
  | targetTx {c metas sg ix r} (hB hSign)
      (hRec : ExecDebtRec w c metas sg ix defaultCpiHandler r) :
      AgaveStepAligned w (ProgramAgaveStep.targetTx c metas sg ix hB hSign) r
  | inboundCpi {c metas sg ix r} (hB hSign)
      (hRec : ExecDebtRec w c metas sg ix defaultCpiHandler r) :
      AgaveStepAligned w (ProgramAgaveStep.inboundCpi c metas sg ix hB hSign) r
  | matcherTx {c metas sg ix hCpi r} (hPol hGuard hB hSign)
      (hRec : ExecDebtRec w c metas sg ix hCpi r) :
      AgaveStepAligned w (ProgramAgaveStep.matcherTx c metas sg ix hCpi hPol hGuard hB hSign) r

/-- Exact 1-to-1 alignment between a `ProgramAgaveTrace` and its recorded `List DebtStepRec`. -/
inductive AgaveTraceAligned (w : TypedWorld) :
    {c0 cN : AccountDb} → w.AgaveTrace c0 cN → List DebtStepRec → Prop where
  | refl (c : AccountDb) : AgaveTraceAligned w (ProgramAgaveTrace.refl c) []
  | step {c0 c1 c2 : AccountDb} {sg : List Pubkey} {tr : w.AgaveTrace c0 c1}
      {h : w.Step c1 c2 sg} {log : List DebtStepRec} {r : DebtStepRec}
      (htr : AgaveTraceAligned w tr log) (hs : AgaveStepAligned w h r) :
      AgaveTraceAligned w (ProgramAgaveTrace.step tr h) (log ++ [r])

/-- Multi-step compiled trace recording every executed `DebtStepRec` in order. -/
inductive DebtChainTrace (w : TypedWorld) : List DebtStepRec → AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) : DebtChainTrace w [] c c
  | step {log : List DebtStepRec} {c0 c1 c2 : AccountDb} {r : DebtStepRec}
      (tr : DebtChainTrace w log c0 c1) (hrPre : r.pre = c1) (hrPost : r.post = c2)
      (h : DebtChainStep w r) : DebtChainTrace w (log ++ [r]) c0 c2

theorem debtStep_of_exec (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.TxVaultScope c metas signers ix hCpi) :
    ∃ r, r.pre = c ∧
      r.post = executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi ∧
      DebtChainStep w r ∧ ExecDebtRec w c metas signers ix hCpi r := by
  unfold executeChainTxnWithCpi ExecDebtRec
  dsimp only
  cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) with
  | err _ _ => exact ⟨_, rfl, rfl, .failed c, rfl⟩
  | ok u sPost =>
    obtain ⟨op, _, _, slice, _, _, hParse, hLen, hCode, hH⟩ := dispatch_ok_exists_op hR
    have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix w.progId hCpi hB
    have hSlice : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8, UInt64.ofNat ix.size⟩ :=
      congrArg (fun t => t.2.2.1) (SvmStep.ok.inj (hParse.symm.trans valid.parseIxOnly_valid)).1
    subst slice
    have hFit : 0 < ix.size := Nat.lt_of_lt_of_le hLen (Nat.mod_le ..)
    have hByte := ChainLiveness.serializeTx_ix_readU8 c metas signers ix w.progId hB 0 hFit
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hByte
    have hOp : byteArrayRead ix 0 = op.code := hByte.symm.trans hCode
    exact ⟨_, rfl, rfl, .live op c metas signers ix hCpi sPost hB hPol h22 hSign hOp hR hH
      (hScope op _ hOp hR), ⟨op, hOp, rfl⟩⟩

theorem DebtChainStep.of_vaultScopedStep {w : TypedWorld} {c c' : AccountDb} {sg : List Pubkey}
    {h : w.Step c c' sg} (scope : VaultScopedStep w h) :
    ∃ r, r.pre = c ∧ r.post = c' ∧ DebtChainStep w r ∧ AgaveStepAligned w h r := by
  cases scope with
  | tick hSlot hAccts => exact ⟨_, rfl, rfl, .tick hAccts, .tick hSlot hAccts⟩
  | external ext hNe hExt => exact ⟨_, rfl, rfl, .external ext hNe hExt, .external ext hNe hExt⟩
  | targetTx hB hSign hScope =>
    obtain ⟨r, hpre, hpost, hstep, hrec⟩ := debtStep_of_exec w hB
      (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (defaultCpiHandler_token2022NoOwnerEscalation _) (fun k hk => Or.inl (hSign k hk)) hScope
    exact ⟨r, hpre, hpost, hstep, .targetTx hB hSign hrec⟩
  | inboundCpi hB hSign hScope =>
    obtain ⟨r, hpre, hpost, hstep, hrec⟩ := debtStep_of_exec w hB
      (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (defaultCpiHandler_token2022NoOwnerEscalation _) hSign hScope
    exact ⟨r, hpre, hpost, hstep, .inboundCpi hB hSign hrec⟩
  | matcherTx hPol h22 hGuard hB hSign hScope =>
    obtain ⟨r, hpre, hpost, hstep, hrec⟩ := debtStep_of_exec w hB hPol h22 hSign hScope
    exact ⟨r, hpre, hpost, hstep, .matcherTx hPol hGuard hB hSign hrec⟩

theorem DebtChainTrace.of_programAgaveTrace {w : TypedWorld} {c0 cN : AccountDb}
    {tr : w.AgaveTrace c0 cN} (scope : VaultScopedTrace w tr) :
    ∃ log, DebtChainTrace w log c0 cN ∧ AgaveTraceAligned w tr log := by
  induction scope with
  | refl => exact ⟨[], .refl _, .refl _⟩
  | step _ hs ih =>
    obtain ⟨log, htr, halign⟩ := ih
    obtain ⟨r, hpre, hpost, hstep, hsal⟩ := DebtChainStep.of_vaultScopedStep hs
    exact ⟨log ++ [r], htr.step hpre hpost hstep, .step halign hsal⟩

theorem DebtChainStep.preserves_globalInv {w : TypedWorld} {r : DebtStepRec}
    (step : DebtChainStep w r) (hInv : w.Inv r.pre) : w.Inv r.post := by
  cases step with
  | tick hAccts => exact (stepFacts_of_accts_eq hAccts hInv).1
  | external ext hNe hExt => exact (stepFacts_of_external hNe hExt hInv).1
  | failed => exact (stepFacts_of_accts_eq rfl hInv).1
  | live o c metas signers ix hCpi sPost hB hPol h22 hSign _ _ hRun hScope =>
    exact ((waveHandlers w).get o c metas signers ix hCpi sPost hB hInv hPol h22 hSign hRun hScope).1

/-- All 21 compiled `Core.dispatch` `LiveOp` handlers preserve `DebtChainInv`. -/
theorem live_op_preserves_debtChainInv {w : TypedWorld} {o : LiveOp} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {sPost : SvmState} {pKeys : List Pubkey} {U : Pubkey → Nat}
    (hB : AgaveTxBounds c metas signers ix) (hInvW : w.Inv c) (inv : DebtChainInv w.progId c pKeys U)
    (hPol : CpiPolicyAgave w.progId hCpi) (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.VaultSeedScope o metas)
    (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    let stRec : DebtStepRec := ⟨.live o, c, commitTx c metas signers sPost, metas, ix⟩
    ∃ pKeys', DebtChainInv w.progId (commitTx c metas signers sPost) pKeys'
      (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) := by
  intro stRec
  have hZero {pKeys' : List Pubkey} (hZ : ∀ mk, recUncoveredDebt stRec mk = 0 ∧ recSatDebt stRec mk = 0)
      (hInv : DebtChainInv w.progId (commitTx c metas signers sPost) pKeys' U) :
      ∃ pKeys'', DebtChainInv w.progId (commitTx c metas signers sPost) pKeys''
        (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) := by
    refine ⟨pKeys', ?_⟩
    have hEq : (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) = U := by
      funext mk
      rw [(hZ mk).1, (hZ mk).2, Nat.add_zero]
    rwa [hEq]
  have hZeroU {pKeys' : List Pubkey} (hZ : ∀ mk, recUncoveredDebt stRec mk = 0)
      (hInv : DebtChainInv w.progId (commitTx c metas signers sPost) pKeys'
        (fun mk => U mk + recSatDebt stRec mk)) :
      ∃ pKeys'', DebtChainInv w.progId (commitTx c metas signers sPost) pKeys''
        (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) := by
    refine ⟨pKeys', ?_⟩
    have hEq : (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) =
        (fun mk => U mk + recSatDebt stRec mk) := by
      funext mk
      rw [hZ mk, Nat.add_zero]
    rwa [hEq]
  cases o with
  | initDex | createMarket | updateOracle | initPortfolio | startWindDown | resolveMarket
  | closeAccount | setPortfolioMatcher =>
    obtain ⟨pKeys', hI⟩ := simple_preserves_debtChainInv (by simp) inv hB hPol h22 hRun
    exact hZero (fun _ => ⟨rfl, rfl⟩) hI
  | depositCollateral | withdrawCollateral | depositInsurance | withdrawInsurance
  | claimReward | depositBuffer | withdrawBuffer =>
    exact hZero (fun _ => ⟨rfl, rfl⟩) (vault_preserves_debtChainInv (by simp) inv hB hPol h22 hRun)
  | refreshLeg | clearDeadLeg | claimResolved =>
    exact ⟨pKeys, trade1_preserves_debtChainInv (by simp) inv hB hRun⟩
  | liquidate =>
    exact ⟨pKeys, liquidate_preserves_debtChainInv hB hInvW inv hPol h22 hSign hScope hRun⟩
  | trade =>
    exact hZeroU (fun _ => rfl) (trade_preserves_debtChainInv w hB hRun inv)
  | tradeWithMatcher =>
    exact hZeroU (fun _ => rfl) (tradeWithMatcher_preserves_debtChainInv w hB hPol inv hRun)

#print axioms DebtChainTrace.of_programAgaveTrace
#print axioms live_op_preserves_debtChainInv

end Percolator.Verify.AbstractResolveDebtSteps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtSteps."
