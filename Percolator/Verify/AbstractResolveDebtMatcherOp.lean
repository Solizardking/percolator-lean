import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtMatcherCommit
import Percolator.Verify.AbstractResolveDebtMatcherFrame
/-!
# Op 23 (`tradeWithMatcher`) preserves `DebtChainInv` (Issue #171)

`tradeWithMatcher_preserves_debtChainInv`, with the statement of the former `AbstractResolveDebtT4`,
over the handler factorization `AbstractExactCoreSpecMatcherHandler` and the per-iteration loop
factorization `AbstractExactCoreSpecMatcherLoop`.
-/
namespace Percolator.Verify.AbstractResolveDebtMatcherOp
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition AbstractTradeWire3 AbstractMarketSumsT1 AbstractMarketSumsT3
open AbstractMarketSumsT4 TypedChainSums AbstractMarketSumsTransport TxCommitFrame Classical
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtClaim AbstractResolveDebtDust AbstractResolveDebtT2D AbstractResolveDebtT2E
open AbstractResolveDebtVault
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeCoreA AbstractResolveDebtNettedTop
open AbstractResolveDebtTradeOp AbstractResolveDebtMatcherLoop AbstractResolveDebtMatcherPre
open AbstractResolveDebtMatcherRun
open AbstractResolveDebtMatcherFrame
open Percolator.Verify.AbstractResolveDebtMatcherCommit
export Percolator.Verify.AbstractResolveDebtMatcherCommit (op23_debt_commit)
export Percolator.Verify.AbstractResolveDebtMatcherBase (list_le_sum_of_mem)
/-- Op 23 (`tradeWithMatcher`) preserves `DebtChainInv`. -/
theorem tradeWithMatcher_preserves_debtChainInv (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} {hCpi : VerifyCpiHandler} {pKeys : List Pubkey} {U : Pubkey → Nat}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (inv : DebtChainInv w.progId c pKeys U)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) =
      .ok () sPost) :
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys
      (fun mk => U mk + recSatDebt ⟨.live .tradeWithMatcher, c, commitTx c metas signers sPost, metas, ix⟩ mk) :=
  (op23_debt_prefix w hB hPol run).elim fun p =>
    (op23_run_debt_loop (fullBundle hB w.progId) inv p).elim fun l =>
      (op23_post_frame (fullBundle hB w.progId) p l.hMktPreEq).elim
        (op23_debt_commit (fullBundle hB w.progId) inv p l)

end Percolator.Verify.AbstractResolveDebtMatcherOp

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtMatcherOp."
