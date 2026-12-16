import Percolator.Verify.TypedResolveDebtT40
import Percolator.Verify.TypedResolveDebtT4C
/-! Main module `TypedResolveDebtT4` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtT4
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition TypedTradeWire3 AbstractMarketSumsT1 AbstractMarketSumsT3
open AbstractMarketSumsT4 TypedChainSums AbstractMarketSumsTransport TxCommitFrame Classical
open TypedResolveFrontedDebt TypedPnlSolvent
open TypedResolveDebtBase TypedResolveDebtKernelsA TypedResolveDebtKernels
open TypedResolveDebtLegOps TypedResolveDebtLegKernels TypedResolveDebtDmp
open TypedResolveDebtT1A TypedResolveDebtT2D TypedResolveDebtT2E TypedResolveDebtVault
open TypedResolveDebtTradeRules TypedResolveDebtTradeCoreA TypedResolveDebtTradeCore
open TypedResolveDebtT3 TypedResolveDebtT4Loop TypedResolveDebtT4A TypedResolveDebtT4B TypedResolveDebtT4C
open Percolator.Verify.TypedResolveDebtT40
export Percolator.Verify.TypedResolveDebtT40 (list_le_sum_of_mem op23_debt_commit)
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

#print axioms tradeWithMatcher_preserves_debtChainInv

end Percolator.Verify.TypedResolveDebtT4

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtT4."
