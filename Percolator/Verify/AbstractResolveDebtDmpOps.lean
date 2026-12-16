import Percolator.Verify.AbstractResolveDebtRefresh
import Percolator.Verify.AbstractResolveDebtClear
import Percolator.Verify.AbstractResolveDebtClaim
import LeanSVM.Verify.Hygiene
/-! Dispatch of the three dex/market/portfolio leg ops (Ops 10, 13, 17) for `DebtChainInv` (Issues #158, #171). -/
namespace Percolator.Verify.AbstractResolveDebtDmpOps
open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts
open TypedChainComposition AbstractResolveDebtBase
open AbstractResolveDebtRefresh AbstractResolveDebtClear AbstractResolveDebtClaim
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler} {pKeys : List Pubkey} {U : Pubkey → Nat}

/-- All three T1 DMP ops (`refreshLeg`, `clearDeadLeg`, `claimResolved`) preserve `DebtChainInv`. -/
theorem trade1_preserves_debtChainInv {o : LiveOp}
    (scope : o ∈ [.refreshLeg, .clearDeadLeg, .claimResolved])
    (inv : DebtChainInv w.progId c pKeys U) (bounds : AgaveTxBounds c metas signers ix)
    (run : o.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    let stRec : DebtStepRec :=
      { kind := .live o, pre := c, post := commitTx c metas signers sPost,
        metas := metas, ix := ix }
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys
      (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) := by
  cases o
  all_goals simp at scope
  case refreshLeg => exact refreshLeg_preserves_debtChainInv inv bounds run
  case clearDeadLeg => exact clearDeadLeg_preserves_debtChainInv inv bounds run
  case claimResolved =>
    intro stRec
    have hZ : (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) = U := by
      funext mk
      simp [stRec, recUncoveredDebt, recSatDebt]
    rw [hZ]
    exact claimResolved_preserves_debtChainInv inv bounds run

end Percolator.Verify.AbstractResolveDebtDmpOps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtDmpOps."
