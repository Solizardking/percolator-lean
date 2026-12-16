import Percolator.Verify.AbstractVaultLinkedWithdrawFull
import LeanSVM.Verify.Hygiene

/-!
Compiled `PercolatorVault` Op 3 (`WithdrawVault`) with its PDA-signed linked Core Op 7 `WithdrawCollateral`
CPI under the clock-carrying callee, refined to the exact top-level `AbstractCoreStep` over `AbsRel`
(Issue #176, partial).

The handler run is on `serializeLinkedCoreTx` under `linkedCoreClock coreId c`, so the Core callee reads the
caller's Clock. No `TypedWorld` invariant, snapshot or postcondition is assumed. A paying withdrawal commits
a chain whose Core world is reached by the exact `WithdrawCollateral` step, and a zero-payout burn leaves
the Core world unchanged.

Scope, stated as premises. `hLen11`: the transaction carries exactly the eleven fixed accounts, so the CPI
has no trailing market accounts (a vault portfolio with open legs needs them and is not covered). `hPart`:
the burn (instruction bytes 1 to 8) is not the whole share balance of the receipt at account 1, so the
receipt is not closed and no lamports move before the CPI. A
full-burn withdrawal and a withdrawal with trailing markets are NOT covered by this theorem.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdraw

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractInsLinkedDeposit
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractVaultLinkedWithdrawFull

/-- **Linked vault withdrawal as a top-level Core step** (eleven accounts, partial burn): every successful
    compiled `handleWithdrawVault` on a linked Core transaction under the clock-carrying callee commits a
    chain whose Core world is reached by the exact `AbstractCoreStep` (`WithdrawCollateral`) from the
    pre-state world, or is the pre-state world when the payout is zero. -/
theorem vault_withdraw_linked_core_refines {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {post : SvmState} {w : AbstractWorld}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : vaultId ≠ coreId) (hNeSpl : vaultId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hLen11 : metas.length = 11)
    (hPart : byteArrayReadU64 ix 1 ≠
      byteArrayReadU64 (c.acctOrEmpty (metaKeyOrZero metas 1)).data PvRecOff.shares.toNat)
    (hCore10 : metaKeyOrZero metas 10 = coreId)
    (hV : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 4))
    (hRun : PercolatorVault.handleWithdrawVault ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) = .ok () post) :
    ∃ w', AbsRel coreId (commitTx c metas sg post) w' ∧ (AbstractCoreStep w w' ∨ w' = w) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w', hR', hStep, -⟩ :=
    vault_withdraw_linked_full hR bounds hNeCore hNeSpl hNe22 hLen11 hPart hCore10 hV hRun
  exact ⟨w', hR', hStep⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdraw."
end Percolator.Verify.AbstractVaultLinkedWithdraw
