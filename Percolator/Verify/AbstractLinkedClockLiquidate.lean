import Percolator.Verify.AbstractLinkedClockCore
import Percolator.Verify.AbstractCore21TierA
import Percolator.Verify.AbstractVaultLpTakeoverLiqStep
import LeanSVM.Verify.Hygiene

/-!
Callee half of a clock-carrying linked Core `Liquidate` CPI (Issue #176).

`linked_liquidate_callee_refines`: when the marshaled callee state of a linked CPI is `CoreVaultStateEq` to
the top-level `serializeTx` state of the pre-CPI commit `cM`, carries a 10-byte Op 12 instruction, and the
clock-carrying callee `coreDispatchClock c` succeeds on it, then the top-level compiled `Core.dispatch` run
on `cM` succeeds with the same final memory, and its commit is an exact abstract Op 12 step
(`AbstractLiqStep` at the CPI's market and victim keys, with the instruction's mode) that is also a step of
the 21-op relation `AbstractCore21Step`. The foreign-vault side condition of the 21-op step is derived from
the pre-state premise `ForeignVaultDistinct`, as for a top-level liquidation.

Scope. This is the callee side only. It does not derive the `CoreVaultStateEq` premise from a compiled
`PercolatorVault.handleVaultTakeoverLiquidate` run (the marshal replay of the 9-account CPI with trailing
markets), and it does not relate the callee commit to the caller's commit. `PercolatorVault` Op 4 is not a
step of any trace theorem.
-/
namespace Percolator.Verify.AbstractLinkedClockLiquidate

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.TypedLiqCrossState
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCoreTradeOps
open Percolator.Verify.AbstractCore21Helpers Percolator.Verify.AbstractCore21MultiDex
open Percolator.Verify.AbstractCore21TierA Percolator.Verify.AbstractCore21ForeignFrame
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractLinkedClockCore
open Percolator.Verify.AbstractVaultLpTakeoverLiqStep

/-- A successful top-level `Core.dispatch` on a 10-byte Op 12 instruction is a `handleLiquidate` run. -/
theorem dispatch_liquidate_top {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {coreId : Pubkey} {t : SvmState} (hB : AgaveTxBounds c metas sg ix) (hSz : ix.size = 10)
    (hOp : byteArrayRead ix 0 = IxOp.liquidate)
    (hRun : Core.dispatch ACC_MEM_LO (serializeTx c metas sg ix coreId) = .ok () t) :
    handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix coreId defaultCpiHandler) = .ok () t := by
  rw [serializeTxWithCpi_default]
  have hv := serializeTx_valid_input_of_bounds c metas sg ix coreId hB
  rw [hSz] at hv
  have hRead := serializeTx_ix_byte c metas sg ix coreId hB.2.2 (show 0 < ix.size by omega)
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at hRead
  exact dispatch_liquidate_op hv (hRead.trans hOp) hRun

/-- **Callee Half of the Linked Core `Liquidate` CPI**: the clock-carrying callee run refines the exact
    abstract Op 12 step on the pre-CPI commit, as a step of the 21-op relation. -/
theorem linked_liquidate_callee_refines {coreId dexKey : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {sMid cs cs' : SvmState} {cpiMetas : List TxAccMeta} {cpiSg : List Pubkey}
    {cpiIx : ByteArray} {w : AbstractWorld}
    (hR : AbsRel coreId (commitTx c metas sg sMid) w)
    (hVSpl : SingleDexHasVaultSpl coreId (commitTx c metas sg sMid) dexKey)
    (hV0 : SingleDexHasVaultSpl coreId (commitTx c metas sg sMid) (metaKeyOrZero cpiMetas 0))
    (hDisj : ForeignVaultDistinct coreId dexKey (commitTx c metas sg sMid) (metaKeyOrZero cpiMetas 0))
    (hB : AgaveTxBounds (commitTx c metas sg sMid) cpiMetas cpiSg cpiIx) (hSz : cpiIx.size = 10)
    (hOp : byteArrayRead cpiIx 0 = IxOp.liquidate)
    (hEq : CoreVaultStateEq cs (serializeTx (commitTx c metas sg sMid) cpiMetas cpiSg cpiIx coreId))
    (hRun : coreDispatchClock c ACC_MEM_LO cs = .ok () cs') :
    ∃ t w', cs'.mem = t.mem ∧
      Core.dispatch ACC_MEM_LO (serializeTx (commitTx c metas sg sMid) cpiMetas cpiSg cpiIx coreId) = .ok () t ∧
      AbsRel coreId (commitTx (commitTx c metas sg sMid) cpiMetas cpiSg t) w' ∧
      AbstractLiqStep (metaKeyOrZero cpiMetas 1) (metaKeyOrZero cpiMetas 2) (decide (liqIxMode cpiIx = 1)) w w' ∧
      AbstractCore21Step dexKey w w' := by
  obtain ⟨t, hTop, hMem⟩ := linked_dispatch_replay hEq hRun
  have hLiq := dispatch_liquidate_top hB hSz hOp hTop
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave coreId
  obtain ⟨w', hR', hStep⟩ := compiled_op12_refines_at hR (lift_single_vault_spl hR hV0) hB hPol hLiq
  obtain ⟨w'', hR'', h21⟩ := compiled_core21_refines coreId dexKey defaultCpiHandler _ _ w hR
    (compiledCore21_of_foreignLiq hR hVSpl hV0 hB hPol hLiq hDisj)
  exact ⟨t, w', hMem, hTop, hR', hStep, AbsRel.unique hR'' hR' ▸ h21⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedClockLiquidate."
end Percolator.Verify.AbstractLinkedClockLiquidate
