import Percolator.Verify.AbstractPoolBucketRules
import LeanSVM.Verify.Hygiene

/-!
# Per-Bucket (`insurance` / `buffer`) Sum Conservation Along Agave Traces (Issues #136, #171)

All 21 live Core ops unconditionally preserve `PoolBucketSum kind` for both insurance (`kind = 0`,
`∑ m.insurance = d.totalInsurance`) and buffer (`kind ≠ 0`, `∑ m.buffer = d.totalBuffer`). Each
theorem is the `AbstractCoreRelWire` keystone at the lawful per-bucket measure (`pbLaw kind`):
* `live_op_preserves_poolBucketSum` is the keystone's dispatch over every `LiveOp`,
* lifted through `TypedChainStep`, `Core.dispatch`, `ProgramAgaveStep`, and `VaultScopedTrace`,
* `programAgaveTrace_poolBucketSum_from_genesis` establishes `PoolBucketSum kind` from a clean
  `InitDex` genesis along any vault-scoped Agave trace.
-/

namespace Percolator.Verify.AbstractPoolBucketTrace

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open TypedGenesisNonFlatBacking AbstractPoolBucketBase

/-- All 21 live opcodes preserve `PoolBucketSum kind`. -/
theorem live_op_preserves_poolBucketSum {kind : UInt8} {w : TypedWorld} {o : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (inv : w.Inv c)
    (sums : PoolBucketSum kind w.progId c w.dexKey) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope o metas)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    PoolBucketSum kind w.progId (commitTx c metas signers sPost) w.dexKey :=
  AbstractCoreRelWireTrace.live_op_preserves (pbLaw kind) inv sums bounds policy h22 signer scope run

theorem typedChainStep_preserves_poolBucketSum {kind : UInt8} {w : TypedWorld} {k : StepKind}
    {c c' : AccountDb} (step : TypedChainStep w k c c') (inv : w.Inv c)
    (sums : PoolBucketSum kind w.progId c w.dexKey) : PoolBucketSum kind w.progId c' w.dexKey :=
  AbstractCoreRelWireTrace.typedChainStep_preserves (pbLaw kind) step inv sums

theorem core_dispatch_preserves_poolBucketSum {kind : UInt8} {w : TypedWorld}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix hCpi) (inv : w.Inv c)
    (sums : PoolBucketSum kind w.progId c w.dexKey) :
    PoolBucketSum kind w.progId
      (executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi) w.dexKey :=
  AbstractCoreRelWireTrace.core_dispatch_preserves (pbLaw kind) bounds policy h22 signer scope inv sums

theorem agaveStep_preserves_poolBucketSum {kind : UInt8} {w : TypedWorld}
    {c c' : AccountDb} {sg : List Pubkey} {h : w.Step c c' sg} (scope : VaultScopedStep w h)
    (inv : w.Inv c) (sums : PoolBucketSum kind w.progId c w.dexKey) :
    PoolBucketSum kind w.progId c' w.dexKey :=
  AbstractCoreRelWireTrace.agaveStep_preserves (pbLaw kind) scope inv sums

theorem programAgaveTrace_preserves_poolBucketSum {kind : UInt8} {w : TypedWorld}
    {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN} (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (sums : PoolBucketSum kind w.progId c0 w.dexKey) :
    PoolBucketSum kind w.progId cN w.dexKey :=
  AbstractCoreRelWireTrace.programAgaveTrace_preserves (pbLaw kind) scope h0 sums

/-- Unconditional genesis-to-trace per-bucket sum (`kind = 0`: insurance, `kind ≠ 0`: buffer). -/
theorem programAgaveTrace_poolBucketSum_from_genesis (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey} (kind : UInt8)
    (genesis : AbstractGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : AbstractGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace) :
    PoolBucketSum kind w.progId cN w.dexKey :=
  have start := AbstractGenesisReachable.genesis_initDex_establishes_globalInv w genesis step
  programAgaveTrace_preserves_poolBucketSum scope start.1
    (PoolBucketSum.of_initDex_genesis w kind genesis step)

end Percolator.Verify.AbstractPoolBucketTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractPoolBucketTrace."
