import Percolator.Verify.AbstractCoreRelWireSimple
import Percolator.Verify.AbstractCoreRelWireT2
import Percolator.Verify.AbstractCoreRelWireT4
import Percolator.Verify.AbstractGenesisReachable
import LeanSVM.Verify.Hygiene

/-!
# The `AbstractCoreRelWire` keystone: any lawful sum measure is a trace invariant

For every measure `L` (market value `mv`, DEX total `dv`) with a `SumLaw L`, all 21 live Core ops
preserve the cross-account conservation `Sums L`, hence so do typed chain steps, Core dispatch,
vault-scoped Agave steps and traces, and `Sums L` holds along every trace from a clean `InitDex`
genesis whose fresh DEX total is zero. A downstream conservation tower instantiates this leaf with
its `SumLaw` and inherits the whole transaction wiring.
-/

namespace Percolator.Verify.AbstractCoreRelWireTrace

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open Classical AbstractCoreRelWireBase AbstractCoreRelWireLaw

variable {L : Meas}

/-- With no live market the sum is empty, so a zero DEX total establishes `Sums L`. -/
theorem sums_of_no_market {p d : Pubkey} {db : AccountDb} (no : ∀ k a, ¬ MarketAt p d db k a)
    (zero : L.dv (dexOf (db.acctOrEmpty d)) = 0) : Sums L p db d :=
  ⟨[], List.nodup_nil, fun k a h => (no k a h).elim, zero.symm⟩

/-- All 21 live opcodes preserve `Sums L` for any lawful measure. -/
theorem live_op_preserves (law : SumLaw L) {w : TypedWorld} {o : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (inv : w.Inv c)
    (sums : Sums L w.progId c w.dexKey) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope o metas)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    Sums L w.progId (commitTx c metas signers sPost) w.dexKey := by
  cases o
  all_goals first
    | (refine AbstractCoreRelWireVault.vault_preserves law ?_ inv sums bounds policy h22 run
       decide)
    | (refine AbstractCoreRelWireSimple.simple_preserves law ?_ inv sums bounds policy h22 run
       decide)
    | (refine AbstractCoreRelWireT1.trade1_preserves law ?_ inv sums bounds policy run
       decide)
    | exact AbstractCoreRelWireT2.liquidate_preserves law bounds inv sums policy h22 signer scope run
    | exact AbstractCoreRelWireT3.trade_preserves law w inv bounds run sums
    | exact AbstractCoreRelWireT4.tradeWithMatcher_preserves law w inv bounds policy sums run

theorem typedChainStep_preserves (law : SumLaw L) {w : TypedWorld} {k : StepKind}
    {c c' : AccountDb} (step : TypedChainStep w k c c') (inv : w.Inv c)
    (sums : Sums L w.progId c w.dexKey) : Sums L w.progId c' w.dexKey := by
  cases step with
  | tick hAccts => exact sums.of_accts_eq hAccts
  | external ext hNe hExt => exact Sums.of_external sums inv hNe hExt
  | failed => exact sums
  | live o c metas signers ix hCpi sPost hB hPol h22 hSign hRun hScope =>
    exact live_op_preserves law inv sums hB hPol h22 hSign hScope hRun

theorem core_dispatch_preserves (law : SumLaw L) {w : TypedWorld}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix hCpi) (inv : w.Inv c)
    (sums : Sums L w.progId c w.dexKey) :
    Sums L w.progId
      (executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi) w.dexKey :=
  (typed_of_exec w bounds policy h22 signer scope).elim fun _ step =>
    typedChainStep_preserves law step inv sums

theorem agaveStep_preserves (law : SumLaw L) {w : TypedWorld}
    {c c' : AccountDb} {sg : List Pubkey} {h : w.Step c c' sg} (scope : VaultScopedStep w h) (inv : w.Inv c)
    (sums : Sums L w.progId c w.dexKey) :
    Sums L w.progId c' w.dexKey :=
  scope.typed.elim fun _ step => typedChainStep_preserves law step inv sums

theorem programAgaveTrace_preserves (law : SumLaw L) {w : TypedWorld}
    {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN} (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (sums : Sums L w.progId c0 w.dexKey) :
    Sums L w.progId cN w.dexKey := by
  induction scope with
  | refl => exact sums
  | step pre sc ih =>
    exact agaveStep_preserves law sc
      (TypedComposition.programAgaveTrace_preserves_globalInv w pre h0).1 ih

/-- `Sums L` holds along every vault-scoped trace from a clean `InitDex` genesis, for any lawful
measure whose total vanishes on the freshly initialised DEX. -/
theorem programAgaveTrace_from_genesis (law : SumLaw L) (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : AbstractGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : AbstractGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    (zero : L.dv (dexOf (c1.acctOrEmpty w.dexKey)) = 0)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace) :
    w.Inv cN ∧ Sums L w.progId cN w.dexKey :=
  have start := AbstractGenesisReachable.genesis_initDex_establishes_globalInv w genesis step
  ⟨(TypedComposition.programAgaveTrace_preserves_globalInv w scope start.1).1,
    programAgaveTrace_preserves law scope start.1
      (sums_of_no_market (fun k a h => start.2.noMarket k a h.1 h.2.1) zero)⟩

end Percolator.Verify.AbstractCoreRelWireTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreRelWireTrace."
