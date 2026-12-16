import Percolator.Verify.AbstractCoreTxWireVault
import Percolator.Verify.AbstractCoreTxWireSimple
import Percolator.Verify.AbstractCoreTxWireT1
import Percolator.Verify.AbstractCoreTxWireT2
import Percolator.Verify.AbstractCoreTxWireT3
import Percolator.Verify.AbstractCoreTxWireT4

/-!
# The `AbstractCoreTxWire` keystone: any lawful per-market predicate is a trace invariant

For every `P : Market → Prop` with a `MktLaw P`, all 21 live Core ops preserve `AllMkts P`, hence
so do typed chain steps, Core dispatch, vault-scoped Agave steps and traces, and `AllMkts P` holds
for every live market reachable from clean `InitDex` genesis. A downstream universal tower
instantiates this leaf with its `MktLaw` and inherits the whole transaction wiring.
-/

namespace Percolator.Verify.AbstractCoreTxWireTrace

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open AbstractCoreTxWireBase AbstractCoreTxWireLaw

variable {P : Market → Prop}

/-- All 21 live opcodes preserve `AllMkts P` for any lawful `P`. -/
theorem live_op_preserves (law : MktLaw P) {w : TypedWorld} {o : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (inv : w.Inv c)
    (h : AllMkts P w.progId w.dexKey c) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope o metas)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    AllMkts P w.progId w.dexKey (commitTx c metas signers sPost) := by
  cases o
  all_goals first
    | (refine AbstractCoreTxWireVault.vault_preserves law ?_ h bounds policy h22 run
       decide)
    | (refine AbstractCoreTxWireSimple.simple_preserves law ?_ h bounds policy h22 run
       decide)
    | (refine AbstractCoreTxWireT1.trade1_preserves law ?_ h bounds run
       decide)
    | exact AbstractCoreTxWireT2.liquidate_preserves law bounds inv h policy h22 signer scope run
    | exact AbstractCoreTxWireT3.trade_preserves law w bounds run h
    | exact AbstractCoreTxWireT4.tradeWithMatcher_preserves law w bounds policy h run

theorem typedChainStep_preserves (law : MktLaw P) {w : TypedWorld} {k : StepKind}
    {c c' : AccountDb} (step : TypedChainStep w k c c') (inv : w.Inv c)
    (h : AllMkts P w.progId w.dexKey c) : AllMkts P w.progId w.dexKey c' := by
  cases step with
  | tick hAccts => exact AllMkts.of_accts_eq h hAccts
  | external ext hNe hExt => exact AllMkts.of_external h hNe hExt
  | failed => exact h
  | live o c metas signers ix hCpi sPost hB hPol h22 hSign hRun hScope =>
    exact live_op_preserves law inv h hB hPol h22 hSign hScope hRun

theorem core_dispatch_preserves (law : MktLaw P) {w : TypedWorld}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix hCpi) (inv : w.Inv c)
    (h : AllMkts P w.progId w.dexKey c) :
    AllMkts P w.progId w.dexKey
      (executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi) :=
  (typed_of_exec w bounds policy h22 signer scope).elim fun _ step =>
    typedChainStep_preserves law step inv h

theorem agaveStep_preserves (law : MktLaw P) {w : TypedWorld}
    {c c' : AccountDb} {sg : List Pubkey} {h : w.Step c c' sg} (scope : VaultScopedStep w h)
    (inv : w.Inv c) (hOi : AllMkts P w.progId w.dexKey c) :
    AllMkts P w.progId w.dexKey c' :=
  scope.typed.elim fun _ step => typedChainStep_preserves law step inv hOi

theorem programAgaveTrace_preserves (law : MktLaw P) {w : TypedWorld}
    {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN} (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (hOi : AllMkts P w.progId w.dexKey c0) :
    AllMkts P w.progId w.dexKey cN := by
  induction scope with
  | refl => exact hOi
  | step pre sc ih =>
    exact agaveStep_preserves law sc
      (TypedComposition.programAgaveTrace_preserves_globalInv w pre h0).1 ih

/-- Every live market on a genesis-reachable Agave trace satisfies any lawful `P`. -/
theorem programAgaveTrace_from_genesis (law : MktLaw P) (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : AbstractGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : AbstractGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace) :
    AllMkts P w.progId w.dexKey cN :=
  have start := AbstractGenesisReachable.genesis_initDex_establishes_globalInv w genesis step
  programAgaveTrace_preserves law scope start.1 (AllMkts.of_initDex_genesis P w genesis step)

end Percolator.Verify.AbstractCoreTxWireTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreTxWireTrace."
