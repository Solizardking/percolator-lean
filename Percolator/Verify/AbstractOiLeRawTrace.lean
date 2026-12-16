import Percolator.Verify.AbstractOiLeRawKernels

/-!
# `oi ≤ rawBasis` and `RawOi` Trace Invariant from Genesis (Issue #135)

All 21 live Core ops preserve `AllMarketsOiLeRaw`:
`M.oiLong.toNat ≤ M.rawBasisLong.toNat ∧ M.oiShort.toNat ≤ M.rawBasisShort.toNat`
for every live market belonging to `w.dexKey`. In particular, this directly derives
`RawOi M` (`(M.rawBasisLong = 0 → M.oiLong = 0) ∧ (M.rawBasisShort = 0 → M.oiShort = 0)`)
from clean `InitDex` genesis along any vault-scoped Agave trace. Every statement is the
`AbstractCoreTxWireTrace` keystone at `oiLaw`.
-/

namespace Percolator.Verify.AbstractOiLeRawTrace

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open AbstractOiLeRawBase AbstractOiLeRawKernels AbstractCoreTxWireTrace

/-- All 21 live opcodes preserve `AllMarketsOiLeRaw`. -/
theorem live_op_preserves_oiLeRaw {w : TypedWorld} {o : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (inv : w.Inv c)
    (h : AllMarketsOiLeRaw w.progId w.dexKey c) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope o metas)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    AllMarketsOiLeRaw w.progId w.dexKey (commitTx c metas signers sPost) :=
  live_op_preserves oiLaw inv h bounds policy h22 signer scope run

theorem typedChainStep_preserves_oiLeRaw {w : TypedWorld} {k : StepKind}
    {c c' : AccountDb} (step : TypedChainStep w k c c') (inv : w.Inv c)
    (h : AllMarketsOiLeRaw w.progId w.dexKey c) : AllMarketsOiLeRaw w.progId w.dexKey c' :=
  typedChainStep_preserves oiLaw step inv h

theorem core_dispatch_preserves_oiLeRaw {w : TypedWorld}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix hCpi) (inv : w.Inv c)
    (h : AllMarketsOiLeRaw w.progId w.dexKey c) :
    AllMarketsOiLeRaw w.progId w.dexKey
      (executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi) :=
  core_dispatch_preserves oiLaw bounds policy h22 signer scope inv h

theorem agaveStep_preserves_oiLeRaw {w : TypedWorld}
    {c c' : AccountDb} {sg : List Pubkey} {h : w.Step c c' sg} (scope : VaultScopedStep w h)
    (inv : w.Inv c) (hOi : AllMarketsOiLeRaw w.progId w.dexKey c) :
    AllMarketsOiLeRaw w.progId w.dexKey c' :=
  agaveStep_preserves oiLaw scope inv hOi

theorem programAgaveTrace_preserves_oiLeRaw {w : TypedWorld}
    {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN} (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (hOi : AllMarketsOiLeRaw w.progId w.dexKey c0) :
    AllMarketsOiLeRaw w.progId w.dexKey cN :=
  programAgaveTrace_preserves oiLaw scope h0 hOi

/-- Every live market on a genesis-reachable Agave trace satisfies `oi ≤ rawBasis` on both sides. -/
theorem programAgaveTrace_oiLeRaw_from_genesis (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : AbstractGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : AbstractGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace) :
    AllMarketsOiLeRaw w.progId w.dexKey cN :=
  programAgaveTrace_from_genesis oiLaw w genesis step scope

/-- Corollary: `RawOi` (`rawBasis = 0 → oi = 0`) holds for every live market reachable from genesis. -/
theorem programAgaveTrace_rawOi_from_genesis (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : AbstractGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : AbstractGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace)
    {k : Pubkey} {a : ChainAcct} (hm : MarketAt w.progId w.dexKey cN k a) :
    AbstractWindDownLosingComplete.RawOi (mktOf a) :=
  (programAgaveTrace_oiLeRaw_from_genesis w genesis step scope k a hm).toRawOi

end Percolator.Verify.AbstractOiLeRawTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOiLeRawTrace."
