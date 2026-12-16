import Percolator.Verify.AbstractMarketSumsLaw
import Percolator.Verify.AbstractPortfolioSumsTrace
import Percolator.Verify.AbstractGenesisReachable
import LeanSVM.Verify.Hygiene
/-!
# `MarketSums` along Agave traces (percolator-lean#78, market half)

All 21 live Core ops preserve `MarketSums`, unconditionally, by the `AbstractCoreRelWire` keystone at `msLaw`:
* `live_op_preserves_marketSums` is the keystone's op dispatch at the market-credit measure,
* the step is lifted through `TypedChainStep`, `Core.dispatch`, `ProgramAgaveStep` and `VaultScopedTrace`,
* from a clean `InitDex` genesis the market sum holds along every vault-scoped trace,
* `bucketSums_of_sums` combines it with `PortfolioSums` into `TypedChainBucketSumsConserved`.
-/
namespace Percolator.Verify.AbstractMarketSumsTrace
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedChainSums.Transport AbstractMarketSumsT4 Classical AbstractMarketSumsTransport AbstractMarketSumsT1
open AbstractCoreRelWireT4Commit (creditAt_zero_off)
theorem portfolioCreditAt_zero_off {p d : Pubkey} {db : AccountDb} {keys : List Pubkey}
    (cover : ∀ k a, PortfolioAt p d db k a → k ∈ keys) {k : Pubkey} (no : k ∉ keys) :
    portfolioCreditAt p d db k = 0 := by
  unfold portfolioCreditAt accountCreditAt
  cases ha : db.accts k with
  | none => rfl
  | some a =>
    have live : ¬ (IsPflAcct p a ∧ (pflOf a).dex = d) := fun h => no (cover k a ⟨ha, h⟩)
    simp [live]
/-- The two separately maintained sums combine into the single bucket-sum witness. -/
theorem bucketSums_of_sums {p d : Pubkey} {db : AccountDb} (hp : PortfolioSums p db d)
    (hm : MarketSums p db d) : TypedChainBucketSumsConserved p db d := by
  obtain ⟨pKeys, pNd, pCover, pSum⟩ := hp
  obtain ⟨mKeys, mNd, mCover, mSum⟩ := hm
  have memK (k : Pubkey) : k ∈ pKeys ++ mKeys.filter (fun x => decide (x ∉ pKeys)) ↔
      k ∈ pKeys ∨ k ∈ mKeys := by
    by_cases h : k ∈ pKeys
    · simp [h]
    · simp [h]
  have nd : (pKeys ++ mKeys.filter (fun x => decide (x ∉ pKeys))).Nodup := by
    refine List.nodup_append.mpr ⟨pNd, mNd.sublist (List.filter_sublist), fun a ha b hb eq => ?_⟩
    obtain ⟨_, no⟩ := List.mem_filter.mp hb
    have no' : b ∉ pKeys := by simpa using no
    exact no' (eq ▸ ha)
  refine ⟨_, nd, fun k a h => (memK k).mpr (Or.inl (pCover k a h)),
    fun k a h => (memK k).mpr (Or.inr (mCover k a h)), ?_, ?_⟩
  · rw [← pSum]
    exact sumListMap_eq_of_zero_off _ nd pNd
      (fun k no => portfolioCreditAt_zero_off pCover fun mem => no ((memK k).mpr (Or.inl mem)))
      (fun k no => portfolioCreditAt_zero_off pCover no)
  · rw [← mSum]
    exact sumListMap_eq_of_zero_off _ nd mNd
      (fun k no => creditAt_zero_off (L := ms) mCover fun mem => no ((memK k).mpr (Or.inr mem)))
      (fun k no => creditAt_zero_off (L := ms) mCover no)
/-- All 21 live opcodes preserve `MarketSums`. -/
theorem live_op_preserves_marketSums {w : TypedWorld} {o : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (inv : w.Inv c)
    (sums : MarketSums w.progId c w.dexKey) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope o metas)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey :=
  AbstractCoreRelWireTrace.live_op_preserves msLaw inv sums bounds policy h22 signer scope run
theorem typedChainStep_preserves_marketSums {w : TypedWorld} {k : StepKind}
    {c c' : AccountDb} (step : TypedChainStep w k c c') (inv : w.Inv c)
    (sums : MarketSums w.progId c w.dexKey) : MarketSums w.progId c' w.dexKey :=
  AbstractCoreRelWireTrace.typedChainStep_preserves msLaw step inv sums
theorem core_dispatch_preserves_marketSums {w : TypedWorld}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix hCpi) (inv : w.Inv c)
    (sums : MarketSums w.progId c w.dexKey) :
    MarketSums w.progId
      (executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi) w.dexKey :=
  AbstractCoreRelWireTrace.core_dispatch_preserves msLaw bounds policy h22 signer scope inv sums
theorem agaveStep_preserves_marketSums {w : TypedWorld}
    {c c' : AccountDb} {sg : List Pubkey} {h : w.Step c c' sg} (scope : VaultScopedStep w h) (inv : w.Inv c)
    (sums : MarketSums w.progId c w.dexKey) :
    MarketSums w.progId c' w.dexKey :=
  AbstractCoreRelWireTrace.agaveStep_preserves msLaw scope inv sums
theorem programAgaveTrace_preserves_marketSums {w : TypedWorld}
    {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN} (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (sums : MarketSums w.progId c0 w.dexKey) :
    MarketSums w.progId cN w.dexKey :=
  AbstractCoreRelWireTrace.programAgaveTrace_preserves msLaw scope h0 sums
theorem programAgaveTrace_marketSums_from_genesis (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : AbstractGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : AbstractGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace) :
    w.Inv cN ∧ MarketSums w.progId cN w.dexKey :=
  have start := AbstractGenesisReachable.genesis_initDex_establishes_fullInv w genesis step
  ⟨(TypedComposition.programAgaveTrace_preserves_globalInv w scope start.1).1,
    programAgaveTrace_preserves_marketSums scope start.1
      (MarketSums.of_typedChainBucketSumsConserved start.2)⟩
/-- Combined: global invariant and both bucket sums from a clean InitDex genesis. -/
theorem programAgaveTrace_bucketSums_from_genesis (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : AbstractGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : AbstractGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace) :
    w.Inv cN ∧ TypedChainBucketSumsConserved w.progId cN w.dexKey :=
  have market := programAgaveTrace_marketSums_from_genesis w genesis step scope
  have portfolio := AbstractPortfolioSumsTrace.programAgaveTrace_portfolioSums_from_genesis w genesis step scope
  ⟨market.1, bucketSums_of_sums portfolio.2 market.2⟩
/-- **P0.1.** `TypedChainFullInvAt` (global invariant and both bucket sums) is preserved along every
vault-scoped Agave trace from an arbitrary valid initial full state. -/
theorem programAgaveTrace_preserves_fullInv (w : TypedWorld) {c0 cN : AccountDb}
    {tr : w.AgaveTrace c0 cN} (scope : VaultScopedTrace w tr)
    (h0 : TypedChainFullInvAt w.progId w.vaultKey c0 w.dexKey) :
    TypedChainFullInvAt w.progId w.vaultKey cN w.dexKey :=
  ⟨(TypedComposition.programAgaveTrace_preserves_globalInv w scope h0.1).1,
    bucketSums_of_sums
      (AbstractPortfolioSumsTrace.programAgaveTrace_preserves_portfolioSums scope h0.1
        (PortfolioSums.of_typedChainBucketSumsConserved h0.2))
      (programAgaveTrace_preserves_marketSums scope h0.1
        (MarketSums.of_typedChainBucketSumsConserved h0.2))⟩
end Percolator.Verify.AbstractMarketSumsTrace
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMarketSumsTrace."
