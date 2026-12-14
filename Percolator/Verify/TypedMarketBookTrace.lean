import Percolator.Verify.TypedMarketBookClose
import Percolator.Verify.TypedMarketBookT1
import Percolator.Verify.TypedMarketBookT2
import Percolator.Verify.TypedMarketBookT3
import Percolator.Verify.TypedMarketBookT4
import Percolator.Verify.TypedMarketSumsTrace
import Percolator.Verify.TypedMarketStatusTrace

/-!
# Genesis-Reachable `MarketBookInv` & `GenesisBookInv` Trace Theorem (Issue #146)

Composes all 21 live Core ops (`Vault`, `Simple`, `T1`, `T2`, `T3`, `T4`) into the
trace-level preservation theorems for `MarketBookInv` (`ResidualSum ∧ AllMarketsResolvedInv ∧
MarketLegBookInv`) and `0 < dex.nextMarketId`, and packages the full genesis-derived invariant
`GenesisBookInv` (combining `GenesisInv`, `PoolBucketSum 0`, `MarketBookInv`, and `0 < nextMarketId`).
-/

namespace Percolator.Verify.TypedMarketBookTrace

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedGenesisNonFlatBacking TypedPoolBucketBase TypedWindDownAndLiveness TypedWindDownTrace
open TypedOutageExit TypedWindDownComplete TypedWindDownMulti TypedWindDownPlan
open TypedWindDownReachableAux TypedMarketBookBase

/-- All 21 live Core opcodes preserve `MarketBookInv` and `0 < dex.nextMarketId`. -/
theorem live_op_preserves_marketBookInv {w : TypedWorld} {o : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (inv : w.Inv c)
    (h : MarketBookInv w.progId w.dexKey c)
    (hNext : 0 < (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId.toNat)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope o metas)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers sPost) ∧
    0 < (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).nextMarketId.toNat := by
  cases o
  all_goals first
    | (have r := TypedMarketBookVault.vault_preserves_marketBookInv (by decide) inv h bounds policy h22 run
       exact ⟨r.1, Nat.lt_of_lt_of_le hNext r.2⟩)
    | exact TypedMarketBookClose.simple_preserves_marketBookInv (by decide) inv h hNext bounds policy h22 run
    | (have r := TypedMarketBookT1.trade1_preserves_marketBookInv (by decide) inv h bounds run
       exact ⟨r.1, r.2.symm ▸ hNext⟩)
    | (have r := TypedMarketBookT2.liquidate_preserves_marketBookInv bounds inv h policy h22 signer scope run
       exact ⟨r.1, r.2.symm ▸ hNext⟩)
    | (have r := TypedMarketBookT3.trade_preserves_marketBookInv w inv bounds run h
       exact ⟨r.1, r.2.symm ▸ hNext⟩)
    | (have r := TypedMarketBookT4.tradeWithMatcher_preserves_marketBookInv w inv bounds policy h run
       exact ⟨r.1, r.2.symm ▸ hNext⟩)

theorem typedChainStep_preserves_marketBookInv {w : TypedWorld} {k : StepKind}
    {c c' : AccountDb} (step : TypedChainStep w k c c') (inv : w.Inv c)
    (h : MarketBookInv w.progId w.dexKey c)
    (hNext : 0 < (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId.toNat) :
    MarketBookInv w.progId w.dexKey c' ∧
    0 < (dexOf (c'.acctOrEmpty w.dexKey)).nextMarketId.toNat := by
  cases step with
  | tick hAccts =>
    refine ⟨MarketBookInv.of_accts_eq h hAccts, ?_⟩
    cases c
    cases hAccts
    exact hNext
  | external ext hNe hExt =>
    have ⟨dex, _, hd, owned, _⟩ := inv
    obtain ⟨_, _, hd'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt hd owned.1
    have hEq : dexOf (c'.acctOrEmpty w.dexKey) = dexOf (c.acctOrEmpty w.dexKey) := by
      simp only [Chain.acctOrEmpty, hd', hd]
      rfl
    exact ⟨MarketBookInv.of_external h inv hNe hExt, hEq ▸ hNext⟩
  | failed => exact ⟨h, hNext⟩
  | live o c metas signers ix hCpi sPost hB hPol h22 hSign hRun hScope =>
    exact live_op_preserves_marketBookInv inv h hNext hB hPol h22 hSign hScope hRun

theorem core_dispatch_preserves_marketBookInv {w : TypedWorld}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix hCpi) (inv : w.Inv c)
    (h : MarketBookInv w.progId w.dexKey c)
    (hNext : 0 < (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId.toNat) :
    let post := executeChainTxnWithCpi c w.progId Percolator.Core.dispatch metas signers ix hCpi
    MarketBookInv w.progId w.dexKey post ∧
    0 < (dexOf (post.acctOrEmpty w.dexKey)).nextMarketId.toNat :=
  (typed_of_exec w bounds policy h22 signer scope).elim fun _ step =>
    typedChainStep_preserves_marketBookInv step inv h hNext

theorem agaveStep_preserves_marketBookInv {w : TypedWorld}
    {c c' : AccountDb} {sg : List Pubkey} {h : w.Step c c' sg} (scope : VaultScopedStep w h)
    (inv : w.Inv c) (hB : MarketBookInv w.progId w.dexKey c)
    (hNext : 0 < (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId.toNat) :
    MarketBookInv w.progId w.dexKey c' ∧
    0 < (dexOf (c'.acctOrEmpty w.dexKey)).nextMarketId.toNat :=
  scope.typed.elim fun _ step => typedChainStep_preserves_marketBookInv step inv hB hNext

theorem programAgaveTrace_preserves_marketBookInv {w : TypedWorld}
    {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN} (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (hB : MarketBookInv w.progId w.dexKey c0)
    (hNext : 0 < (dexOf (c0.acctOrEmpty w.dexKey)).nextMarketId.toNat) :
    MarketBookInv w.progId w.dexKey cN ∧
    0 < (dexOf (cN.acctOrEmpty w.dexKey)).nextMarketId.toNat := by
  induction scope with
  | refl => exact ⟨hB, hNext⟩
  | step pre sc ih =>
    exact agaveStep_preserves_marketBookInv sc
      (TypedComposition.programAgaveTrace_preserves_globalInv w pre h0).1 ih.1 ih.2

/-- Every state reachable from clean `InitDex` genesis along any vault-scoped Agave trace
    satisfies `MarketBookInv` (`ResidualSum`, `AllMarketsResolvedInv`, `MarketLegBookInv`)
    and `0 < dex.nextMarketId`. -/
theorem programAgaveTrace_marketBookInv_from_genesis (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace) :
    MarketBookInv w.progId w.dexKey cN ∧
    0 < (dexOf (cN.acctOrEmpty w.dexKey)).nextMarketId.toNat :=
  have start := TypedGenesisReachable.genesis_initDex_establishes_globalInv w genesis step
  have hNext1 : 0 < (dexOf (c1.acctOrEmpty w.dexKey)).nextMarketId.toNat := by
    rw [start.2.nextMarketId]
    decide
  programAgaveTrace_preserves_marketBookInv scope start.1
    (MarketBookInv.of_initDex_genesis w genesis step) hNext1

/-- Full genesis-derived invariant package for wind-down book construction and resolved-market claims. -/
structure GenesisBookInv (w : TypedWorld) (c : AccountDb) : Prop where
  gi : GenesisInv w c
  insSum : PoolBucketSum 0 w.progId c w.dexKey
  msums : MarketSums w.progId c w.dexKey
  validStatus : TypedMarketStatusBase.AllMarketsValidStatus w.progId w.dexKey c
  book : MarketBookInv w.progId w.dexKey c
  nextPos : 0 < (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId.toNat

theorem genesisBookInv_from_genesis (w : TypedWorld) {c0 c1 cN : AccountDb} {signers : List Pubkey}
    {mintKey payer : Pubkey} (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (initStep : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace) : GenesisBookInv w cN :=
  have mb := programAgaveTrace_marketBookInv_from_genesis w genesis initStep scope
  ⟨genesisInv_from_genesis w genesis initStep scope,
    TypedPoolBucketTrace.programAgaveTrace_poolBucketSum_from_genesis w 0 genesis initStep scope,
    (TypedMarketSumsTrace.programAgaveTrace_marketSums_from_genesis w genesis initStep scope).2,
    TypedMarketStatusTrace.programAgaveTrace_validStatus_from_genesis w genesis initStep scope,
    mb.1, mb.2⟩

theorem genesisBookInv_of_trace {w : TypedWorld} {c1 c2 : AccountDb}
    {tr : w.AgaveTrace c1 c2} (sc : VaultScopedTrace w tr) (gb : GenesisBookInv w c1) :
    GenesisBookInv w c2 :=
  have mb := programAgaveTrace_preserves_marketBookInv sc gb.gi.inv gb.book gb.nextPos
  ⟨⟨(TypedComposition.programAgaveTrace_preserves_globalInv w sc gb.gi.inv).1,
      TypedPortfolioSumsTrace.programAgaveTrace_preserves_portfolioSums sc gb.gi.inv gb.gi.psums,
      TypedPoolBucketTrace.programAgaveTrace_preserves_poolBucketSum sc gb.gi.inv gb.gi.bufSum,
      TypedOiLeRawTrace.programAgaveTrace_preserves_oiLeRaw sc gb.gi.inv gb.gi.oiAll⟩,
    TypedPoolBucketTrace.programAgaveTrace_preserves_poolBucketSum sc gb.gi.inv gb.insSum,
    TypedMarketSumsTrace.programAgaveTrace_preserves_marketSums sc gb.gi.inv gb.msums,
    TypedMarketStatusTrace.programAgaveTrace_preserves_validStatus sc gb.gi.inv gb.validStatus,
    mb.1, mb.2⟩

theorem genesisBookInv_step {w : TypedWorld} {mk : Pubkey} {s : FullDrainStep} {c1 c2 : AccountDb}
    {d1 m1 d2 m2 : ChainAcct} (gb : GenesisBookInv w c1)
    (step : FullStep (worldPr w) w.dexKey mk c1 d1 m1 s c2 d2 m2) : GenesisBookInv w c2 :=
  (fullStep_extend_vaultScopedTrace w (VaultScopedTrace.refl c1) step).elim fun _ sc =>
    genesisBookInv_of_trace sc gb

theorem genesisBookInv_stpOp {w : TypedWorld} {op : UInt8}
    (hNonOut : op ≠ 7 ∧ op ≠ 9 ∧ op ≠ 12 ∧ op ≠ 21 ∧ op ≠ 25)
    {c1 c2 : AccountDb} (gb : GenesisBookInv w c1) (stp : StpOp (worldPr w) op c1 c2) :
    GenesisBookInv w c2 :=
  (stpOp_extend_vaultScopedTrace w hNonOut (VaultScopedTrace.refl c1) stp).elim fun _ sc =>
    genesisBookInv_of_trace sc gb

theorem genesisBookInv_stepsNOp {w : TypedWorld} {op : UInt8}
    (hNonOut : op ≠ 7 ∧ op ≠ 9 ∧ op ≠ 12 ∧ op ≠ 21 ∧ op ≠ 25)
    {n : Nat} {c1 c2 : AccountDb} (gb : GenesisBookInv w c1)
    (stps : StepsNOp (worldPr w) op n c1 c2) : GenesisBookInv w c2 :=
  (stepsNOp_extend_vaultScopedTrace w hNonOut (VaultScopedTrace.refl c1) stps).elim fun _ sc =>
    genesisBookInv_of_trace sc gb

/-- Market `insurance` never exceeds `dex.totalInsurance` (from `PoolBucketSum 0`). -/
theorem GenesisBookInv.insurance_le_totalInsurance {w : TypedWorld} {c : AccountDb}
    {d m : ChainAcct} {mk : Pubkey} (gb : GenesisBookInv w c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) :
    (mktOf m).insurance.toNat ≤ (dexOf d).totalInsurance.toNat := by
  obtain ⟨keys, _, hc, hs⟩ := gb.insSum
  have bound := sumListMap_mem_le (poolCreditAt 0 w.progId w.dexKey c) keys (hc mk m hm)
  rw [hs, AgaveAuto.acctOrEmpty_eq_of_lookup hd, pbCredit_lookup hm.1] at bound
  have hlive : IsMktAcct w.progId m ∧ (mktOf m).dex = w.dexKey := hm.2
  simp only [hlive, poolCredit_eq_mktPool, mktPool, dexPoolTotal] at bound
  exact bound

/-- Market `insurance + buffer + rewardAccrued ≤ totalInsurance + totalBuffer + totalRewards`. -/
theorem GenesisBookInv.marketCredit_le {w : TypedWorld} {c : AccountDb}
    {d m : ChainAcct} {mk : Pubkey} (gb : GenesisBookInv w c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) :
    (mktOf m).insurance.toNat + (mktOf m).buffer.toNat + (mktOf m).rewardAccrued.toNat ≤
      (dexOf d).totalInsurance.toNat + (dexOf d).totalBuffer.toNat + (dexOf d).totalRewards.toNat := by
  obtain ⟨keys, _, hc, hs⟩ := gb.msums
  have bound := sumListMap_mem_le (marketCreditAt w.progId w.dexKey c) keys (hc mk m hm)
  rw [hs, AgaveAuto.acctOrEmpty_eq_of_lookup hd] at bound
  unfold marketCreditAt accountCreditAt at bound
  rw [hm.1] at bound
  simpa only [ite_eq_left hm.2, marketCredit, dexMarketCredit] using bound

/-- Market `realizedPool` never exceeds `dex.totalResidual` (from `ResidualSum`). -/
theorem GenesisBookInv.pool_le_totalResidual {w : TypedWorld} {c : AccountDb}
    {d m : ChainAcct} {mk : Pubkey} (gb : GenesisBookInv w c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) :
    (mktOf m).realizedPool.toNat ≤ (dexOf d).totalResidual.toNat := by
  have h := gb.book.1.market_le_totalResidual hm
  rwa [AgaveAuto.acctOrEmpty_eq_of_lookup hd] at h

/-- `DexBucketsConserved` holds at the DEX account from `GenesisBookInv`. -/
theorem GenesisBookInv.buckets_conserved {w : TypedWorld} {c : AccountDb} {d : ChainAcct}
    (gb : GenesisBookInv w c) (hd : c.accts w.dexKey = some d) :
    DexBucketsConserved (dexOf d) := by
  obtain ⟨d', _, hd', _, _, hCons, _⟩ := gb.gi.inv
  cases Option.some.inj (hd.symm.trans hd')
  exact hCons

/-- Unconditional overflow headroom from `GenesisBookInv`: `totalCapital + realizedPool < 2 ^ 64`. -/
theorem GenesisBookInv.cap_add_pool_lt {w : TypedWorld} {c : AccountDb} {d m : ChainAcct}
    {mk : Pubkey} (gb : GenesisBookInv w c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) :
    (dexOf d).totalCapital.toNat + (mktOf m).realizedPool.toNat < 2 ^ 64 := by
  have h1 := gb.buckets_conserved hd
  have h2 := gb.pool_le_totalResidual hd hm
  have h3 := (dexOf d).vaultBalance.toNat_lt
  unfold DexBucketsConserved at h1
  omega

/-- Unconditional overflow headroom from `GenesisBookInv`: `insurance + realizedPool < 2 ^ 64`. -/
theorem GenesisBookInv.ins_add_pool_lt {w : TypedWorld} {c : AccountDb} {d m : ChainAcct}
    {mk : Pubkey} (gb : GenesisBookInv w c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) :
    (mktOf m).insurance.toNat + (mktOf m).realizedPool.toNat < 2 ^ 64 := by
  have h1 := gb.buckets_conserved hd
  have h2 := gb.insurance_le_totalInsurance hd hm
  have h3 := gb.pool_le_totalResidual hd hm
  have h4 := (dexOf d).vaultBalance.toNat_lt
  unfold DexBucketsConserved at h1
  omega

/-- Unconditional overflow headroom from `GenesisBookInv`: `totalInsurance + realizedPool < 2 ^ 64`. -/
theorem GenesisBookInv.tins_add_pool_lt {w : TypedWorld} {c : AccountDb} {d m : ChainAcct}
    {mk : Pubkey} (gb : GenesisBookInv w c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) :
    (dexOf d).totalInsurance.toNat + (mktOf m).realizedPool.toNat < 2 ^ 64 := by
  have h1 := gb.buckets_conserved hd
  have h2 := gb.pool_le_totalResidual hd hm
  have h3 := (dexOf d).vaultBalance.toNat_lt
  unfold DexBucketsConserved at h1
  omega

/-- Unconditional overflow headroom from `GenesisBookInv`: `f.capital + realizedPool < 2 ^ 64`. -/
theorem GenesisBookInv.pflCap_add_pool_lt {w : TypedWorld} {c : AccountDb} {d m f : ChainAcct}
    {mk pk : Pubkey} (gb : GenesisBookInv w c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) (hp : PortfolioAt w.progId w.dexKey c pk f) :
    (pflOf f).capital.toNat + (mktOf m).realizedPool.toNat < 2 ^ 64 := by
  have h1 := credit_le_totalCapital_of_genesisInv gb.gi hd hp
  have h2 := gb.cap_add_pool_lt hd hm
  omega

/-- Unconditional per-step waterfall headroom from `GenesisBookInv` (eliminates `BookHeadroom`). -/
theorem GenesisBookInv.step_headroom {w : TypedWorld} {c : AccountDb} {d m : ChainAcct}
    {mk : Pubkey} {buf deb : Nat} (gb : GenesisBookInv w c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m)
    (hBuf : buf ≤ (dexOf d).totalBuffer.toNat) (hDeb : deb ≤ (dexOf d).totalCapital.toNat) :
    (mktOf m).insurance.toNat + buf + deb < 2 ^ 64 ∧
    (dexOf d).totalInsurance.toNat + buf + deb < 2 ^ 64 ∧
    (mktOf m).realizedPool.toNat + buf + deb < 2 ^ 64 ∧
    (dexOf d).totalResidual.toNat + buf + deb < 2 ^ 64 := by
  have h1 := gb.buckets_conserved hd
  have h2 := gb.insurance_le_totalInsurance hd hm
  have h3 := gb.pool_le_totalResidual hd hm
  have h4 := (dexOf d).vaultBalance.toNat_lt
  unfold DexBucketsConserved at h1
  exact ⟨by omega, by omega, by omega, by omega⟩

#print axioms live_op_preserves_marketBookInv
#print axioms programAgaveTrace_marketBookInv_from_genesis
#print axioms genesisBookInv_from_genesis

end Percolator.Verify.TypedMarketBookTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTrace."
