/-
  Percolator.Verify.AbstractCoreExecWitness
  Funded concrete 2-step executable witness for `CompiledCoreSliceStep` (Op 16 `ResolveMarket` →
  Op 17 `ClaimResolved`) with an initialized SPL vault (`splAmount = 120`, `capital: 100 → 120`).
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreStep
import Percolator.Verify.TypedResolvedOp1617General
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreExecWitness

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.SimpleOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOutageExit
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.TypedResolvedOp1617General
open Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreStep

def execPid : Pubkey := ⟨10, 0, 0, 0⟩
def execDexKey : Pubkey := ⟨11, 0, 0, 0⟩
def execMktKey : Pubkey := ⟨12, 0, 0, 0⟩
def execPflKey : Pubkey := ⟨13, 0, 0, 0⟩
def execOwnKey : Pubkey := ⟨14, 0, 0, 0⟩
def execVaultKey : Pubkey := Pubkey.zero

private def wSparse (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩
private def wU32 (off : Nat) (v : UInt32) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8), (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8)]
private def wU64 (off : Nat) (v : UInt64) : List (Nat × UInt8) :=
  wU32 off v.toUInt32 ++ wU32 (off + 4) (v >>> 32).toUInt32
private def wPub (off : Nat) (k : Pubkey) : List (Nat × UInt8) :=
  wU64 off k.w0 ++ wU64 (off + 8) k.w1 ++ wU64 (off + 16) k.w2 ++ wU64 (off + 24) k.w3

def execDexData : ByteArray :=
  wSparse Dex.size.toNat (wU32 Dex.magicOff.toNat MAGIC_DEX ++ wU64 Dex.nextMarketIdOff.toNat 2 ++
    wU64 Dex.vaultBalanceOff.toNat 120 ++ wU64 Dex.totalCapitalOff.toNat 100 ++
    wU64 Dex.totalResidualOff.toNat 20)

def execMktData : ByteArray :=
  wSparse Market.size.toNat (wU32 Market.magicOff.toNat MAGIC_MARKET ++
    [(Market.statusOff.toNat, STATUS_WINDDOWN)] ++ wU64 Market.marketIdOff.toNat 1 ++
    wPub Market.dexOff.toNat execDexKey ++ wU64 Market.realizedPoolOff.toNat 20 ++
    wU64 Market.totalPosPnlOff.toNat 20)

def execPflData : ByteArray :=
  wSparse portfolioLayout.totalSize.toNat (wU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    wPub PortfolioHeader.dexOff.toNat execDexKey ++ wPub PortfolioHeader.ownerOff.toNat execOwnKey ++
    wU64 PortfolioHeader.capitalOff.toNat 100 ++ [(144 + Leg.activeOff.toNat, 1)] ++
    wU64 (144 + Leg.marketIdOff.toNat) 1 ++ wPub (144 + Leg.marketOff.toNat) execMktKey ++
    [(144 + Leg.sideOff.toNat, SIDE_FLAT)] ++ wU64 (144 + Leg.posPnlOff.toNat) 20)

def execVaultBytes : ByteArray := wSparse 165 [(64, 120), (108, 1)]
def execDexAcct : ChainAcct := ⟨execDexKey, execPid, 1, execDexData, false⟩
def execMktAcct : ChainAcct := ⟨execMktKey, execPid, 1, execMktData, false⟩
def execPflAcct : ChainAcct := ⟨execPflKey, execPid, 1, execPflData, false⟩
def execVaultAcct : ChainAcct := ⟨execVaultKey, splTokenProgId, 1, execVaultBytes, false⟩

private def execAccts (k : Pubkey) : Option ChainAcct :=
  if k = execDexKey then some execDexAcct
  else if k = execMktKey then some execMktAcct
  else if k = execPflKey then some execPflAcct
  else if k = execVaultKey then some execVaultAcct
  else none

private theorem execAccts_cases {k : Pubkey} {a : ChainAcct} (h : execAccts k = some a) :
    (k = execDexKey ∧ a = execDexAcct) ∨ (k = execMktKey ∧ a = execMktAcct) ∨
    (k = execPflKey ∧ a = execPflAcct) ∨ (k = execVaultKey ∧ a = execVaultAcct) := by
  unfold execAccts at h
  split at h
  · exact Or.inl ⟨‹_›, (Option.some.inj h).symm⟩
  split at h
  · exact Or.inr (Or.inl ⟨‹_›, (Option.some.inj h).symm⟩)
  split at h
  · exact Or.inr (Or.inr (Or.inl ⟨‹_›, (Option.some.inj h).symm⟩))
  split at h
  · exact Or.inr (Or.inr (Or.inr ⟨‹_›, (Option.some.inj h).symm⟩))
  cases h

/-- Funded 4-account concrete `AccountDb` (`Dex` 120, wind-down `Market`, winner `Portfolio` 100, SPL vault 120). -/
def execDb : AccountDb where
  slot := 100
  accts := execAccts
  keysConsistent := fun _ _ h => by
    rcases execAccts_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals rfl

theorem execDex_facts :
    execDexData.size = Dex.size.toNat ∧ (Dex.readBytes execDexData).magic = MAGIC_DEX ∧
    (Dex.readBytes execDexData).vaultPda = execVaultKey ∧ (Dex.readBytes execDexData).vaultBalance = 120 ∧
    (Dex.readBytes execDexData).totalCapital = 100 ∧ (Dex.readBytes execDexData).totalResidual = 20 ∧
    (Dex.readBytes execDexData).totalInsurance = 0 ∧ (Dex.readBytes execDexData).totalBuffer = 0 ∧
    (Dex.readBytes execDexData).totalRewards = 0 ∧ DexBucketsConserved (dexOf execDexAcct) := by
  unfold DexBucketsConserved dexOf
  dsimp only [execDexAcct]
  decide +kernel

theorem execMkt_facts :
    execMktData.size = Market.size.toNat ∧ (Market.readBytes execMktData).magic = MAGIC_MARKET ∧
    (Market.readBytes execMktData).dex = execDexKey ∧ (Market.readBytes execMktData).status = STATUS_WINDDOWN ∧
    (Market.readBytes execMktData).marketId = 1 ∧ (Market.readBytes execMktData).oiLong = 0 ∧
    (Market.readBytes execMktData).oiShort = 0 ∧ (Market.readBytes execMktData).rawBasisLong = 0 ∧
    (Market.readBytes execMktData).rawBasisShort = 0 ∧ (Market.readBytes execMktData).activeLegs = 0 ∧
    (Market.readBytes execMktData).realizedPool = 20 ∧ (Market.readBytes execMktData).totalPosPnl = 20 ∧
    (Market.readBytes execMktData).insurance = 0 ∧ (Market.readBytes execMktData).buffer = 0 ∧
    (Market.readBytes execMktData).rewardAccrued = 0 := by
  decide +kernel

theorem execPfl_facts :
    execPflData.size = portfolioLayout.totalSize.toNat ∧
    (PortfolioHeader.readBytes execPflData).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes execPflData).dex = execDexKey ∧
    (PortfolioHeader.readBytes execPflData).capital = 100 ∧
    (PortfolioHeader.readBytes execPflData).totalLockedMm = 0 ∧
    (portfolioLayout.readSlotBytes execPflData 0).active ≠ 0 ∧
    (portfolioLayout.readSlotBytes execPflData 0).marketId = 1 ∧
    (portfolioLayout.readSlotBytes execPflData 0).market = execMktKey ∧
    (portfolioLayout.readSlotBytes execPflData 0).side = SIDE_FLAT ∧
    (portfolioLayout.readSlotBytes execPflData 0).rawBasis = 0 ∧
    (portfolioLayout.readSlotBytes execPflData 0).posPnl = 20 := by decide +kernel

theorem execVault_ok : execVaultAcct.isInitSplTokenV1 ∧ execVaultAcct.splAmount.toNat = 120 := by
  unfold ChainAcct.isInitSplTokenV1 ChainAcct.splState ChainAcct.splAmount
  dsimp only [execVaultAcct]
  decide +kernel

theorem execDb_cases {k : Pubkey} {a : ChainAcct} (h : execDb.accts k = some a) :
    (k = execDexKey ∧ a = execDexAcct) ∨ (k = execMktKey ∧ a = execMktAcct) ∨
    (k = execPflKey ∧ a = execPflAcct) ∨ (k = execVaultKey ∧ a = execVaultAcct) := execAccts_cases h

private theorem execDb_bounds16 :
    AgaveTxBounds execDb (resolveMetas execDexKey execMktKey) [] resolveIx := by
  refine bounds_of_cdb execDb (resolveMetas execDexKey execMktKey) resolveIx ?_ (by decide) (by decide)
  intro k a ha
  rcases execDb_cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact execDex_facts.1.symm ▸ by decide
  · exact execMkt_facts.1.symm ▸ by decide
  · exact execPfl_facts.1.symm ▸ by decide
  · exact execVault_ok.1.2.1.symm ▸ by decide

private theorem execDb_bounds17 (c1 : AccountDb) (d1 m1 f1 v1 : ChainAcct)
    (hd1 : c1.accts execDexKey = some d1) (hm1 : c1.accts execMktKey = some m1)
    (hf1 : c1.accts execPflKey = some f1) (hv1 : c1.accts execVaultKey = some v1)
    (hD : d1.data.size = Dex.size.toNat) (hM : m1.data.size = Market.size.toNat)
    (hF : f1.data.size = portfolioLayout.totalSize.toNat) (hV : v1.data.size = 165)
    (hOther : ∀ k, k ≠ execDexKey → k ≠ execMktKey → k ≠ execPflKey → k ≠ execVaultKey → c1.accts k = none) :
    AgaveTxBounds c1 (op17Metas execDexKey execMktKey execPflKey) [] op17Ix := by
  refine bounds_of_cdb c1 (op17Metas execDexKey execMktKey execPflKey) op17Ix ?_ (by decide) (by decide)
  intro k a ha
  by_cases h1 : k = execDexKey
  · exact Option.some.inj ((h1 ▸ ha).symm.trans hd1) ▸ hD.symm ▸ by decide
  by_cases h2 : k = execMktKey
  · exact Option.some.inj ((h2 ▸ ha).symm.trans hm1) ▸ hM.symm ▸ by decide
  by_cases h3 : k = execPflKey
  · exact Option.some.inj ((h3 ▸ ha).symm.trans hf1) ▸ hF.symm ▸ by decide
  by_cases h4 : k = execVaultKey
  · exact Option.some.inj ((h4 ▸ ha).symm.trans hv1) ▸ hV.symm ▸ by decide
  exact nomatch (hOther k h1 h2 h3 h4).symm.trans ha

/-- Funded 2-step compiled execution witness (`Op 16 ResolveMarket` → `Op 17 ClaimResolved`)
    inhabiting `AbstractTrace (CompiledCoreSliceStep execPid defaultCpiHandler)` with `capital: 100 → 120`. -/
theorem execDb_op16_op17_trace :
    ∃ c1 c2 m1 f2,
      CompiledCoreSliceStep execPid defaultCpiHandler execDb c1 ∧
      CompiledCoreSliceStep execPid defaultCpiHandler c1 c2 ∧
      AbstractTrace (CompiledCoreSliceStep execPid defaultCpiHandler) execDb c2 ∧
      c1.accts execMktKey = some m1 ∧ (mktOf m1).status = STATUS_RESOLVED ∧
      (mktOf m1).resolvedNum = 20 ∧ (mktOf m1).resolvedDen = 20 ∧
      c2.accts execPflKey = some f2 ∧ (pflOf f2).capital = 120 := by
  obtain ⟨hDSz, hDMag, _, _, hDCap0, hDRes0, hDIns0, hDBuf0, hDRew0, _⟩ := execDex_facts
  obtain ⟨hMSz, hMMag0, hMDex0, hMSt0, hMId0, hMOl, hMOs, hMRl, hMRs, hMAct,
    hMRp0, hMTot0, hMIns0, hMBuf0, hMRew0⟩ := execMkt_facts
  obtain ⟨hFSz, hFMag, hFDex, hFCap, _, hLAct, hLMId, hLMkt, hLSide, hLRaw, hLPnl⟩ := execPfl_facts
  have hB16 := execDb_bounds16
  obtain ⟨t16, hRun16, d1, m1, hd1, hm1, hd1O, hm1O, hd1S, hm1S, hRdD1, hRdM1⟩ :=
    op16_resolveMarket_constructive execDb execPid execDexKey execMktKey execDexAcct execMktAcct
      (by decide) (by simp [execDb, execAccts])
      (by simp [execDb, execAccts, show execMktKey ≠ execDexKey by decide])
      rfl rfl hDSz hMSz hDMag hMMag0 hMDex0 hMSt0 hMOl hMOs hMRl hMRs hMAct
      (hMTot0.symm ▸ by decide) hB16
  let c1 := commitTx execDb (resolveMetas execDexKey execMktKey) [] t16
  have hStep16 : CompiledCoreSliceStep execPid defaultCpiHandler execDb c1 :=
    .op16 hB16 ((route_serialized hB16 (by decide)).symm.trans hRun16)
  have hf1 : c1.accts execPflKey = some execPflAcct := by
    rw [show c1.accts execPflKey = execDb.accts execPflKey from commitTx_not_writable_eq _ _ _ _ (by decide)]
    simp [execDb, execAccts, show execPflKey ≠ execDexKey by decide, show execPflKey ≠ execMktKey by decide]
  have hv1 : c1.accts execVaultKey = some execVaultAcct := by
    rw [show c1.accts execVaultKey = execDb.accts execVaultKey from commitTx_not_writable_eq _ _ _ _ (by decide)]
    simp [execDb, execAccts, show execVaultKey ≠ execDexKey by decide,
      show execVaultKey ≠ execMktKey by decide, show execVaultKey ≠ execPflKey by decide]
  have hB17 := execDb_bounds17 c1 d1 m1 execPflAcct execVaultAcct hd1 hm1 hf1 hv1
    (hd1S.trans hDSz) (hm1S.trans hMSz) hFSz execVault_ok.1.2.1 fun k h1 h2 h3 h4 => by
      rw [show c1.accts k = execDb.accts k from
        commitTx_not_writable_eq _ _ _ _ (by simp [resolveMetas, metaIsWritable, h1.symm, h2.symm])]
      simp [execDb, execAccts, h1, h2, h3, h4]
  have hM1Val : Market.readBytes m1.data =
      { Market.readBytes execMktData with
        status := STATUS_RESOLVED, resolvedNum := 20, resolvedDen := 20, insFronted := 0 } := by
    rw [hRdM1]
    change { Market.readBytes execMktData with
      status := STATUS_RESOLVED
      resolvedNum := min (Market.readBytes execMktData).realizedPool (Market.readBytes execMktData).totalPosPnl
      resolvedDen := (Market.readBytes execMktData).totalPosPnl, insFronted := 0 } = _
    rw [hMRp0, hMTot0]
    rfl
  have hM1St := congrArg Market.status hM1Val
  have hM1Num := congrArg Market.resolvedNum hM1Val
  have hM1Den := congrArg Market.resolvedDen hM1Val
  have hM1R := (congrArg Market.realizedPool hM1Val).trans hMRp0
  have hM1I := (congrArg Market.insurance hM1Val).trans hMIns0
  have hM1B := (congrArg Market.buffer hM1Val).trans hMBuf0
  have hM1W := (congrArg Market.rewardAccrued hM1Val).trans hMRew0
  have hDRes := (congrArg Dex.totalResidual hRdD1).trans hDRes0
  have hDIns := (congrArg Dex.totalInsurance hRdD1).trans hDIns0
  have hDBuf := (congrArg Dex.totalBuffer hRdD1).trans hDBuf0
  have hDRew := (congrArg Dex.totalRewards hRdD1).trans hDRew0
  have hLPnl' : (portfolioLayout.readSlotBytes execPflAcct.data (0 : UInt64).toNat).posPnl = 20 := hLPnl
  have hPayVal : (portfolioLayout.readSlotBytes execPflAcct.data (0 : UInt64).toNat).posPnl.toNat *
      (Market.readBytes m1.data).resolvedNum.toNat / (Market.readBytes m1.data).resolvedDen.toNat = 20 := by
    rw [hM1Num, hM1Den, hLPnl']
    decide
  obtain ⟨t17, hRun17, ⟨_, _, f2, _, _, hf2, _, _, _, _, _, _, _, _, _, _, _, _, hCap17⟩, _⟩ :=
    op17_claimResolved_final_general c1 execPid execDexKey execMktKey execPflKey d1 m1 execPflAcct hB17
      (by decide) hd1 hm1 hf1 ⟨hd1O, hm1O, rfl⟩ ⟨hd1S.trans hDSz, hm1S.trans hMSz, hFSz⟩
      ⟨(congrArg Dex.magic hRdD1).trans hDMag, (congrArg Market.magic hM1Val).trans hMMag0, hFMag⟩
      ⟨(congrArg Market.dex hM1Val).trans hMDex0, hFDex⟩ hM1St 0 (by decide)
      (fun j hj => absurd hj (Nat.not_lt_zero j))
      ⟨hLAct, hLMId.trans ((congrArg Market.marketId hM1Val).trans hMId0).symm, hLMkt, hLSide, hLRaw,
        hLPnl'.symm ▸ by decide⟩
      (hM1Den.symm ▸ by decide) (hPayVal.symm ▸ by decide)
      (hPayVal.symm ▸ hM1R.symm ▸ Nat.le_refl _) (hPayVal.symm ▸ hDRes.symm ▸ Nat.le_refl _)
      (hPayVal.symm ▸ (show (PortfolioHeader.readBytes execPflAcct.data).capital = 100 from hFCap).symm ▸ by decide)
      (hPayVal.symm ▸ ((congrArg Dex.totalCapital hRdD1).trans hDCap0).symm ▸ by decide)
      (hLPnl.trans ((congrArg Market.totalPosPnl hM1Val).trans hMTot0).symm)
      ⟨hM1R.symm ▸ hDRes.symm ▸ Nat.le_refl _, hM1I.symm ▸ hDIns.symm ▸ Nat.le_refl _,
       hM1B.symm ▸ hDBuf.symm ▸ Nat.le_refl _,
       hM1I.symm ▸ hM1B.symm ▸ hM1W.symm ▸ hDIns.symm ▸ hDBuf.symm ▸ hDRew.symm ▸ Nat.le_refl _,
       hDIns.symm ▸ hDBuf.symm ▸ hDRew.symm ▸ hDRes.symm ▸ by decide⟩
  let c2 := commitTx c1 (op17Metas execDexKey execMktKey execPflKey) [] t17
  have hStep17 : CompiledCoreSliceStep execPid defaultCpiHandler c1 c2 :=
    .op17 hB17 ((route_serialized hB17 (by decide)).symm.trans hRun17)
  refine ⟨c1, c2, m1, f2, hStep16, hStep17, .step (.step (.refl execDb) hStep16) hStep17,
    hm1, hM1St, hM1Num, hM1Den, hf2, ?_⟩
  change (PortfolioHeader.readBytes f2.data).capital = 120
  rw [hCap17, hPayVal, show (PortfolioHeader.readBytes execPflAcct.data).capital = 100 from hFCap]
  rfl

/-- Canonical `abstractOf execPid execDb` facts for `AbstractSolventInv` initialization. -/
theorem execDb_abstract_init :
    let w := abstractOf execPid execDb
    (∀ k d, w.dex k = some d → k = execDexKey) ∧
    (∀ k p, w.portfolios k = some p → p.hdr.dex = execDexKey → k ∈ [execPflKey]) ∧
    w.dex execDexKey = some (dexOf execDexAcct) ∧
    w.splBalances (dexOf execDexAcct).vaultPda = some 120 ∧
    w.portfolios execPflKey = some ⟨pflOf execPflAcct, fun j => legOf execPflAcct j.val⟩ ∧
    (∀ k m, w.markets k = some m → m.status ≠ STATUS_RESOLVED) := by
  have hR := absRel_abstractOf execPid execDb
  refine ⟨fun k d hd => ?_, fun k p hp _ => ?_,
    (hR.dexRel _ _).mpr ⟨execDexAcct, by simp [execDb, execAccts],
      ⟨rfl, execDex_facts.1, execDex_facts.2.1⟩, rfl⟩,
    (show (dexOf execDexAcct).vaultPda = execVaultKey from execDex_facts.2.2.1) ▸
      (hR.splRel _ _).mpr ⟨execVaultAcct, by
        simp [execDb, execAccts, show execVaultKey ≠ execDexKey by decide,
          show execVaultKey ≠ execMktKey by decide, show execVaultKey ≠ execPflKey by decide],
        execVault_ok.1, execVault_ok.2⟩,
    (hR.pflRel _ _).mpr ⟨execPflAcct, by
      simp [execDb, execAccts, show execPflKey ≠ execDexKey by decide,
        show execPflKey ≠ execMktKey by decide],
      ⟨rfl, execPfl_facts.1, execPfl_facts.2.1⟩, rfl, fun _ => rfl⟩,
    fun k m hm => ?_⟩
  · obtain ⟨a, ha, hIs, _⟩ := (hR.dexRel k d).mp hd
    rcases execDb_cases ha with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · exact absurd (execMkt_facts.1.symm.trans hIs.2.1) (by decide)
    · exact absurd (execPfl_facts.1.symm.trans hIs.2.1) (by decide)
    · exact absurd (execVault_ok.1.2.1.symm.trans hIs.2.1) (by decide)
  · obtain ⟨a, ha, hIs, _⟩ := (hR.pflRel k p).mp hp
    rcases execDb_cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact absurd (execDex_facts.1.symm.trans hIs.2.1) (by decide)
    · exact absurd (execMkt_facts.1.symm.trans hIs.2.1) (by decide)
    · exact List.mem_singleton_self _
    · exact absurd (execVault_ok.1.2.1.symm.trans hIs.2.1) (by decide)
  · obtain ⟨a, ha, hIs, rfl⟩ := (hR.mktRel k m).mp hm
    rcases execDb_cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd (execDex_facts.1.symm.trans hIs.2.1) (by decide)
    · exact execMkt_facts.2.2.2.1.symm ▸ by decide
    · exact absurd (execPfl_facts.1.symm.trans hIs.2.1) (by decide)
    · exact absurd (execVault_ok.1.2.1.symm.trans hIs.2.1) (by decide)

end Percolator.Verify.AbstractCoreExecWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreExecWitness."
