import Percolator.Verify.TypedResolveWinnerClaim
import Percolator.Verify.TypedResolvedOp1617General

/-!
# Concrete Fixture for Op 16 + Op 17 Winner Payout & Haircut Witnesses (Issue #166)

Defines the 3-account concrete chain `wChain pool` (`Dex`, wind-down `Market` with
`realizedPool = pool`, `totalPosPnl = 20`, `insFronted = 0`, and flat winner `Portfolio` with
`capital = 100`, `posPnl = 20`) plus `AgaveTxBounds` and `MarketDebtHistory` lemmas.
-/

namespace Percolator.Verify.TypedResolveWinnerWitnessFixture

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedResolveFrontedDebt
open Percolator.Verify.TypedPnlSolvent Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedGeneralLiveness

def wPid    : Pubkey := ⟨10, 0, 0, 0⟩
def wDexKey : Pubkey := ⟨11, 0, 0, 0⟩
def wMktKey : Pubkey := ⟨12, 0, 0, 0⟩
def wPflKey : Pubkey := ⟨13, 0, 0, 0⟩
def wOwnKey : Pubkey := ⟨14, 0, 0, 0⟩

private def wSparse (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩

private def wU32 (off : Nat) (v : UInt32) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8),
   (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8)]

private def wU64 (off : Nat) (v : UInt64) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8), (off + 2, (v >>> 16).toUInt8),
   (off + 3, (v >>> 24).toUInt8), (off + 4, (v >>> 32).toUInt8), (off + 5, (v >>> 40).toUInt8),
   (off + 6, (v >>> 48).toUInt8), (off + 7, (v >>> 56).toUInt8)]

private def wPub (off : Nat) (k : Pubkey) : List (Nat × UInt8) :=
  wU64 off k.w0 ++ wU64 (off + 8) k.w1 ++ wU64 (off + 16) k.w2 ++ wU64 (off + 24) k.w3

def wDexData (pool : UInt64) : ByteArray :=
  wSparse Dex.size.toNat (
    wU32 Dex.magicOff.toNat MAGIC_DEX ++
    wU64 Dex.nextMarketIdOff.toNat 2 ++
    wU64 Dex.vaultBalanceOff.toNat (100 + pool) ++
    wU64 Dex.totalCapitalOff.toNat 100 ++
    wU64 Dex.totalResidualOff.toNat pool)

def wMktData (pool : UInt64) : ByteArray :=
  wSparse Market.size.toNat (
    wU32 Market.magicOff.toNat MAGIC_MARKET ++
    [(Market.statusOff.toNat, STATUS_WINDDOWN)] ++
    wU64 Market.marketIdOff.toNat 1 ++
    wPub Market.dexOff.toNat wDexKey ++
    wU64 Market.realizedPoolOff.toNat pool ++
    wU64 Market.totalPosPnlOff.toNat 20)

def wPflData : ByteArray :=
  wSparse portfolioLayout.totalSize.toNat (
    wU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    wPub PortfolioHeader.dexOff.toNat wDexKey ++
    wPub PortfolioHeader.ownerOff.toNat wOwnKey ++
    wU64 PortfolioHeader.capitalOff.toNat 100 ++
    [(144 + Leg.activeOff.toNat, 1)] ++
    wU64 (144 + Leg.marketIdOff.toNat) 1 ++
    wPub (144 + Leg.marketOff.toNat) wMktKey ++
    [(144 + Leg.sideOff.toNat, SIDE_FLAT)] ++
    wU64 (144 + Leg.posPnlOff.toNat) 20)

def wDexAcct (pool : UInt64) : ChainAcct := ⟨wDexKey, wPid, 1, wDexData pool, false⟩
def wMktAcct (pool : UInt64) : ChainAcct := ⟨wMktKey, wPid, 1, wMktData pool, false⟩
def wPflAcct : ChainAcct := ⟨wPflKey, wPid, 1, wPflData, false⟩

def wChain (pool : UInt64) : Chain where
  slot := 100
  accts := fun k =>
    if k = wDexKey then some (wDexAcct pool)
    else if k = wMktKey then some (wMktAcct pool)
    else if k = wPflKey then some wPflAcct
    else none
  keysConsistent := by
    intro k a h
    split at h
    · cases Option.some.inj h
      exact ‹k = wDexKey›.symm
    split at h
    · cases Option.some.inj h
      exact ‹k = wMktKey›.symm
    split at h
    · cases Option.some.inj h
      exact ‹k = wPflKey›.symm
    cases h

theorem wChain_bounds16 (pool : UInt64) (hD : (wDexData pool).size = Dex.size.toNat)
    (hM : (wMktData pool).size = Market.size.toNat) :
    AgaveTxBounds (wChain pool) (resolveMetas wDexKey wMktKey) [] resolveIx := by
  refine bounds_of_cdb (wChain pool) (resolveMetas wDexKey wMktKey) resolveIx ?_ (by decide) (by decide)
  intro k a ha
  dsimp [wChain] at ha
  split at ha
  · cases Option.some.inj ha
    change (wDexData pool).size ≤ _
    rw [hD]
    decide
  split at ha
  · cases Option.some.inj ha
    change (wMktData pool).size ≤ _
    rw [hM]
    decide
  split at ha
  · cases Option.some.inj ha
    change wPflData.size ≤ _
    decide +kernel
  cases ha

theorem wChain_bounds17 (c1 : Chain) (d1 m1 f1 : ChainAcct)
    (hd1 : c1.accts wDexKey = some d1) (hm1 : c1.accts wMktKey = some m1) (hf1 : c1.accts wPflKey = some f1)
    (hD : d1.data.size = Dex.size.toNat) (hM : m1.data.size = Market.size.toNat)
    (hF : f1.data.size = portfolioLayout.totalSize.toNat)
    (hOther : ∀ k, k ≠ wDexKey → k ≠ wMktKey → k ≠ wPflKey → c1.accts k = none) :
    AgaveTxBounds c1 (op17Metas wDexKey wMktKey wPflKey) [] op17Ix := by
  refine bounds_of_cdb c1 (op17Metas wDexKey wMktKey wPflKey) op17Ix ?_ (by decide) (by decide)
  intro k a ha
  by_cases h1 : k = wDexKey
  · subst h1
    rw [hd1] at ha
    cases Option.some.inj ha
    rw [hD]
    decide
  by_cases h2 : k = wMktKey
  · subst h2
    rw [hm1] at ha
    cases Option.some.inj ha
    rw [hM]
    decide
  by_cases h3 : k = wPflKey
  · subst h3
    rw [hf1] at ha
    cases Option.some.inj ha
    rw [hF]
    decide
  rw [hOther k h1 h2 h3] at ha
  cases ha

abbrev MktPreFacts (pool : UInt64) : Prop :=
  (wMktData pool).size = Market.size.toNat ∧
  (Market.readBytes (wMktData pool)).magic = MAGIC_MARKET ∧
  (Market.readBytes (wMktData pool)).dex = wDexKey ∧
  (Market.readBytes (wMktData pool)).status = STATUS_WINDDOWN ∧
  (Market.readBytes (wMktData pool)).marketId = 1 ∧
  (Market.readBytes (wMktData pool)).oiLong = 0 ∧
  (Market.readBytes (wMktData pool)).oiShort = 0 ∧
  (Market.readBytes (wMktData pool)).rawBasisLong = 0 ∧
  (Market.readBytes (wMktData pool)).rawBasisShort = 0 ∧
  (Market.readBytes (wMktData pool)).activeLegs = 0 ∧
  (Market.readBytes (wMktData pool)).realizedPool = pool ∧
  (Market.readBytes (wMktData pool)).totalPosPnl = 20 ∧
  (Market.readBytes (wMktData pool)).insFronted = 0 ∧
  (Market.readBytes (wMktData pool)).insurance = 0 ∧
  (Market.readBytes (wMktData pool)).buffer = 0 ∧
  (Market.readBytes (wMktData pool)).rewardAccrued = 0

abbrev DexPreFacts (pool : UInt64) : Prop :=
  (wDexData pool).size = Dex.size.toNat ∧
  (Dex.readBytes (wDexData pool)).magic = MAGIC_DEX ∧
  (Dex.readBytes (wDexData pool)).totalCapital = 100 ∧
  (Dex.readBytes (wDexData pool)).totalResidual = pool ∧
  (Dex.readBytes (wDexData pool)).totalInsurance = 0 ∧
  (Dex.readBytes (wDexData pool)).totalBuffer = 0 ∧
  (Dex.readBytes (wDexData pool)).totalRewards = 0

theorem wMktData20_facts : MktPreFacts 20 := by decide +kernel
theorem wMktData15_facts : MktPreFacts 15 := by decide +kernel
theorem wDexData20_facts : DexPreFacts 20 := by decide +kernel
theorem wDexData15_facts : DexPreFacts 15 := by decide +kernel

theorem wPflData_facts :
    wPflData.size = portfolioLayout.totalSize.toNat ∧
    (PortfolioHeader.readBytes wPflData).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes wPflData).dex = wDexKey ∧
    (PortfolioHeader.readBytes wPflData).capital = 100 ∧
    (portfolioLayout.readSlotBytes wPflData 0).active ≠ 0 ∧
    (portfolioLayout.readSlotBytes wPflData 0).marketId = 1 ∧
    (portfolioLayout.readSlotBytes wPflData 0).market = wMktKey ∧
    (portfolioLayout.readSlotBytes wPflData 0).side = SIDE_FLAT ∧
    (portfolioLayout.readSlotBytes wPflData 0).rawBasis = 0 ∧
    (portfolioLayout.readSlotBytes wPflData 0).posPnl = 20 := by
  decide +kernel

theorem wChain_debtHistory (pool : UInt64) (u : Nat)
    (hD : DexPreFacts pool) (hM : MktPreFacts pool)
    (hLe : 20 ≤ pool.toNat + u) :
    MarketDebtHistory (wChain pool) wPid (fun _ => []) (fun _ => u) := by
  intro key a ha hMkt
  dsimp [wChain] at ha
  split at ha
  · cases Option.some.inj ha
    exact absurd (hD.1.symm.trans hMkt.2.1) (by decide)
  · split at ha
    · cases Option.some.inj ha
      have hR : (mktOf (wMktAcct pool)).realizedPool = pool := hM.2.2.2.2.2.2.2.2.2.2.1
      have hP : (mktOf (wMktAcct pool)).totalPosPnl = 20 := hM.2.2.2.2.2.2.2.2.2.2.2.1
      have hF : (mktOf (wMktAcct pool)).insFronted = 0 := hM.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hRL : (mktOf (wMktAcct pool)).rawBasisLong.toNat = sideRaw SIDE_LONG [] := by
        change (Market.readBytes (wMktData pool)).rawBasisLong.toNat = sideRaw SIDE_LONG []
        rw [hM.2.2.2.2.2.2.2.1]
        rfl
      have hRS : (mktOf (wMktAcct pool)).rawBasisShort.toNat = sideRaw SIDE_SHORT [] := by
        change (Market.readBytes (wMktData pool)).rawBasisShort.toNat = sideRaw SIDE_SHORT []
        rw [hM.2.2.2.2.2.2.2.2.1]
        rfl
      refine ⟨?_, Or.inr hF, hRL, hRS⟩
      unfold FrontedDebtInv unrealLong unrealShort sideUnreal
      simp only [hR, hP, hF, UInt64.toNat_zero, Int.natCast_zero, Int.add_zero, List.filter_nil,
        List.map_nil, List.sum_nil]
      have h20 : (20 : UInt64).toNat = 20 := rfl
      exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
    · split at ha
      · cases Option.some.inj ha
        exact absurd (wPflData_facts.1.symm.trans hMkt.2.1) (by decide)
      · cases ha

end Percolator.Verify.TypedResolveWinnerWitnessFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveWinnerWitnessFixture."
