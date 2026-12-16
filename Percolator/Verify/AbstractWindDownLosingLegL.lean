import Percolator.Verify.AbstractWindDownLosingLegK

namespace Percolator.Verify.AbstractWindDownLosingLeg
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs
set_option hygiene false in
/-- Declares a theorem over the shared hypothesis telescope of losing `ClearDeadLeg` (`Op 13`): accounts, target leg,
    sibling freshness, waterfall headroom and margin fit. `ext` binders are spliced after `rawFits`. -/
macro doc:docComment "losing_op13_theorem " n:ident ext:bracketedBinder* " : " concl:term " := " prf:term :
    command => `($doc:docComment theorem $n (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
      (trailing : List Pubkey) (d m f : ChainAcct)
      (bounds : AgaveTxBounds c (trailMetas dexKey mktKey pflKey trailing) [] clearDeadIx)
      (distinct : (dexKey :: mktKey :: pflKey :: trailing).Nodup)
      (htrLen : trailing.length ≤ 8)
      (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
      (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
      (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
        f.data.size = portfolioLayout.totalSize.toNat)
      (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
        (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
      (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
      (winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN)
      (idx : UInt64) (idxLt : idx.toNat < 8)
      (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
        l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
      (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
        l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
          l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
      (hTr : ∀ k ∈ trailing, TrailMktInfo pid c k)
      (hSib : ∀ j : Nat, j < 8 → j ≠ idx.toNat →
        let lj := portfolioLayout.readSlotBytes f.data j
        lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
        0 < lj.rawBasis.toNat ∧ SiblingFresh c mktKey trailing (PortfolioHeader.readBytes f.data) lj)
      (hLt : kSideOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data) <
        (portfolioLayout.readSlotBytes f.data idx.toNat).entryK)
      (hSf : 0 < (shortfallOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat)
      (rawFits : (portfolioLayout.readSlotBytes f.data idx.toNat).rawBasis.toNat ≤
        (if (portfolioLayout.readSlotBytes f.data idx.toNat).side = SIDE_LONG
          then (Market.readBytes m.data).rawBasisLong else (Market.readBytes m.data).rawBasisShort).toNat)
      $ext*
      (legsLeft : 0 < (Market.readBytes m.data).activeLegs.toNat)
      (hPbLe : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat ≤
        (Market.readBytes m.data).totalPosPnl.toNat)
      (hLock : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
        (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
      (hCap : (PortfolioHeader.readBytes f.data).capital.toNat +
        (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64)
      (hCapDebLe : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat ≤
          (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)).toNat ∧
        ((PortfolioHeader.readBytes f.data).capital +
          (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat ≤
          (Dex.readBytes d.data).totalCapital.toNat)
      (hTBuf : (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat ≤
        (Dex.readBytes d.data).totalBuffer.toNat)
      (hIns : (Market.readBytes m.data).insurance.toNat +
        (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat)
          (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat +
        ((PortfolioHeader.readBytes f.data).capital +
          (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat < 2 ^ 64)
      (hTIns : (Dex.readBytes d.data).totalInsurance.toNat +
        (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat)
          (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat +
        ((PortfolioHeader.readBytes f.data).capital +
          (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat < 2 ^ 64)
      (hPool : (Market.readBytes m.data).realizedPool.toNat +
        (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat)
          (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat +
        ((PortfolioHeader.readBytes f.data).capital +
          (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat < 2 ^ 64)
      (hRes : (Dex.readBytes d.data).totalResidual.toNat +
        (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat)
          (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat +
        ((PortfolioHeader.readBytes f.data).capital +
          (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat < 2 ^ 64)
      (marginFits : let L := portfolioLayout.readSlotBytes f.data idx.toNat
        let M := Market.readBytes m.data
        let H := PortfolioHeader.readBytes f.data
        (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
        marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64 ∧
        marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
          adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
            (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
        marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64 ∧
        marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
          adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
            (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
        (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat +
          newMarginNat L M M.mmBps < 2 ^ 64 ∧
        (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat +
          newMarginNat L M M.imBps < 2 ^ 64) : $concl := $prf)
end Percolator.Verify.AbstractWindDownLosingLeg
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingLeg."
