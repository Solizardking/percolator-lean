import Percolator.Verify.TypedTradeBundleMeta
import LeanSVM.Verify.Hygiene

/-!
Constructive compiled `Core.dispatch` Op 11 (`Trade`, `mode = 0`) at the `AccountDb` /
`ProgramAgaveStep` level: opens a balanced Long/Short pair (`qty > 0`, `execPrice = M.markPrice`,
`fundingCfg = 0`) on an empty active market from two flat portfolios, charging `tradeFeeBps`
(`fee ≥ 0`) to both sides and locking `mm` into each leg's isolated margin firewall.
-/

namespace Percolator.Verify.AbstractTradeOpenChain

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.TypedTradeChainHelpers
open Percolator.Verify.AbstractTradeOpenCore Percolator.Verify.AbstractTradeOpenBody
open Percolator.Verify.TypedTradeBundleMeta

/-- Constructive compiled `Core.dispatch` Op 11 (`Trade`, `mode = 0`) on `AccountDb`:
opens `qty` Long on `pflLKey` and `qty` Short on `pflSKey` at `execPrice = M.markPrice`,
charges `fee` to each side (`2 * fee` routed to `rewardAccrued` / `totalRewards`), and
locks `mm` into each leg's isolated firewall. -/
theorem op11_trade_open_constructive (c : Chain)
    (pid dexKey mktKey pflLKey ownerLKey pflSKey ownerSKey : Pubkey)
    (d m fL fS : ChainAcct) (qty : UInt64)
    (bounds : AgaveTxBounds c (tradeMetas dexKey mktKey pflLKey ownerLKey pflSKey ownerSKey)
      [ownerLKey, ownerSKey] (tradeIx 0 qty (Market.readBytes m.data).markPrice))
    (distinct : [dexKey, mktKey, pflLKey, ownerLKey, pflSKey, ownerSKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hfL : c.accts pflLKey = some fL) (hfS : c.accts pflSKey = some fS)
    (owner : d.owner = pid ∧ m.owner = pid ∧ fL.owner = pid ∧ fS.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      fL.data.size = portfolioLayout.totalSize.toNat ∧
      fS.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes fL.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes fS.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fL.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fS.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fL.data).owner = ownerLKey ∧
      (PortfolioHeader.readBytes fS.data).owner = ownerSKey)
    (pxCap : (Market.readBytes m.data).markPrice ≤ MAX_PRICE)
    (flatL : ∀ j, j < 8 → portfolioLayout.readSlotBytes fL.data j = zeroLeg)
    (flatS : ∀ j, j < 8 → portfolioLayout.readSlotBytes fS.data j = zeroLeg)
    (data : OpenMode0Data (Dex.readBytes d.data) (Market.readBytes m.data)
      (PortfolioHeader.readBytes fL.data) (PortfolioHeader.readBytes fS.data) qty c.slot) :
    let metas := tradeMetas dexKey mktKey pflLKey ownerLKey pflSKey ownerSKey
    let ix := tradeIx 0 qty (Market.readBytes m.data).markPrice
    let D := Dex.readBytes d.data
    let M := Market.readBytes m.data
    let HL := PortfolioHeader.readBytes fL.data
    let HS := PortfolioHeader.readBytes fS.data
    let fee := UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)
    let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
    let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerLKey, ownerSKey] ix pid) = .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
        (matcherIxGuard : ByteArray → Prop),
        (allowedSigners ownerLKey ∧ ¬ isOffCurve ownerLKey) →
        (allowedSigners ownerSKey ∧ ¬ isOffCurve ownerSKey) →
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c (commitTx c metas [ownerLKey, ownerSKey] t) [ownerLKey, ownerSKey]) ∧
      let post := commitTx c metas [ownerLKey, ownerSKey] t
      (∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflLKey → k ≠ pflSKey → post.accts k = c.accts k) ∧
      ∃ d' m' fL' fS', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflLKey = some fL' ∧ post.accts pflSKey = some fS' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ fL'.owner = pid ∧ fS'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        fL'.data.size = fL.data.size ∧ fS'.data.size = fS.data.size ∧
        Dex.readBytes d'.data = openedDex D fee ∧ Market.readBytes m'.data = openedMkt M qty fee ∧
        PortfolioHeader.readBytes fL'.data = openedHdr HL fee mm im ∧
        PortfolioHeader.readBytes fS'.data = openedHdr HS fee mm im ∧
        portfolioLayout.readSlotBytes fL'.data 0 = openedLeg M mktKey SIDE_LONG qty mm im c.slot ∧
        portfolioLayout.readSlotBytes fS'.data 0 = openedLeg M mktKey SIDE_SHORT qty mm im c.slot ∧
        (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fL'.data j = zeroLeg) ∧
        (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fS'.data j = zeroLeg) :=
  op11_trade_of_core bounds distinct (by decide) hd hm hfL hfS owner size magic linked pxCap
    fun _ _ qf hSp hSl hNz hDp hMA hF0 hF8 hF16 hA0 hA8 hA9 hA16 hA24 hA32 hMS hDL hDR hMt
        hD hM hHL hHS hLL hLS =>
      tradeCore_open_mode0_exists qf hSp hSl hNz hDp hMA hF0 hF8 hF16 hA0 hA8 hA9 hA16 hA24 hA32
        hMS hDL hDR hMt hD hM hHL hHS (fun j hj => (hLL j hj).trans (flatL j.toNat hj))
        (fun j hj => (hLS j hj).trans (flatS j.toNat hj)) magic.2.1 data

#print axioms op11_trade_open_constructive

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeOpenChain."

end Percolator.Verify.AbstractTradeOpenChain
