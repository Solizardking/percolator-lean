import Percolator.Verify.TypedTradeBundleMeta
import Percolator.Verify.TypedTradeCloseBody
import LeanSVM.Verify.Hygiene

/-!
Constructive compiled `Core.dispatch` Op 11 (`Trade`, `mode = 2`) at the `AccountDb` /
`ProgramAgaveStep` level: closes a winning Long seller (`pflLKey`) to `SIDE_FLAT` with
**provably deferred** `posPnl = winGain LL M > 0` (`realizedPool = 0`, `maxFrontBps = 0`)
via Long→Long hand-off to an empty buyer (`pflCKey`), leaving all other accounts (including
the losing Short portfolio!) untouched.
-/

namespace Percolator.Verify.TypedTradeCloseChain

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.TypedTradeChainHelpers
open Percolator.Verify.AbstractTradeOpenCore Percolator.Verify.TypedTradeCloseStep
open Percolator.Verify.TypedTradeCloseBody Percolator.Verify.TypedTradeBundleMeta

/-- Constructive compiled `Core.dispatch` Op 11 (`Trade`, `mode = 2`) on `AccountDb`:
closes winning Long `pflLKey` to `SIDE_FLAT` with deferred `posPnl = winGain LL M > 0`
(`realizedPool = 0`, `maxFrontBps = 0`) via hand-off to empty buyer `pflCKey`. -/
theorem op11_trade_close_long_handoff_constructive (c : Chain)
    (pid dexKey mktKey pflLKey ownerLKey pflCKey ownerCKey : Pubkey)
    (d m fL fC : ChainAcct) (qty : UInt64)
    (bounds : AgaveTxBounds c (tradeMetas dexKey mktKey pflLKey ownerLKey pflCKey ownerCKey)
      [ownerLKey, ownerCKey] (tradeIx 2 qty (Market.readBytes m.data).markPrice))
    (distinct : [dexKey, mktKey, pflLKey, ownerLKey, pflCKey, ownerCKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hfL : c.accts pflLKey = some fL) (hfC : c.accts pflCKey = some fC)
    (owner : d.owner = pid ∧ m.owner = pid ∧ fL.owner = pid ∧ fC.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      fL.data.size = portfolioLayout.totalSize.toNat ∧
      fC.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes fL.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes fC.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fL.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fC.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fL.data).owner = ownerLKey ∧
      (PortfolioHeader.readBytes fC.data).owner = ownerCKey)
    (pxCap : (Market.readBytes m.data).markPrice ≤ MAX_PRICE)
    (restL : ∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fL.data j = zeroLeg)
    (flatC : ∀ j, j < 8 → portfolioLayout.readSlotBytes fC.data j = zeroLeg)
    (data : CloseMode2Data (Dex.readBytes d.data) (Market.readBytes m.data)
      (PortfolioHeader.readBytes fL.data) (PortfolioHeader.readBytes fC.data)
      (portfolioLayout.readSlotBytes fL.data 0) mktKey qty c.slot) :
    let metas := tradeMetas dexKey mktKey pflLKey ownerLKey pflCKey ownerCKey
    let ix := tradeIx 2 qty (Market.readBytes m.data).markPrice
    let D := Dex.readBytes d.data
    let M := Market.readBytes m.data
    let HL := PortfolioHeader.readBytes fL.data
    let HC := PortfolioHeader.readBytes fC.data
    let LL := portfolioLayout.readSlotBytes fL.data 0
    let fee := UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)
    let mm := UInt64.ofNat (balMarginNat qty M.markPrice M.mmBps M.minMm)
    let im := UInt64.ofNat (balMarginNat qty M.markPrice M.imBps M.minMm)
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerLKey, ownerCKey] ix pid) = .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
        (matcherIxGuard : ByteArray → Prop),
        (allowedSigners ownerLKey ∧ ¬ isOffCurve ownerLKey) →
        (allowedSigners ownerCKey ∧ ¬ isOffCurve ownerCKey) →
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c (commitTx c metas [ownerLKey, ownerCKey] t) [ownerLKey, ownerCKey]) ∧
      let post := commitTx c metas [ownerLKey, ownerCKey] t
      (∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflLKey → k ≠ pflCKey → post.accts k = c.accts k) ∧
      ∃ d' m' fL' fC', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflLKey = some fL' ∧ post.accts pflCKey = some fC' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ fL'.owner = pid ∧ fC'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        fL'.data.size = fL.data.size ∧ fC'.data.size = fC.data.size ∧
        Dex.readBytes d'.data = closedDex D fee ∧ Market.readBytes m'.data = closedMkt M LL fee ∧
        PortfolioHeader.readBytes fL'.data = closedSellerHdr HL LL ∧
        PortfolioHeader.readBytes fC'.data = openedHdr HC fee mm im ∧
        portfolioLayout.readSlotBytes fL'.data 0 = closedSellerLeg LL M c.slot ∧
        portfolioLayout.readSlotBytes fC'.data 0 = openedLeg M mktKey SIDE_LONG qty mm im c.slot ∧
        (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fL'.data j = zeroLeg) ∧
        (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fC'.data j = zeroLeg) :=
  op11_trade_of_core bounds distinct (by decide) hd hm hfL hfC owner size magic linked pxCap
    fun _ _ qf hSp hSl hNz hDp hMA hF0 hF8 hF16 hA0 hA8 hA9 hA16 hA24 hA32 hMS _ hDR hMt
        hD hM hHL hHC hLL hLC =>
      tradeCore_close_long_handoff_exists qf hSp hSl hNz hDp hMA hF0 hF8 hF16 hA0 hA8 hA9 hA16 hA24 hA32
        hMS hDR hMt hD hM hHL hHC (hLL 0 (by decide))
        (fun j hj hne => (hLL j hj).trans (restL j.toNat hj fun h0 => hne (UInt64.toNat_inj.mp h0)))
        (fun j hj => (hLC j hj).trans (flatC j.toNat hj)) magic.2.1 data

#print axioms op11_trade_close_long_handoff_constructive

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeCloseChain."

end Percolator.Verify.TypedTradeCloseChain
