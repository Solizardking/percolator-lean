import Percolator.Verify.AbstractExactCoreSpecTradeFee
import Percolator.Verify.AbstractExactCoreSpecTradeStack

/-!
# Exact record-level model for the `tradeCore` open tail (mode 0)

`openTail` is the compiled code of `tradeCore` mode 0 after the two `settleAndRefreshLeg` calls, and
`openModel` is its pure `TradeState` post-state: exec spread, both-side fee, the six-field market write
(`openMkt`) and the two leg credits. `OpenGuards` / `OpenOk` record what a successful run establishes.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeOpen
open Percolator.Verify.AbstractReduceOnlyCoreHelpers

open LeanSVM LeanSVM.Math LeanSVM.Verify
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.AbstractExactCoreSpecTradeLeg Percolator.Verify.AbstractExactCoreSpecTradeState
open Percolator.Verify.AbstractExactCoreSpecTradeModel Percolator.Verify.AbstractExactCoreSpecTradePrims
open Percolator.Verify.AbstractExactCoreSpecTradeFee Percolator.Verify.AbstractExactCoreSpecTradeStack

/-- `tradeCore` mode 0 after both settles (verbatim kernel code). -/
def openTail (dData mData fLData fSData : Ptr) (slotL slotS qty execPrice freshCtx curSlot : UInt64) :
    SolanaM Unit := do
  let lpL := legPtrAt fLData slotL
  let lpS := legPtrAt fSData slotS
  applyExecSpread mData fLData fSData qty execPrice
  let oiL ← Market.get_oiLong mData
  let oiS ← Market.get_oiShort mData
  let rL  ← Market.get_rawBasisLong mData
  let rS  ← Market.get_rawBasisShort mData
  let maxOi ← Market.get_maxOi mData
  let oiL' ← checkedAdd64 oiL qty
  let oiS' ← checkedAdd64 oiS qty
  SolanaM.require (oiL' <= maxOi && oiS' <= maxOi) PErr.oiLimitExceeded
  let markP ← Market.get_markPrice mData
  let maxOi' := if oiL' > oiS' then oiL' else oiS'
  let openNot ← mulDiv64Ceil maxOi' markP POS_SCALE
  SolanaM.require (openNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
  let rawAddL ← postAdlRawAddU64 qty oiL rL
  let rawAddS ← postAdlRawAddU64 qty oiS rS
  let rL' ← checkedAdd64 rL rawAddL
  let rS' ← checkedAdd64 rS rawAddS
  SolanaM.require (rL' <= MAX_RAW && rS' <= MAX_RAW && oiL' <= rL' && oiS' <= rS') PErr.oiLimitExceeded
  let adlL' ← deriveAdlU64 oiL' rL'
  let adlS' ← deriveAdlU64 oiS' rS'
  let newRawL ← checkedAdd64 (← Leg.get_rawBasis lpL) rawAddL
  let newRawS ← checkedAdd64 (← Leg.get_rawBasis lpS) rawAddS
  SolanaM.require ((← legCloseCap newRawL oiL' rL') > 0 &&
                   (← legCloseCap newRawS oiS' rS') > 0) PErr.invalidParams
  let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps mData)
  if fee > 0 then
    let cL ← PortfolioHeader.get_capital fLData
    let cS ← PortfolioHeader.get_capital fSData
    SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
    PortfolioHeader.set_capital fLData (cL - fee)
    PortfolioHeader.set_capital fSData (cS - fee)
    creditTradeFee dData mData (← checkedAdd64 fee fee)
    updatePremiumEwma mData qty execPrice markP maxOi'
  Market.set_oiLong mData oiL'
  Market.set_oiShort mData oiS'
  Market.set_rawBasisLong mData  rL'
  Market.set_rawBasisShort mData rS'
  Market.set_adlLong mData  adlL'
  Market.set_adlShort mData adlS'
  creditLegRaw mData fLData slotL SIDE_LONG  rawAddL curSlot
  creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot
  requirePortfolioIm fLData freshCtx curSlot
  requirePortfolioIm fSData freshCtx curSlot

/-- Long-side raw-basis increment of an open of `qty` on market `M`. -/
def openAddL (M : Market) (qty : UInt64) : UInt64 := postAdlAdd qty M.oiLong M.rawBasisLong

/-- Short-side raw-basis increment of an open of `qty` on market `M`. -/
def openAddS (M : Market) (qty : UInt64) : UInt64 := postAdlAdd qty M.oiShort M.rawBasisShort

/-- The six-field market write of an open: values computed on `M0`, written onto `M`. -/
def openMkt (M0 M : Market) (qty : UInt64) : Market :=
  { M with oiLong := M0.oiLong + qty
           oiShort := M0.oiShort + qty
           rawBasisLong := M0.rawBasisLong + openAddL M0 qty
           rawBasisShort := M0.rawBasisShort + openAddS M0 qty
           adlLong := deriveAdlVal (M0.oiLong + qty) (M0.rawBasisLong + openAddL M0 qty)
           adlShort := deriveAdlVal (M0.oiShort + qty) (M0.rawBasisShort + openAddS M0 qty) }

/-- Reference open interest `max(oiLong', oiShort')` fed to `updatePremiumEwma` by an open. -/
def openOiRef (M : Market) (qty : UInt64) : UInt64 :=
  if M.oiLong + qty > M.oiShort + qty then M.oiLong + qty else M.oiShort + qty

/-- Records after the exec spread and the both-side fee of an open. -/
def openPaid (T : TradeState) (qty px : UInt64) : TradeState :=
  feeBoth (spreadModel T qty px) (feeVal T.mkt qty) qty px (openOiRef T.mkt qty)

/-- Pure post-state of `openTail`: spread, fee, six-field market write, long credit, short credit. -/
def openModel (T : TradeState) (qty px cur : UInt64) : TradeState :=
  creditS (creditL { openPaid T qty px with mkt := openMkt T.mkt (openPaid T qty px).mkt qty }
    SIDE_LONG (openAddL T.mkt qty) cur) SIDE_SHORT (openAddS T.mkt qty) cur

/-- The checked arithmetic a successful open establishes on the post-settle market `M`. -/
structure OpenGuards (M : Market) (qty : UInt64) : Prop where
  oiL : M.oiLong.toNat + qty.toNat < 2 ^ 64
  oiS : M.oiShort.toNat + qty.toNat < 2 ^ 64
  maxL : M.oiLong + qty ≤ M.maxOi
  maxS : M.oiShort + qty ≤ M.maxOi
  rawL : M.rawBasisLong.toNat + (openAddL M qty).toNat < 2 ^ 64
  rawS : M.rawBasisShort.toNat + (openAddS M qty).toNat < 2 ^ 64
  adlL : M.oiLong + qty ≤ M.rawBasisLong + openAddL M qty
  adlS : M.oiShort + qty ≤ M.rawBasisShort + openAddS M qty
  addL : (openAddL M qty).toNat = postAdlNat qty M.oiLong M.rawBasisLong
  addS : (openAddS M qty).toNat = postAdlNat qty M.oiShort M.rawBasisShort

/-- Everything a successful `openTail` run establishes on the post-settle records. -/
structure OpenOk (T : TradeState) (qty px : UInt64) : Prop where
  guards : OpenGuards T.mkt qty
  spread : SpreadOk T qty px
  feeNat : (feeVal T.mkt qty).toNat = marginReqNat qty.toNat T.mkt.markPrice.toNat T.mkt.tradeFeeBps.toNat
  fee : feeVal T.mkt qty > 0 →
    feeVal T.mkt qty ≤ (spreadModel T qty px).hdrL.capital ∧
    feeVal T.mkt qty ≤ (spreadModel T qty px).hdrS.capital ∧
    (feeVal T.mkt qty).toNat + (feeVal T.mkt qty).toNat < 2 ^ 64 ∧
    FeeOk (spreadModel T qty px).dex (spreadModel T qty px).mkt (feeVal T.mkt qty + feeVal T.mkt qty)
  creditL : CreditOk (openMkt T.mkt (openPaid T qty px).mkt qty) (openPaid T qty px).hdrL
    (openPaid T qty px).legL SIDE_LONG (openAddL T.mkt qty)
  creditS : CreditOk (creditedMkt (openMkt T.mkt (openPaid T qty px).mkt qty) (openPaid T qty px).legL)
    (openPaid T qty px).hdrS (openPaid T qty px).legS SIDE_SHORT (openAddS T.mkt qty)

end Percolator.Verify.AbstractExactCoreSpecTradeOpen

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeOpen."
