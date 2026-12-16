import Percolator.Verify.AbstractOp23SettledHyps
import Percolator.Verify.AbstractLiqMode1HelpersB

/-!
Pure deterministic post-state specification for `tradeCore` hand-off modes (`mode = 2` Long->Long
and `mode = 3` Short->Short) and `tradeNettedCore` (`mode = 4`) when a taker reduces/closes a Long
or Short leg while the AMM LP opens from flat (Case A: unallocated or existing flat slot), grows an
existing same-side leg (Case B), or flips across zero (Case C: `mode = 1` + `mode = 2/3`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowModel

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.AbstractReduceOnlyCoreHelpers
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.AbstractWindDownLosingLeg
open Percolator.Verify.TypedGeneralLiveness (kSideOf SyncFits)
open Percolator.Verify.AbstractLiqMode1HelpersB (allocLeg)
open Percolator.Verify.AbstractLiqMode1HelpersA (creditedLeg)
open Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.AbstractOp23SettledDeltas
open Percolator.Verify.AbstractOp23SettledHyps

/-- Pre-trade LP leg state for hand-off (`mode = 2/3`) and non-flipping `mode = 4`. -/
inductive LpStartKind where
  | unalloc
  | flat
  | sameSide
  deriving DecidableEq

def hoTargetSide (mode : UInt8) : UInt8 := if mode == 2 then SIDE_LONG else SIDE_SHORT
def hoOiSide (M : Market) (mode : UInt8) : UInt64 := if mode == 2 then M.oiLong else M.oiShort
def hoRawSide (M : Market) (mode : UInt8) : UInt64 :=
  if mode == 2 then M.rawBasisLong else M.rawBasisShort

def hoRawXfer (M : Market) (LSell : Leg) (mode : UInt8) (qty : UInt64) : UInt64 :=
  sideRedVal (hoOiSide M mode) (hoRawSide M mode) LSell.rawBasis qty

def hoFeeNat (qty markP bps : UInt64) : Nat :=
  if qty = 0 then 0
  else ceilMulDiv (ceilMulDiv qty.toNat markP.toNat POS_SCALE.toNat) bps.toNat BPS_DEN.toNat

def hoFeeVal (qty markP bps : UInt64) : UInt64 := UInt64.ofNat (hoFeeNat qty markP bps)

def hoUpdateEwmaM (M : Market) (qty execPrice markP oiRef : UInt64) : Market :=
  if execPrice == 0 || markP == 0 || oiRef == 0 || M.fundingCfg == 0 then M
  else
    let diff := if execPrice >= markP then execPrice - markP else markP - execPrice
    let raw := diff * POS_SCALE / markP
    let cap := M.maxMoveBps * 100
    { M with premiumEwma := fillPremium (execPrice >= markP) M.premiumEwma cap raw
               (qty * POS_SCALE / oiRef) }

def lpAfterAlloc (kind : LpStartKind) (LBuy : Leg) (mid : UInt64) (mktKey : Pubkey) : Leg :=
  match kind with
  | .unalloc => allocLeg LBuy mid mktKey
  | .flat | .sameSide => LBuy

def flatSettleD (D : Dex) (M : Market) (L : Leg) : Dex := realizeD D M L.posPnl
def flatSettleM (M : Market) (L : Leg) : Market := realizeM M L.posPnl

def flatSettleH (M : Market) (H : PortfolioHeader) (L : Leg) : PortfolioHeader :=
  syncH (realizeH H M L.posPnl) { L with posPnl := realizeRemPnl M L.posPnl } 0 0

def flatSettleL (M : Market) (H : PortfolioHeader) (L : Leg) (curSlot : UInt64) : Leg :=
  let M2 := flatSettleM M L
  let H2 := realizeH H M L.posPnl
  syncL { L with posPnl := realizeRemPnl M L.posPnl } M2.lastOracleSlot H2 curSlot 0 0

def lpSettleD (kind : LpStartKind) (D1 : Dex) (M1 : Market) (HBuy : PortfolioHeader)
    (LBuy0 : Leg) : Dex :=
  match kind with
  | .sameSide => settleFullD D1 M1 HBuy LBuy0
  | .unalloc | .flat => flatSettleD D1 M1 LBuy0

def lpSettleM (kind : LpStartKind) (M1 : Market) (HBuy : PortfolioHeader) (LBuy0 : Leg) : Market :=
  match kind with
  | .sameSide => settleFullM M1 HBuy LBuy0
  | .unalloc | .flat => flatSettleM M1 LBuy0

def lpSettleH (kind : LpStartKind) (M1 : Market) (HBuy : PortfolioHeader) (LBuy0 : Leg) :
    PortfolioHeader :=
  match kind with
  | .sameSide => settleFullH M1 HBuy LBuy0
  | .unalloc | .flat => flatSettleH M1 HBuy LBuy0

def lpSettleL (kind : LpStartKind) (M1 : Market) (HBuy : PortfolioHeader) (LBuy0 : Leg)
    (curSlot : UInt64) : Leg :=
  match kind with
  | .sameSide => settleFullL M1 HBuy LBuy0 curSlot
  | .unalloc | .flat => flatSettleL M1 HBuy LBuy0 curSlot

def LpSettleFits (kind : LpStartKind) (D1 : Dex) (M1 : Market) (HBuy : PortfolioHeader)
    (LBuy0 : Leg) : Prop :=
  match kind with
  | .sameSide => SettleFits D1 M1 HBuy LBuy0
  | .unalloc | .flat =>
      RealizeFits D1 M1 HBuy LBuy0.posPnl ∧
      (if HBuy.totalMm ≥ LBuy0.cachedMm then HBuy.totalMm - LBuy0.cachedMm else 0).toNat +
        M1.minMm.toNat < 2 ^ 64 ∧
      (if HBuy.totalIm ≥ LBuy0.cachedIm then HBuy.totalIm - LBuy0.cachedIm else 0).toNat +
        M1.minMm.toNat < 2 ^ 64 ∧
      LBuy0.lockedMm.toNat ≤ HBuy.totalLockedMm.toNat ∧
      (realizeH HBuy M1 LBuy0.posPnl).capital.toNat + LBuy0.lockedMm.toNat < 2 ^ 64 ∧
      (realizeH HBuy M1 LBuy0.posPnl).capital.toNat + HBuy.totalLockedMm.toNat < 2 ^ 64

def hoSpreadSellH (H : PortfolioHeader) (mode : UInt8) (qty execPrice markP : UInt64) :
    PortfolioHeader :=
  if mode == 2 then applySpreadToLongHdr H qty execPrice markP
  else applySpreadToShortHdr H qty execPrice markP

def hoSpreadBuyH (H : PortfolioHeader) (mode : UInt8) (qty execPrice markP : UInt64) :
    PortfolioHeader :=
  if mode == 2 then applySpreadToShortHdr H qty execPrice markP
  else applySpreadToLongHdr H qty execPrice markP

def hoSellerPaid (mode : UInt8) (execPrice markP : UInt64) : Bool :=
  (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)

def hoFeeDex (D2 : Dex) (fee : UInt64) : Dex :=
  if fee > 0 then
    { D2 with totalCapital := D2.totalCapital - fee, totalRewards := D2.totalRewards + fee }
  else D2

def hoFeeMkt (M3 : Market) (fee qty execPrice markP oiSide : UInt64) : Market :=
  if fee > 0 then
    hoUpdateEwmaM { M3 with rewardAccrued := M3.rewardAccrued + fee } qty execPrice markP oiSide
  else M3

def hoFeeBuyH (HBuy4 : PortfolioHeader) (fee : UInt64) : PortfolioHeader :=
  if fee > 0 then { HBuy4 with capital := HBuy4.capital - fee } else HBuy4

def hoCreditedLeg (kind : LpStartKind) (LBuy2 : Leg) (M5 : Market) (mode : UInt8)
    (rawXfer : UInt64) : Leg :=
  match kind with
  | .unalloc | .flat => creditedLeg LBuy2 M5 (hoTargetSide mode) rawXfer
  | .sameSide => { LBuy2 with rawBasis := LBuy2.rawBasis + rawXfer }

def hoCreditedMkt (kind : LpStartKind) (M5 : Market) : Market :=
  match kind with
  | .unalloc | .flat => { M5 with activeLegs := M5.activeLegs + 1 }
  | .sameSide => M5

def hoPostDex (kind : LpStartKind) (D : Dex) (M : Market) (HSell HBuy : PortfolioHeader)
    (LSell LBuy : Leg) (mktKey : Pubkey) (qty : UInt64) : Dex :=
  let D1 := settleFullD D M HSell LSell
  let M1 := settleFullM M HSell LSell
  let LBuy0 := lpAfterAlloc kind LBuy M.marketId mktKey
  hoFeeDex (lpSettleD kind D1 M1 HBuy LBuy0) (hoFeeVal qty M.markPrice M.tradeFeeBps)

def hoPostMktMid (kind : LpStartKind) (M : Market) (HSell HBuy : PortfolioHeader)
    (LSell LBuy : Leg) (mktKey : Pubkey) (mode : UInt8) (qty : UInt64) : Market :=
  let M1 := settleFullM M HSell LSell
  let M2 := lpSettleM kind M1 HBuy (lpAfterAlloc kind LBuy M.marketId mktKey)
  debitedMkt M2 (settleFullL M HSell LSell 0) (hoRawXfer M LSell mode qty)

def hoPostMktPreCred (kind : LpStartKind) (M : Market) (HSell HBuy : PortfolioHeader)
    (LSell LBuy : Leg) (mktKey : Pubkey) (mode : UInt8) (qty execPrice : UInt64) : Market :=
  let M3 := hoPostMktMid kind M HSell HBuy LSell LBuy mktKey mode qty
  hoFeeMkt M3 (hoFeeVal qty M.markPrice M.tradeFeeBps) qty execPrice M.markPrice (hoOiSide M mode)

def hoPostMkt (kind : LpStartKind) (M : Market) (HSell HBuy : PortfolioHeader)
    (LSell LBuy : Leg) (mktKey : Pubkey) (mode : UInt8) (qty execPrice : UInt64) : Market :=
  hoCreditedMkt kind (hoPostMktPreCred kind M HSell HBuy LSell LBuy mktKey mode qty execPrice)

def hoPostHdrSell (kind : LpStartKind) (M : Market) (HSell HBuy : PortfolioHeader)
    (LSell LBuy : Leg) (mktKey : Pubkey) (mode : UInt8) (qty execPrice curSlot : UInt64) :
    PortfolioHeader :=
  let M3 := hoPostMktMid kind M HSell HBuy LSell LBuy mktKey mode qty
  let HSell3 := reducedHdrAdl (settleFullH M HSell LSell) (settleFullL M HSell LSell curSlot) M3
    (hoRawXfer M LSell mode qty)
  hoSpreadSellH HSell3 mode qty execPrice M.markPrice

def hoPostLegSell (kind : LpStartKind) (M : Market) (HSell HBuy : PortfolioHeader)
    (LSell LBuy : Leg) (mktKey : Pubkey) (mode : UInt8) (qty curSlot : UInt64) : Leg :=
  let M3 := hoPostMktMid kind M HSell HBuy LSell LBuy mktKey mode qty
  postCloseLeg (settleFullH M HSell LSell) (settleFullL M HSell LSell curSlot) M3
    (hoRawXfer M LSell mode qty) curSlot

def hoPostHdrBuyPreCred (kind : LpStartKind) (M : Market) (HSell HBuy : PortfolioHeader)
    (LSell LBuy : Leg) (mktKey : Pubkey) (mode : UInt8) (qty execPrice : UInt64) :
    PortfolioHeader :=
  let M1 := settleFullM M HSell LSell
  let HBuy2 := lpSettleH kind M1 HBuy (lpAfterAlloc kind LBuy M.marketId mktKey)
  hoFeeBuyH (hoSpreadBuyH HBuy2 mode qty execPrice M.markPrice)
    (hoFeeVal qty M.markPrice M.tradeFeeBps)

def hoPostHdrBuy (kind : LpStartKind) (M : Market) (HSell HBuy : PortfolioHeader)
    (LSell LBuy : Leg) (mktKey : Pubkey) (mode : UInt8) (qty execPrice curSlot : UInt64) :
    PortfolioHeader :=
  let M1 := settleFullM M HSell LSell
  let LBuy2 := lpSettleL kind M1 HBuy (lpAfterAlloc kind LBuy M.marketId mktKey) curSlot
  let M5 := hoPostMktPreCred kind M HSell HBuy LSell LBuy mktKey mode qty execPrice
  let M6 := hoCreditedMkt kind M5
  let LCred := hoCreditedLeg kind LBuy2 M5 mode (hoRawXfer M LSell mode qty)
  let HBuy5 := hoPostHdrBuyPreCred kind M HSell HBuy LSell LBuy mktKey mode qty execPrice
  syncH HBuy5 LBuy2 (UInt64.ofNat (newMarginNat LCred M6 M6.mmBps))
    (UInt64.ofNat (newMarginNat LCred M6 M6.imBps))

def hoPostLegBuy (kind : LpStartKind) (M : Market) (HSell HBuy : PortfolioHeader)
    (LSell LBuy : Leg) (mktKey : Pubkey) (mode : UInt8) (qty execPrice curSlot : UInt64) : Leg :=
  let M1 := settleFullM M HSell LSell
  let LBuy2 := lpSettleL kind M1 HBuy (lpAfterAlloc kind LBuy M.marketId mktKey) curSlot
  let M5 := hoPostMktPreCred kind M HSell HBuy LSell LBuy mktKey mode qty execPrice
  let M6 := hoCreditedMkt kind M5
  let LCred := hoCreditedLeg kind LBuy2 M5 mode (hoRawXfer M LSell mode qty)
  let HBuy5 := hoPostHdrBuyPreCred kind M HSell HBuy LSell LBuy mktKey mode qty execPrice
  syncL LCred M6.lastOracleSlot HBuy5 curSlot (UInt64.ofNat (newMarginNat LCred M6 M6.mmBps))
    (UInt64.ofNat (newMarginNat LCred M6 M6.imBps))

/-- Exact post-trade outcome for a taker-reducing / LP-opening-or-growing fill (`mode = 2/3` or
    non-flipping `mode = 4`). -/
def LpGrowTradeOutcome (kind : LpStartKind) (d m pSell pBuy : Ptr) (mktKey : Pubkey)
    (mode : UInt8) (qty execPrice curSlot : UInt64) (D : Dex) (M : Market)
    (HSell HBuy : PortfolioHeader) (LSell LBuy : Leg) (slotSell slotBuy : UInt64)
    (sPost : SvmState) : Prop :=
  let rawXfer := hoRawXfer M LSell mode qty
  let LBuy0 := lpAfterAlloc kind LBuy M.marketId mktKey
  Dex.read sPost d = hoPostDex kind D M HSell HBuy LSell LBuy mktKey qty ∧
  Market.read sPost m = hoPostMkt kind M HSell HBuy LSell LBuy mktKey mode qty execPrice ∧
  PortfolioHeader.read sPost pSell =
    hoPostHdrSell kind M HSell HBuy LSell LBuy mktKey mode qty execPrice curSlot ∧
  PortfolioHeader.read sPost pBuy =
    hoPostHdrBuy kind M HSell HBuy LSell LBuy mktKey mode qty execPrice curSlot ∧
  Leg.read sPost (legPtrAt pSell slotSell) =
    hoPostLegSell kind M HSell HBuy LSell LBuy mktKey mode qty curSlot ∧
  Leg.read sPost (legPtrAt pBuy slotBuy) =
    hoPostLegBuy kind M HSell HBuy LSell LBuy mktKey mode qty execPrice curSlot ∧
  (Market.read sPost m).oiLong = M.oiLong ∧
  (Market.read sPost m).oiShort = M.oiShort ∧
  (Market.read sPost m).rawBasisLong = M.rawBasisLong ∧
  (Market.read sPost m).rawBasisShort = M.rawBasisShort ∧
  (Market.read sPost m).adlLong = M.adlLong ∧
  (Market.read sPost m).adlShort = M.adlShort ∧
  (rawXfer = LSell.rawBasis →
    (Leg.read sPost (legPtrAt pSell slotSell)).rawBasis = 0 ∧
    (Leg.read sPost (legPtrAt pSell slotSell)).side = SIDE_FLAT) ∧
  (rawXfer < LSell.rawBasis →
    (Leg.read sPost (legPtrAt pSell slotSell)).rawBasis = LSell.rawBasis - rawXfer ∧
    (Leg.read sPost (legPtrAt pSell slotSell)).side = hoTargetSide mode) ∧
  (Leg.read sPost (legPtrAt pBuy slotBuy)).active = 1 ∧
  (Leg.read sPost (legPtrAt pBuy slotBuy)).side = hoTargetSide mode ∧
  (Leg.read sPost (legPtrAt pBuy slotBuy)).rawBasis = LBuy0.rawBasis + rawXfer

/-- Exact post-trade outcome for Case C (LP Flip across zero in `tradeNettedCore` `mode = 4`):
    Step 1 (`mode = 1`, `cBoth`) closes LP's opposite leg (`SettledTradeOutcome`), followed by
    Step 2 (`mode = 2/3`, `rem1`) opening LP's new leg from flat (`LpGrowTradeOutcome`). -/
def LpFlipTradeOutcome (hoMode : UInt8) (d m pSell pBuy : Ptr) (mktKey : Pubkey)
    (cBoth rem1 execPrice curSlot : UInt64) (D : Dex) (M : Market)
    (HSell HBuy : PortfolioHeader) (LSell LBuy : Leg) (slotSell slotBuy1 slotBuy2 : UInt64)
    (sMid sPost : SvmState) : Prop :=
  let kind2 : LpStartKind :=
    if LBuy.active ≠ 0 ∧ (if hoMode == 2 then
        sideRedVal M.oiShort M.rawBasisShort LBuy.rawBasis cBoth
      else sideRedVal M.oiLong M.rawBasisLong LBuy.rawBasis cBoth) = LBuy.rawBasis ∧
      (if hoMode == 2 then (settleFullL (settleFullM M HSell LSell) HBuy LBuy curSlot).posPnl
       else (settleFullL M HBuy LBuy curSlot).posPnl) = 0
    then .unalloc else .flat
  (if hoMode == 2 then
    SettledTradeOutcome d m pSell pBuy cBoth execPrice curSlot D M HSell HBuy LSell LBuy
      slotSell slotBuy1 sMid
   else
    SettledTradeOutcome d m pBuy pSell cBoth execPrice curSlot D M HBuy HSell LBuy LSell
      slotBuy1 slotSell sMid) ∧
  LpGrowTradeOutcome kind2 d m pSell pBuy mktKey hoMode rem1 execPrice curSlot
    (Dex.read sMid d) (Market.read sMid m) (PortfolioHeader.read sMid pSell)
    (PortfolioHeader.read sMid pBuy) (Leg.read sMid (legPtrAt pSell slotSell))
    (Leg.read sMid (legPtrAt pBuy slotBuy2)) slotSell slotBuy2 sPost

end Percolator.Verify.TypedOp23LpGrowModel

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowModel."
