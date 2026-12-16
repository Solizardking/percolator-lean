import Percolator.Verify.TypedAdlReduceMath
import Percolator.Verify.AbstractWindDownLosingLeg

/-!
Pure deterministic settlement, realization, bilateral reduction, spread, and post-close leg
models for Op 23 reducing closes on legs with arbitrary unsettled gains/losses (`entryK ≠ kSide`)
and arbitrary `posPnl ≥ 0`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledMath

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.AbstractReduceOnlyCoreHelpers
open Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.AbstractWindDownLosingLeg
open Percolator.Verify.TypedGeneralLiveness (kSideOf winRawGain winGain SyncFits)

/-- Exact saturated gain credited during `settleAndRefreshLeg` (`0` unless `kSide > entryK`). -/
def settleGainOf (L : Leg) (M : Market) : UInt64 := winGain L M

/-- Exact saturating gross loss debited during `settleAndRefreshLeg` (`0` unless `entryK > kSide`). -/
def settleLossOf (L : Leg) (M : Market) : UInt64 :=
  if L.entryK > kSideOf L M then lossOf L M else 0

def settlePbOf (L : Leg) (M : Market) : UInt64 := minU (settleLossOf L M) L.posPnl
def settleFdOf (L : Leg) (M : Market) (H : PortfolioHeader) : UInt64 :=
  minU (settleLossOf L M - settlePbOf L M) H.capital
def settleLdOf (L : Leg) (M : Market) (H : PortfolioHeader) : UInt64 :=
  minU ((settleLossOf L M - settlePbOf L M) - settleFdOf L M H) L.lockedMm
def settleSfOf (L : Leg) (M : Market) (H : PortfolioHeader) : UInt64 :=
  ((settleLossOf L M - settlePbOf L M) - settleFdOf L M H) - settleLdOf L M H
def settleCapDebOf (L : Leg) (M : Market) (H : PortfolioHeader) : UInt64 :=
  settleFdOf L M H + settleLdOf L M H

def settleMidPnl (L : Leg) (M : Market) : UInt64 :=
  if kSideOf L M > L.entryK then L.posPnl + settleGainOf L M else L.posPnl - settlePbOf L M

def settleMidD (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Dex :=
  if L.entryK > kSideOf L M then waterfallD D M (settlePbOf L M) 0 (settleCapDebOf L M H) else D

def settleMidM (M : Market) (H : PortfolioHeader) (L : Leg) : Market :=
  if kSideOf L M > L.entryK then { M with totalPosPnl := M.totalPosPnl + settleGainOf L M }
  else if L.entryK > kSideOf L M then waterfallM M (settlePbOf L M) 0 (settleCapDebOf L M H)
  else M

def settleMidH (H : PortfolioHeader) (L : Leg) (M : Market) : PortfolioHeader :=
  { H with capital := H.capital - settleFdOf L M H,
           totalLockedMm := H.totalLockedMm - settleLdOf L M H }

def settleMidL (L : Leg) (M : Market) (H : PortfolioHeader) : Leg :=
  { L with entryK := kSideOf L M, lockedMm := L.lockedMm - settleLdOf L M H }

def realizeNav (M : Market) : UInt64 :=
  if M.insurance > 0xFFFFFFFFFFFFFFFF - M.insFronted then 0xFFFFFFFFFFFFFFFF
  else M.insurance + M.insFronted

def realizeCapIns (M : Market) : UInt64 :=
  if M.maxFrontBps.toUInt64 == BPS_DEN then realizeNav M
  else UInt64.ofNat (floorMulDiv (realizeNav M).toNat M.maxFrontBps.toUInt64.toNat BPS_DEN.toNat)

def realizeAvailIns (M : Market) : UInt64 :=
  let cap := realizeCapIns M
  if cap > M.insFronted then
    let rem := cap - M.insFronted
    if rem < M.insurance then rem else M.insurance
  else 0

def realizeFromPool (M : Market) (pp : UInt64) : Bool :=
  pp != 0 && M.status == STATUS_ACTIVE && M.realizedPool >= M.totalPosPnl && M.totalPosPnl > 0

def realizeEntersFront (M : Market) (pp : UInt64) : Bool :=
  pp != 0 && M.status == STATUS_ACTIVE && !(M.realizedPool >= M.totalPosPnl && M.totalPosPnl > 0) &&
  M.maxFrontBps > 0 && M.totalPosPnl > 0

def realizeFromFront (M : Market) (pp : UInt64) : Bool :=
  realizeEntersFront M pp &&
  (M.realizedPool + realizeAvailIns M) >= M.totalPosPnl && pp <= M.totalPosPnl

def realizePaid (M : Market) (pp : UInt64) : UInt64 :=
  if realizeFromPool M pp || realizeFromFront M pp then pp else 0

def realizeRemPnl (M : Market) (pp : UInt64) : UInt64 :=
  if realizeFromPool M pp || realizeFromFront M pp then 0 else pp

def realizeD (D : Dex) (M : Market) (pp : UInt64) : Dex :=
  if realizeFromPool M pp then
    { D with totalResidual := D.totalResidual - pp, totalCapital := D.totalCapital + pp }
  else if realizeFromFront M pp then
    let fromR := minU pp M.realizedPool
    let fromIns := pp - fromR
    { D with totalResidual := D.totalResidual - fromR,
             totalInsurance := D.totalInsurance - fromIns,
             totalCapital := D.totalCapital + pp }
  else D

def realizeM (M : Market) (pp : UInt64) : Market :=
  if realizeFromPool M pp then
    { M with realizedPool := M.realizedPool - pp, totalPosPnl := M.totalPosPnl - pp }
  else if realizeFromFront M pp then
    let fromR := minU pp M.realizedPool
    let fromIns := pp - fromR
    { M with realizedPool := M.realizedPool - fromR,
             insurance := M.insurance - fromIns,
             insFronted := M.insFronted + fromIns,
             cumFronted := M.cumFronted + fromIns,
             totalPosPnl := M.totalPosPnl - pp }
  else M

def realizeH (H : PortfolioHeader) (M : Market) (pp : UInt64) : PortfolioHeader :=
  if realizeFromPool M pp || realizeFromFront M pp then { H with capital := H.capital + pp }
  else H

def settleFullD (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Dex :=
  realizeD (settleMidD D M H L) (settleMidM M H L) (settleMidPnl L M)

def settleFullM (M : Market) (H : PortfolioHeader) (L : Leg) : Market :=
  realizeM (settleMidM M H L) (settleMidPnl L M)

def settleFullH (M : Market) (H : PortfolioHeader) (L : Leg) : PortfolioHeader :=
  let M2 := settleFullM M H L
  let H2 := realizeH (settleMidH H L M) (settleMidM M H L) (settleMidPnl L M)
  let L2 := { settleMidL L M H with posPnl := realizeRemPnl (settleMidM M H L) (settleMidPnl L M) }
  syncH H2 L2 (UInt64.ofNat (newMarginNat L2 M2 M2.mmBps))
    (UInt64.ofNat (newMarginNat L2 M2 M2.imBps))

def settleFullL (M : Market) (H : PortfolioHeader) (L : Leg) (curSlot : UInt64) : Leg :=
  let M2 := settleFullM M H L
  let H2 := realizeH (settleMidH H L M) (settleMidM M H L) (settleMidPnl L M)
  let L2 := { settleMidL L M H with posPnl := realizeRemPnl (settleMidM M H L) (settleMidPnl L M) }
  syncL L2 M2.lastOracleSlot H2 curSlot (UInt64.ofNat (newMarginNat L2 M2 M2.mmBps))
    (UInt64.ofNat (newMarginNat L2 M2 M2.imBps))

/-- Exact arithmetic/solvency preconditions for `realizeWinnerPnl` to succeed. -/
def RealizeFits (D : Dex) (M : Market) (H : PortfolioHeader) (pp : UInt64) : Prop :=
  (realizeFromPool M pp = true →
    pp.toNat ≤ M.realizedPool.toNat ∧ pp.toNat ≤ D.totalResidual.toNat ∧
    pp.toNat ≤ M.totalPosPnl.toNat ∧
    H.capital.toNat + pp.toNat < 2 ^ 64 ∧ D.totalCapital.toNat + pp.toNat < 2 ^ 64) ∧
  (realizeEntersFront M pp = true →
    M.realizedPool.toNat + (realizeAvailIns M).toNat < 2 ^ 64 ∧
    (realizeFromFront M pp = true →
      let fromR := minU pp M.realizedPool
      let fromIns := pp - fromR
      fromR.toNat ≤ D.totalResidual.toNat ∧ fromIns.toNat ≤ M.insurance.toNat ∧
      fromIns.toNat ≤ D.totalInsurance.toNat ∧
      M.insFronted.toNat + fromIns.toNat < 2 ^ 64 ∧
      H.capital.toNat + pp.toNat < 2 ^ 64 ∧ D.totalCapital.toNat + pp.toNat < 2 ^ 64) ∧
    floorMulDiv (realizeNav M).toNat M.maxFrontBps.toUInt64.toNat BPS_DEN.toNat < 2 ^ 64)

/-- Exact non-bankrupt (`shortfall = 0`) preconditions for `settleAndRefreshLeg ... false`
    on any open leg (`entryK` arbitrary, `posPnl ≥ 0`, `STATUS_ACTIVE` or `STATUS_WINDDOWN`). -/
def SettleFits (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop :=
  (L.entryK > kSideOf L M →
    settleSfOf L M H = 0 ∧
    (settlePbOf L M).toNat ≤ M.totalPosPnl.toNat ∧
    (settleLdOf L M H).toNat ≤ H.totalLockedMm.toNat ∧
    (settleFdOf L M H).toNat + (settleLdOf L M H).toNat < 2 ^ 64 ∧
    (settleCapDebOf L M H).toNat ≤ D.totalCapital.toNat ∧
    M.insurance.toNat + (settleCapDebOf L M H).toNat < 2 ^ 64 ∧
    D.totalInsurance.toNat + (settleCapDebOf L M H).toNat < 2 ^ 64 ∧
    M.realizedPool.toNat + (settleCapDebOf L M H).toNat < 2 ^ 64 ∧
    D.totalResidual.toNat + (settleCapDebOf L M H).toNat < 2 ^ 64) ∧
  RealizeFits (settleMidD D M H L) (settleMidM M H L) (settleMidH H L M) (settleMidPnl L M) ∧
  SyncFits { settleMidL L M H with posPnl := realizeRemPnl (settleMidM M H L) (settleMidPnl L M) }
    (settleFullM M H L) (realizeH (settleMidH H L M) (settleMidM M H L) (settleMidPnl L M))

def applySpreadToLongHdr (H : PortfolioHeader) (qty execPrice markPrice : UInt64) :
    PortfolioHeader :=
  let spr := UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat markPrice.toNat)
  if execPrice = 0 ∨ execPrice = markPrice then H
  else if execPrice > markPrice then { H with capital := H.capital + spr }
  else { H with capital := H.capital - spr }

def applySpreadToShortHdr (H : PortfolioHeader) (qty execPrice markPrice : UInt64) :
    PortfolioHeader :=
  let spr := UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat markPrice.toNat)
  if execPrice = 0 ∨ execPrice = markPrice then H
  else if execPrice > markPrice then { H with capital := H.capital - spr }
  else { H with capital := H.capital + spr }

/-- Exact leg state after `bilateralReduceCore` + `freeLegIfEmpty`:
    zeroed iff `active ≠ 0 ∧ red = rawBasis ∧ posPnl = 0`, else preserved (including pending `posPnl > 0`). -/
def postCloseLeg (H1 : PortfolioHeader) (L1 : Leg) (M3 : Market) (red curSlot : UInt64) : Leg :=
  if L1.active ≠ 0 ∧ red = L1.rawBasis ∧ L1.posPnl = 0 then zeroLeg
  else reducedLegAdl H1 L1 M3 red curSlot

def postTradeDex (D : Dex) (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg) : Dex :=
  settleFullD (settleFullD D M HL LL) (settleFullM M HL LL) HS LS

def postTradeMkt (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg) (qty : UInt64) : Market :=
  reducedMktAdl (settleFullM (settleFullM M HL LL) HS LS) LL LS qty
    (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty)
    (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty)

def postTradeHdrL (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg)
    (qty execPrice curSlot : UInt64) : PortfolioHeader :=
  applySpreadToLongHdr
    (reducedHdrAdl (settleFullH M HL LL) (settleFullL M HL LL curSlot)
      (postTradeMkt M HL HS LL LS qty) (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty))
    qty execPrice M.markPrice

def postTradeHdrS (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg)
    (qty execPrice curSlot : UInt64) : PortfolioHeader :=
  let M1 := settleFullM M HL LL
  applySpreadToShortHdr
    (reducedHdrAdl (settleFullH M1 HS LS) (settleFullL M1 HS LS curSlot)
      (postTradeMkt M HL HS LL LS qty) (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty))
    qty execPrice M.markPrice

def postTradeLegL (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg)
    (qty curSlot : UInt64) : Leg :=
  postCloseLeg (settleFullH M HL LL) (settleFullL M HL LL curSlot)
    (postTradeMkt M HL HS LL LS qty) (sideRedVal M.oiLong M.rawBasisLong LL.rawBasis qty) curSlot

def postTradeLegS (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg)
    (qty curSlot : UInt64) : Leg :=
  let M1 := settleFullM M HL LL
  postCloseLeg (settleFullH M1 HS LS) (settleFullL M1 HS LS curSlot)
    (postTradeMkt M HL HS LL LS qty) (sideRedVal M.oiShort M.rawBasisShort LS.rawBasis qty) curSlot

/-- Market fields invariant across non-bankrupt `settleAndRefreshLeg ... false`. -/
structure SettleMktInv (M1 M2 : Market) : Prop where
  oiL : M1.oiLong = M2.oiLong
  oiS : M1.oiShort = M2.oiShort
  rawL : M1.rawBasisLong = M2.rawBasisLong
  rawS : M1.rawBasisShort = M2.rawBasisShort
  adlL : M1.adlLong = M2.adlLong
  adlS : M1.adlShort = M2.adlShort
  mark : M1.markPrice = M2.markPrice
  im : M1.imBps = M2.imBps
  mm : M1.mmBps = M2.mmBps
  minMm : M1.minMm = M2.minMm
  kL : M1.kLong = M2.kLong
  kS : M1.kShort = M2.kShort
  st : M1.status = M2.status
  mid : M1.marketId = M2.marketId
  act : M1.activeLegs = M2.activeLegs
  orac : M1.lastOracleSlot = M2.lastOracleSlot

theorem SettleMktInv.refl (M : Market) : SettleMktInv M M :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SettleMktInv.trans {M1 M2 M3 : Market} (a : SettleMktInv M1 M2) (b : SettleMktInv M2 M3) :
    SettleMktInv M1 M3 :=
  ⟨a.oiL.trans b.oiL, a.oiS.trans b.oiS, a.rawL.trans b.rawL, a.rawS.trans b.rawS,
    a.adlL.trans b.adlL, a.adlS.trans b.adlS, a.mark.trans b.mark, a.im.trans b.im,
    a.mm.trans b.mm, a.minMm.trans b.minMm, a.kL.trans b.kL, a.kS.trans b.kS,
    a.st.trans b.st, a.mid.trans b.mid, a.act.trans b.act, a.orac.trans b.orac⟩

theorem settleFullM_inv (M : Market) (H : PortfolioHeader) (L : Leg) :
    SettleMktInv (settleFullM M H L) M := by
  have h1 : SettleMktInv (settleMidM M H L) M := by
    unfold settleMidM
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split
      · unfold waterfallM creditedM
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact .refl _
  have h2 : SettleMktInv (realizeM (settleMidM M H L) (settleMidPnl L M)) (settleMidM M H L) := by
    unfold realizeM
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact .refl _
  exact h2.trans h1

theorem settleFullL_fields (M : Market) (H : PortfolioHeader) (L : Leg) (curSlot : UInt64) :
    let L1 := settleFullL M H L curSlot
    L1.active = L.active ∧ L1.side = L.side ∧ L1.rawBasis = L.rawBasis ∧
    L1.marketId = L.marketId ∧ L1.market = L.market ∧ L1.entryK = kSideOf L M ∧
    L1.posPnl = realizeRemPnl (settleMidM M H L) (settleMidPnl L M) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem postCloseLeg_posPnl (H1 : PortfolioHeader) (L1 : Leg) (M3 : Market) (red curSlot : UInt64) :
    (postCloseLeg H1 L1 M3 red curSlot).posPnl = L1.posPnl := by
  unfold postCloseLeg
  split
  · rename_i h
    exact h.2.2.symm
  · unfold reducedLegAdl debitedLeg
    split
    · rfl
    · rfl

end Percolator.Verify.TypedOp23SettledMath

#print axioms Percolator.Verify.TypedOp23SettledMath.settleFullM_inv
#print axioms Percolator.Verify.TypedOp23SettledMath.settleFullL_fields
#print axioms Percolator.Verify.TypedOp23SettledMath.postCloseLeg_posPnl
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledMath."
