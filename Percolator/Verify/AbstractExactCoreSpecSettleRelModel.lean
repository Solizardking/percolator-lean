import Percolator.Verify.AbstractExactCoreSpecLiqModel
import LeanSVM.Verify.Hygiene
/-!
# Exact functional model of `settleAndRefreshLeg` (Issue #171, keystone)

Pure record-level post-state functions over `Dex`, `Market`, `PortfolioHeader`, and `Leg` for the
compiled Core kernel `settleAndRefreshLeg` and its phases: the loser credit (`creditMarketFromLoser`),
the bad-debt buffer charge (`writeOffShortfall`), the `lockedMm` firewall (`settleFirewallLoss`), the
`WINDDOWN` flip, the saturating gain credit, the winner realization (`realizeWinnerPnl`), and the final
margin sync. This leaf holds definitions only, plus the `Flow` Nat-balance relation every phase exports.
-/
namespace Percolator.Verify.AbstractExactCoreSpecSettleRelModel
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecLiqModel

/-- The four typed records a leg-slot kernel reads and writes. -/
structure Rec where
  dex : Dex
  mkt : Market
  hdr : PortfolioHeader
  leg : Leg

/-- Nat-level (no-wrap) balances between the records before (`a`) and after (`b`) a settlement phase.
    Each field pairs a `Dex` aggregate with the market or portfolio bucket it mirrors. -/
structure Flow (a b : Rec) : Prop where
  ins : b.dex.totalInsurance.toNat + a.mkt.insurance.toNat = a.dex.totalInsurance.toNat + b.mkt.insurance.toNat
  buf : b.dex.totalBuffer.toNat + a.mkt.buffer.toNat = a.dex.totalBuffer.toNat + b.mkt.buffer.toNat
  res : b.dex.totalResidual.toNat + a.mkt.realizedPool.toNat =
    a.dex.totalResidual.toNat + b.mkt.realizedPool.toNat
  cap : b.dex.totalCapital.toNat + a.hdr.capital.toNat + a.leg.lockedMm.toNat =
    a.dex.totalCapital.toNat + b.hdr.capital.toNat + b.leg.lockedMm.toNat
  lock : b.hdr.totalLockedMm.toNat + a.leg.lockedMm.toNat = a.hdr.totalLockedMm.toNat + b.leg.lockedMm.toNat
  rewD : b.dex.totalRewards = a.dex.totalRewards
  rewM : b.mkt.rewardAccrued = a.mkt.rewardAccrued
  vault : b.dex.vaultBalance = a.dex.vaultBalance

/-- A phase that changes nothing balances trivially. -/
theorem Flow.refl (a : Rec) : Flow a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Phase balances compose. -/
theorem Flow.trans {a b c : Rec} (x : Flow a b) (y : Flow b c) : Flow a c := by
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := x
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := y
  exact ⟨by omega, by omega, by omega, by omega, by omega, y6.trans x6, y7.trans x7, y8.trans x8⟩

/-- Dex after `creditMarketFromLoser c`: `insFronted` repaid into insurance first, the rest to residual. -/
def loserD (D : Dex) (M : Market) (c : UInt64) : Dex :=
  { D with totalInsurance := D.totalInsurance + minU c M.insFronted,
           totalResidual := D.totalResidual + (c - minU c M.insFronted) }

/-- Market after `creditMarketFromLoser c`. -/
def loserM (M : Market) (c : UInt64) : Market :=
  { M with insFronted := M.insFronted - minU c M.insFronted,
           insurance := M.insurance + minU c M.insFronted,
           cumRepaid := M.cumRepaid + minU c M.insFronted,
           realizedPool := M.realizedPool + (c - minU c M.insFronted) }

/-- Market after the buffer charge of `writeOffShortfall sf`, before the charge is credited back. -/
def chargeM (M : Market) (sf : UInt64) : Market :=
  { M with buffer := M.buffer - minU sf M.buffer, cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer }

/-- Dex after `writeOffShortfall sf`. -/
def woD (D : Dex) (M : Market) (sf : UInt64) : Dex :=
  loserD { D with totalBuffer := D.totalBuffer - minU sf M.buffer } M (minU sf M.buffer)

/-- Market after `writeOffShortfall sf`. -/
def woM (M : Market) (sf : UInt64) : Market := loserM (chargeM M sf) (minU sf M.buffer)

/-- Free-capital debit of the firewall: what is left of the loss after burning `posPnl`. -/
def fwFd (H : PortfolioHeader) (pp loss : UInt64) : UInt64 := minU (loss - minU loss pp) H.capital

/-- Locked-margin debit of the firewall, from this leg's own `lockedMm` only. -/
def fwLd (H : PortfolioHeader) (L : Leg) (pp loss : UInt64) : UInt64 :=
  minU (loss - minU loss pp - fwFd H pp loss) L.lockedMm

/-- Shortfall of the firewall: the loss no bucket of the portfolio could pay. -/
def fwSf (H : PortfolioHeader) (L : Leg) (pp loss : UInt64) : UInt64 :=
  loss - minU loss pp - fwFd H pp loss - fwLd H L pp loss

/-- Market after the `posPnl` burn of the firewall. -/
def burnM (M : Market) (pp loss : UInt64) : Market := { M with totalPosPnl := M.totalPosPnl - minU loss pp }

/-- Exact records after `settleFirewallLoss` settles `loss` against a leg holding `pp` of `posPnl`. -/
def fwR (r : Rec) (pp loss : UInt64) : Rec where
  dex := loserD { woD r.dex (burnM r.mkt pp loss) (fwSf r.hdr r.leg pp loss) with
      totalCapital := (woD r.dex (burnM r.mkt pp loss) (fwSf r.hdr r.leg pp loss)).totalCapital -
        (fwFd r.hdr pp loss + fwLd r.hdr r.leg pp loss) }
    (woM (burnM r.mkt pp loss) (fwSf r.hdr r.leg pp loss)) (fwFd r.hdr pp loss + fwLd r.hdr r.leg pp loss)
  mkt := loserM (woM (burnM r.mkt pp loss) (fwSf r.hdr r.leg pp loss))
    (fwFd r.hdr pp loss + fwLd r.hdr r.leg pp loss)
  hdr := { r.hdr with capital := r.hdr.capital - fwFd r.hdr pp loss,
                      totalLockedMm := r.hdr.totalLockedMm - fwLd r.hdr r.leg pp loss }
  leg := { r.leg with lockedMm := r.leg.lockedMm - fwLd r.hdr r.leg pp loss }

/-- The `WINDDOWN` flip: a shortfall that leaves an active market with an empty buffer winds it down. -/
def flipM (M : Market) (sf : UInt64) : Market :=
  if sf > 0 ∧ (M.status == STATUS_ACTIVE && M.buffer == 0) = true then { M with status := STATUS_WINDDOWN } else M

/-- Saturating insurance NAV `insurance + insFronted` read by `realizeWinnerPnl`. -/
def navOf (M : Market) : UInt64 :=
  if M.insurance > 0xFFFFFFFFFFFFFFFF - M.insFronted then 0xFFFFFFFFFFFFFFFF else M.insurance + M.insFronted

/-- Cumulative fronting cap: `maxFrontBps` of the insurance NAV. -/
def capInsOf (M : Market) : UInt64 :=
  if (M.maxFrontBps.toUInt64 == BPS_DEN) = true then navOf M
  else UInt64.ofNat ((navOf M).toNat * M.maxFrontBps.toUInt64.toNat / BPS_DEN.toNat)

/-- Insurance still available for fronting. -/
def availOf (M : Market) : UInt64 :=
  if capInsOf M > M.insFronted then minU (capInsOf M - M.insFronted) M.insurance else 0

/-- `realizeWinnerPnl pp` realizes: nonzero `pp`, active market, and the pool (plus bounded fronting)
    covers the whole market's positive PnL. -/
def winGo (M : Market) (pp : UInt64) : Bool :=
  decide (pp ≠ 0 ∧ M.status = STATUS_ACTIVE ∧ M.totalPosPnl > 0 ∧ (M.realizedPool ≥ M.totalPosPnl ∨
    (M.maxFrontBps > 0 ∧ M.realizedPool + availOf M ≥ M.totalPosPnl ∧ pp ≤ M.totalPosPnl)))

/-- Dex after a realization of `pp`: from the pool first, the rest fronted by insurance. -/
def frontD (D : Dex) (M : Market) (pp : UInt64) : Dex :=
  { D with totalResidual := D.totalResidual - minU pp M.realizedPool,
           totalInsurance := D.totalInsurance - (pp - minU pp M.realizedPool),
           totalCapital := D.totalCapital + pp }

/-- Market after a realization of `pp`. -/
def frontM (M : Market) (pp : UInt64) : Market :=
  { M with realizedPool := M.realizedPool - minU pp M.realizedPool,
           insurance := M.insurance - (pp - minU pp M.realizedPool),
           insFronted := M.insFronted + (pp - minU pp M.realizedPool),
           cumFronted := M.cumFronted + (pp - minU pp M.realizedPool),
           totalPosPnl := M.totalPosPnl - pp }

/-- Header after a realization of `pp` into free capital. -/
def frontH (H : PortfolioHeader) (pp : UInt64) : PortfolioHeader := { H with capital := H.capital + pp }

/-- Dex after `realizeWinnerPnl pp`. -/
def winD (D : Dex) (M : Market) (pp : UInt64) : Dex := if winGo M pp = true then frontD D M pp else D

/-- Market after `realizeWinnerPnl pp`. -/
def winM (M : Market) (pp : UInt64) : Market := if winGo M pp = true then frontM M pp else M

/-- Header after `realizeWinnerPnl pp`. -/
def winH (H : PortfolioHeader) (M : Market) (pp : UInt64) : PortfolioHeader :=
  if winGo M pp = true then frontH H pp else H

/-- Unrealized `posPnl` returned by `realizeWinnerPnl pp`. -/
def winRet (M : Market) (pp : UInt64) : UInt64 := if winGo M pp = true then 0 else pp

/-- Exact records after the tail of `settleAndRefreshLeg`: realize `pp`, store the rest, sync margins. -/
def tailR (cur : UInt64) (r : Rec) (pp : UInt64) : Rec where
  dex := winD r.dex r.mkt pp
  mkt := winM r.mkt pp
  hdr := syncH (winM r.mkt pp) (winH r.hdr r.mkt pp) { r.leg with posPnl := winRet r.mkt pp }
  leg := syncL cur (winM r.mkt pp) (winH r.hdr r.mkt pp) { r.leg with posPnl := winRet r.mkt pp }

/-- Saturated raw gain `⌊rawBasis * (k - entryK) / (POS_SCALE * K_SCALE)⌋`. -/
def gainRaw (L : Leg) (k : UInt64) : UInt64 :=
  UInt64.ofNat (min (2 ^ 64 - 1) (L.rawBasis.toNat * (k - L.entryK).toNat / (POS_SCALE * K_SCALE).toNat))

/-- Saturated loss `⌈rawBasis * (entryK - k) / (POS_SCALE * K_SCALE)⌉`. -/
def lossRaw (L : Leg) (k : UInt64) : UInt64 :=
  UInt64.ofNat (min (2 ^ 64 - 1)
    ((L.rawBasis.toNat * (L.entryK - k).toNat + (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat))

/-- Credited gain after the `posPnl` and `totalPosPnl` saturation. -/
def gainOf (M : Market) (L : Leg) : UInt64 :=
  satAddGain (gainRaw L (kSideOf M L.side)) L.posPnl M.totalPosPnl

/-- The leg carries a position whose `entryK` must be settled. -/
def live (L : Leg) : Bool := L.side != SIDE_FLAT && decide (L.rawBasis > 0)

/-- Records after the `K` settlement of a losing leg: firewall on `loss`, flip, `entryK := k`. -/
def lossR (r : Rec) (pp loss k : UInt64) : Rec where
  dex := (fwR r pp loss).dex
  mkt := flipM (fwR r pp loss).mkt (fwSf r.hdr r.leg pp loss)
  hdr := (fwR r pp loss).hdr
  leg := { (fwR r pp loss).leg with entryK := k }

/-- Records after the `K` settlement stage of `settleAndRefreshLeg`. -/
def kR (r : Rec) : Rec :=
  if live r.leg = true then
    if kSideOf r.mkt r.leg.side > r.leg.entryK then
      { r with mkt := { r.mkt with totalPosPnl := r.mkt.totalPosPnl + gainOf r.mkt r.leg },
               leg := { r.leg with entryK := kSideOf r.mkt r.leg.side } }
    else if r.leg.entryK > kSideOf r.mkt r.leg.side then
      lossR r r.leg.posPnl (lossRaw r.leg (kSideOf r.mkt r.leg.side)) (kSideOf r.mkt r.leg.side)
    else { r with leg := { r.leg with entryK := kSideOf r.mkt r.leg.side } }
  else r

/-- The leg's `posPnl` after the `K` settlement stage (not yet stored). -/
def kPnl (r : Rec) : UInt64 :=
  if live r.leg = true then
    if kSideOf r.mkt r.leg.side > r.leg.entryK then r.leg.posPnl + gainOf r.mkt r.leg
    else if r.leg.entryK > kSideOf r.mkt r.leg.side then
      r.leg.posPnl - minU (lossRaw r.leg (kSideOf r.mkt r.leg.side)) r.leg.posPnl
    else r.leg.posPnl
  else r.leg.posPnl

/-- Return value of `settleAndRefreshLeg`: the firewall shortfall of a live losing leg, else zero. -/
def settleRet (M : Market) (H : PortfolioHeader) (L : Leg) : UInt64 :=
  if live L = true ∧ ¬ kSideOf M L.side > L.entryK ∧ L.entryK > kSideOf M L.side then
    fwSf H L L.posPnl (lossRaw L (kSideOf M L.side))
  else 0

/-- Exact records after `settleAndRefreshLeg` at `cur`. -/
def settleM (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) (cur : UInt64) : Rec :=
  tailR cur (kR ⟨D, M, H, L⟩) (kPnl ⟨D, M, H, L⟩)

end Percolator.Verify.AbstractExactCoreSpecSettleRelModel

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecSettleRelModel."
