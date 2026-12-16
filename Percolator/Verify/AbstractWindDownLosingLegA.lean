/-
  Percolator.Verify.AbstractWindDownLosingLeg -- Issue #102:
  Constructive `RefreshLeg` (`optFlag = 0` & `optFlag = 2` `probeBankrupt` sibling sequences),
  constructive `ClearDeadLeg` (`Op 13`) for losing / bankrupt-marked legs (`sf > 0`, `OI > 0`),
  inductive OI-to-zero drain over mixed winning/solvent and losing/bankrupt legs,
  and end-to-end composition with `AbstractWindDownComplete` (`ResolveMarket` -> `ClaimResolved`)
  and `TypedOutageExit` (`WithdrawCollateral`).
-/
import Percolator.Verify.AbstractWindDownComplete
import Percolator.Verify.AbstractWindDownMulti
import Percolator.Verify.TypedGeneralLiveness
import Percolator.Verify.TypedMultiMarketOutageExit
import Percolator.Verify.TypedLiquidationExists
import LeanSVM.Verify.SlotFrameAuto
import LeanSVM.Verify.QueueDrainAuto
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractWindDownLosingLeg
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs
/-! ### 1. Exact Pure Models for Losing-Leg Shortfall, Waterfall, and Wind-Down Side Close -/

/-- Exact saturating gross loss `min(2^64 - 1, ceil(rawBasis * (entryK - kSide) / (POS_SCALE * K_SCALE)))`. -/
def lossOf (L : Leg) (M : Market) : UInt64 :=
  UInt64.ofNat (min (2 ^ 64 - 1)
    ((L.rawBasis.toNat * (L.entryK - kSideOf L M).toNat + (POS_SCALE * K_SCALE).toNat - 1) /
      (POS_SCALE * K_SCALE).toNat))

/-- Exact shortfall after burning `L.posPnl` and draining `H.capital` and `L.lockedMm`. -/
def shortfallOf (L : Leg) (M : Market) (H : PortfolioHeader) : UInt64 :=
  let loss := lossOf L M
  let pb := minU loss L.posPnl
  let fd := minU (loss - pb) H.capital
  let ld := minU ((loss - pb) - fd) L.lockedMm
  ((loss - pb) - fd) - ld

/-- Buffer charge `min(shortfall, M.buffer)` in `writeOffShortfall`. -/
def bufChargeOf (L : Leg) (M : Market) (H : PortfolioHeader) : UInt64 :=
  minU (shortfallOf L M H) M.buffer

/-- Total portfolio capital + locked margin debited from loser (`H.capital + L.lockedMm` when `sf > 0`). -/
def capDebOf (L : Leg) (M : Market) (H : PortfolioHeader) : UInt64 :=
  let loss := lossOf L M
  let pb := minU loss L.posPnl
  let fd := minU (loss - pb) H.capital
  let ld := minU ((loss - pb) - fd) L.lockedMm
  fd + ld

/-- Market update from `creditMarketFromLoser` (`insFronted` repaid senior before `realizedPool`). -/
def creditedM (M : Market) (amt : UInt64) : Market :=
  let repay := minU amt M.insFronted
  let toR := amt - repay
  { M with
    insFronted := M.insFronted - repay
    insurance := M.insurance + repay
    cumRepaid := M.cumRepaid + repay
    realizedPool := M.realizedPool + toR }

/-- Dex update from `creditMarketFromLoser`. -/
def creditedD (D : Dex) (M : Market) (amt : UInt64) : Dex :=
  let repay := minU amt M.insFronted
  let toR := amt - repay
  { D with
    totalInsurance := D.totalInsurance + repay
    totalResidual := D.totalResidual + toR }

/-- Market state after `settleFirewallLoss` waterfall (burning `pb`, charging `bufCharge`, crediting `capDeb`). -/
def waterfallM (M : Market) (pb bufCharge capDeb : UInt64) : Market :=
  let M1 := { M with
    totalPosPnl := M.totalPosPnl - pb
    buffer := M.buffer - bufCharge
    cumBadDebtPaid := M.cumBadDebtPaid + bufCharge }
  creditedM (creditedM M1 bufCharge) capDeb

/-- Dex state after `settleFirewallLoss` waterfall. -/
def waterfallD (D : Dex) (M : Market) (pb bufCharge capDeb : UInt64) : Dex :=
  let M1 := { M with
    totalPosPnl := M.totalPosPnl - pb
    buffer := M.buffer - bufCharge
    cumBadDebtPaid := M.cumBadDebtPaid + bufCharge }
  let D1 := { D with
    totalBuffer := D.totalBuffer - bufCharge
    totalCapital := D.totalCapital - capDeb }
  creditedD (creditedD D1 M1 bufCharge) (creditedM M1 bufCharge) capDeb

/-- Market state after `ClearDeadLeg` of a losing leg (`sf > 0`) in wind-down. -/
def losingClearedM (M : Market) (L : Leg) (H : PortfolioHeader) : Market :=
  let loss := lossOf L M
  let pb := minU loss L.posPnl
  let Mwf := waterfallM M pb (bufChargeOf L M H) (capDebOf L M H)
  { closeWdM Mwf L.side L.rawBasis with activeLegs := M.activeLegs - 1 }

/-- Dex state after `ClearDeadLeg` of a losing leg (`sf > 0`) in wind-down. -/
def losingClearedD (D : Dex) (M : Market) (L : Leg) (H : PortfolioHeader) : Dex :=
  let loss := lossOf L M
  let pb := minU loss L.posPnl
  waterfallD D M pb (bufChargeOf L M H) (capDebOf L M H)

/-- Portfolio header after `ClearDeadLeg` of a losing leg (`sf > 0`). -/
def losingClearedH (H : PortfolioHeader) (L : Leg) : PortfolioHeader :=
  { H with
    totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
    totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0
    capital := 0
    totalLockedMm := H.totalLockedMm - L.lockedMm }

private theorem minU_eq_right_of_le {a b : UInt64} (h : b.toNat ≤ a.toNat) : minU a b = b :=
  ite_eq_right fun hlt => Nat.not_lt_of_ge h (UInt64.lt_iff_toNat_lt.mp hlt)

theorem minU_le_left_toNat (a b : UInt64) : (minU a b).toNat ≤ a.toNat :=
  minU_toNat a b ▸ Nat.min_le_left _ _

theorem minU_le_right_toNat (a b : UInt64) : (minU a b).toNat ≤ b.toNat :=
  minU_toNat a b ▸ Nat.min_le_right _ _

theorem sub_minU_le_left (a b : UInt64) : (a - minU a b).toNat ≤ a.toNat :=
  u64_sub_toNat (minU_le_left_toNat a b) ▸ Nat.sub_le _ _

private theorem sub_minU_toNat (a b : UInt64) : (a - minU a b).toNat = a.toNat - b.toNat := by
  rw [u64_sub_toNat (minU_le_left_toNat a b), minU_toNat]
  omega

theorem u64_ofNat_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat' ▸ Nat.mod_eq_of_lt h

theorem u64_ofNat_pos {n : Nat} (hpos : 0 < n) (h : n < 2 ^ 64) : UInt64.ofNat n > 0 :=
  UInt64.lt_iff_toNat_lt.mpr (by simpa [u64_ofNat_toNat_of_lt h] using hpos)

theorem u64_ofNat_sub_eq {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    UInt64.ofNat a - UInt64.ofNat b = UInt64.ofNat (a - b) := by
  have hb : b < 2 ^ 64 := Nat.lt_of_le_of_lt hle ha
  apply UInt64.toNat_inj.mp
  rw [u64_sub_toNat (by rwa [u64_ofNat_toNat_of_lt hb, u64_ofNat_toNat_of_lt ha]),
    u64_ofNat_toNat_of_lt ha, u64_ofNat_toNat_of_lt hb, u64_ofNat_toNat_of_lt (by omega)]

theorem u64_pos_iff_toNat_pos (x : UInt64) : x > 0 ↔ 0 < x.toNat :=
  UInt64.lt_iff_toNat_lt

theorem u64_add_bound {a b c d : UInt64} (h1 : b.toNat ≤ c.toNat) (h2 : a.toNat + c.toNat + d.toNat < 2 ^ 64)
    {e : UInt64} (h3 : e.toNat ≤ d.toNat) : (a + b).toNat + e.toNat < 2 ^ 64 := by
  have := u64_add_toNat (x := a) (y := b) (by omega)
  omega

theorem shortfallOf_toNat (L : Leg) (M : Market) (H : PortfolioHeader) :
    (shortfallOf L M H).toNat = (lossOf L M).toNat - L.posPnl.toNat - H.capital.toNat - L.lockedMm.toNat := by
  simp only [shortfallOf, sub_minU_toNat]

theorem shortfall_pos_of_lt {L : Leg} {M : Market} {H : PortfolioHeader}
    (hlt : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < (lossOf L M).toNat) :
    0 < (shortfallOf L M H).toNat ∧
    minU (lossOf L M) L.posPnl = L.posPnl ∧
    minU (lossOf L M - L.posPnl) H.capital = H.capital ∧
    minU ((lossOf L M - L.posPnl) - H.capital) L.lockedMm = L.lockedMm ∧
    capDebOf L M H = H.capital + L.lockedMm ∧
    (shortfallOf L M H).toNat = (lossOf L M).toNat - (L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat) := by
  have ePb := minU_eq_right_of_le (a := lossOf L M) (b := L.posPnl) (by omega)
  have h1 := u64_sub_toNat (x := lossOf L M) (y := L.posPnl) (by omega)
  have eFd := minU_eq_right_of_le (a := lossOf L M - L.posPnl) (b := H.capital) (by omega)
  have h2 := u64_sub_toNat (x := lossOf L M - L.posPnl) (y := H.capital) (by omega)
  have eLd := minU_eq_right_of_le (a := (lossOf L M - L.posPnl) - H.capital) (b := L.lockedMm) (by omega)
  have := shortfallOf_toNat L M H
  exact ⟨by omega, ePb, eFd, eLd, by simp only [capDebOf, ePb, eFd, eLd], by omega⟩

theorem waterfallM_unchanged_fields (M : Market) (pb buf capDeb : UInt64) :
    (waterfallM M pb buf capDeb).magic = M.magic ∧
    (waterfallM M pb buf capDeb).status = M.status ∧
    (waterfallM M pb buf capDeb).marketId = M.marketId ∧
    (waterfallM M pb buf capDeb).dex = M.dex ∧
    (waterfallM M pb buf capDeb).markPrice = M.markPrice ∧
    (waterfallM M pb buf capDeb).lastOracleSlot = M.lastOracleSlot ∧
    (waterfallM M pb buf capDeb).imBps = M.imBps ∧
    (waterfallM M pb buf capDeb).mmBps = M.mmBps ∧
    (waterfallM M pb buf capDeb).minMm = M.minMm ∧
    (waterfallM M pb buf capDeb).oiLong = M.oiLong ∧
    (waterfallM M pb buf capDeb).oiShort = M.oiShort ∧
    (waterfallM M pb buf capDeb).rawBasisLong = M.rawBasisLong ∧
    (waterfallM M pb buf capDeb).rawBasisShort = M.rawBasisShort ∧
    (waterfallM M pb buf capDeb).kLong = M.kLong ∧
    (waterfallM M pb buf capDeb).kShort = M.kShort ∧
    (waterfallM M pb buf capDeb).activeLegs = M.activeLegs ∧
    (waterfallM M pb buf capDeb).insuranceAuth = M.insuranceAuth ∧
    (waterfallM M pb buf capDeb).bufferAuth = M.bufferAuth :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem closeWdM_unchanged_fields (M : Market) (side : UInt8) (rawB : UInt64) :
    (closeWdM M side rawB).magic = M.magic ∧
    (closeWdM M side rawB).status = M.status ∧
    (closeWdM M side rawB).marketId = M.marketId ∧
    (closeWdM M side rawB).dex = M.dex ∧
    (closeWdM M side rawB).markPrice = M.markPrice ∧
    (closeWdM M side rawB).lastOracleSlot = M.lastOracleSlot ∧
    (closeWdM M side rawB).imBps = M.imBps ∧
    (closeWdM M side rawB).mmBps = M.mmBps ∧
    (closeWdM M side rawB).minMm = M.minMm ∧
    (closeWdM M side rawB).kLong = M.kLong ∧
    (closeWdM M side rawB).kShort = M.kShort ∧
    (closeWdM M side rawB).activeLegs = M.activeLegs ∧
    (closeWdM M side rawB).totalPosPnl = M.totalPosPnl ∧
    (closeWdM M side rawB).realizedPool = M.realizedPool ∧
    (closeWdM M side rawB).insurance = M.insurance ∧
    (closeWdM M side rawB).insFronted = M.insFronted ∧
    (closeWdM M side rawB).buffer = M.buffer ∧
    (closeWdM M side rawB).insuranceAuth = M.insuranceAuth ∧
    (closeWdM M side rawB).bufferAuth = M.bufferAuth := by
  unfold closeWdM
  split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem losingClearedM_rawBasis_lt {M : Market} {L : Leg} {H : PortfolioHeader}
    (hrPos : 0 < L.rawBasis.toNat)
    (hrFit : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    (if L.side = SIDE_LONG then (losingClearedM M L H).rawBasisLong
      else (losingClearedM M L H).rawBasisShort).toNat <
    (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat := by
  have wf := waterfallM_unchanged_fields M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)
  unfold losingClearedM closeWdM
  by_cases hs : L.side = SIDE_LONG
  all_goals
    simp only [hs, ↓reduceIte, wf.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.1] at hrFit ⊢
    rw [u64_sub_toNat hrFit]
    omega

theorem wdOiRed_le (oi r rawB : UInt64) (hr : rawB.toNat ≤ r.toNat) :
    (wdOiRed oi r rawB).toNat ≤ oi.toNat := by
  unfold wdOiRed
  split
  · exact Nat.zero_le _
  split
  · exact Nat.le_refl _
  have hb : rawB.toNat * oi.toNat / r.toNat ≤ oi.toNat := Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi.toNat hr)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb oi.toNat_lt)]
  exact hb

theorem wdOiRed_pos {oi r rawB : UInt64} (hoi : 0 < oi.toNat) (hrPos : 0 < r.toNat) (hr : rawB.toNat ≤ r.toNat)
    (hstr : rawB = r ∨ r.toNat ≤ rawB.toNat * oi.toNat) :
    0 < (wdOiRed oi r rawB).toNat := by
  unfold wdOiRed
  split
  · rcases ‹_› with rfl | rfl
    · exact absurd hoi (by decide)
    · exact absurd hrPos (by decide)
  split
  · exact hoi
  have hb : rawB.toNat * oi.toNat / r.toNat ≤ oi.toNat := Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi.toNat hr)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb oi.toNat_lt)]
  exact (Nat.le_div_iff_mul_le hrPos).mpr (by simpa using hstr.resolve_left ‹_›)

theorem wdOiRed_eq_self_of_raw_eq {oi r : UInt64} (hrPos : 0 < r.toNat) :
    oi - wdOiRed oi r r = 0 := by
  unfold wdOiRed
  by_cases hoi : oi = 0
  · simp [hoi]
  simp [hoi, show r ≠ 0 from fun e => Nat.ne_of_gt hrPos (congrArg UInt64.toNat e)]

theorem losingClearedM_oi_lt {M : Market} {L : Leg} {H : PortfolioHeader}
    (hoi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat)
    (hrPos : 0 < L.rawBasis.toNat)
    (hrFit : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hstr : L.rawBasis = (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) ∨
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat ≤
        L.rawBasis.toNat * (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat) :
    (if L.side = SIDE_LONG then (losingClearedM M L H).oiLong
      else (losingClearedM M L H).oiShort).toNat <
    (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat := by
  have wf := waterfallM_unchanged_fields M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)
  unfold losingClearedM closeWdM
  by_cases hs : L.side = SIDE_LONG
  all_goals
    simp only [hs, ↓reduceIte, wf.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.1,
      wf.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.1] at hoi hrFit hstr ⊢
    have hpos := wdOiRed_pos hoi (Nat.lt_of_lt_of_le hrPos hrFit) hrFit hstr
    rw [u64_sub_toNat (wdOiRed_le _ _ L.rawBasis hrFit)]
    omega
end Percolator.Verify.AbstractWindDownLosingLeg
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingLeg."
