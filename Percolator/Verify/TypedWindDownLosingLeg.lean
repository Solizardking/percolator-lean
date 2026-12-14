/-
  Percolator.Verify.TypedWindDownLosingLeg -- Issue #102:
  Constructive `RefreshLeg` (`optFlag = 0` & `optFlag = 2` `probeBankrupt` sibling sequences),
  constructive `ClearDeadLeg` (`Op 13`) for losing / bankrupt-marked legs (`sf > 0`, `OI > 0`),
  inductive OI-to-zero drain over mixed winning/solvent and losing/bankrupt legs,
  and end-to-end composition with `TypedWindDownComplete` (`ResolveMarket` -> `ClaimResolved`)
  and `TypedOutageExit` (`WithdrawCollateral`).
-/
import Percolator.Verify.TypedWindDownComplete
import Percolator.Verify.TypedWindDownMulti
import Percolator.Verify.TypedGeneralLiveness
import Percolator.Verify.TypedMultiMarketOutageExit
import Percolator.Verify.TypedLiquidationExists
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedWindDownLosingLeg

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedMultiMarketOutageExit TypedLiqForwardHelpers Percolator.Core.Kernels.Specs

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

private theorem minU_le_left_toNat (a b : UInt64) : (minU a b).toNat ≤ a.toNat := by
  rw [minU_toNat]
  exact Nat.min_le_left _ _

private theorem minU_le_right_toNat (a b : UInt64) : (minU a b).toNat ≤ b.toNat := by
  rw [minU_toNat]
  exact Nat.min_le_right _ _

private theorem sub_minU_le_left (a b : UInt64) : (a - minU a b).toNat ≤ a.toNat := by
  rw [u64_sub_toNat (minU_le_left_toNat a b)]
  exact Nat.sub_le _ _

private theorem sub_minU_toNat (a b : UInt64) : (a - minU a b).toNat = a.toNat - b.toNat := by
  rw [u64_sub_toNat (minU_le_left_toNat a b), minU_toNat]
  omega

private theorem shortfallOf_toNat (L : Leg) (M : Market) (H : PortfolioHeader) :
    (shortfallOf L M H).toNat = (lossOf L M).toNat - L.posPnl.toNat - H.capital.toNat - L.lockedMm.toNat := by
  dsimp only [shortfallOf]
  rw [sub_minU_toNat, sub_minU_toNat, sub_minU_toNat]

private theorem u64_ofNat_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem u64_ofNat_pos {n : Nat} (hpos : 0 < n) (h : n < 2 ^ 64) : UInt64.ofNat n > 0 :=
  UInt64.lt_iff_toNat_lt.mpr (by
    rw [UInt64.toNat_zero, u64_ofNat_toNat_of_lt h]
    exact hpos)

private theorem u64_ofNat_sub_eq {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    UInt64.ofNat a - UInt64.ofNat b = UInt64.ofNat (a - b) := by
  have hb : b < 2 ^ 64 := Nat.lt_of_le_of_lt hle ha
  apply UInt64.toNat_inj.mp
  rw [u64_sub_toNat (by
      rw [u64_ofNat_toNat_of_lt hb, u64_ofNat_toNat_of_lt ha]
      exact hle),
    u64_ofNat_toNat_of_lt ha, u64_ofNat_toNat_of_lt hb, u64_ofNat_toNat_of_lt (by omega)]

private theorem u64_pos_iff_toNat_pos (x : UInt64) : x > 0 ↔ 0 < x.toNat := by
  change 0 < x ↔ 0 < x.toNat
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_zero]

private theorem u64_add_bound {a b c d : UInt64} (h1 : b.toNat ≤ c.toNat) (h2 : a.toNat + c.toNat + d.toNat < 2 ^ 64)
    {e : UInt64} (h3 : e.toNat ≤ d.toNat) : (a + b).toNat + e.toNat < 2 ^ 64 := by
  have := u64_add_toNat (x := a) (y := b) (by omega)
  omega

theorem shortfall_pos_of_lt {L : Leg} {M : Market} {H : PortfolioHeader}
    (hlt : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < (lossOf L M).toNat) :
    0 < (shortfallOf L M H).toNat ∧
    minU (lossOf L M) L.posPnl = L.posPnl ∧
    minU (lossOf L M - L.posPnl) H.capital = H.capital ∧
    minU ((lossOf L M - L.posPnl) - H.capital) L.lockedMm = L.lockedMm ∧
    capDebOf L M H = H.capital + L.lockedMm ∧
    (shortfallOf L M H).toNat = (lossOf L M).toNat - (L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat) := by
  have ePb : minU (lossOf L M) L.posPnl = L.posPnl := minU_eq_right_of_le (by omega)
  have h1 := u64_sub_toNat (x := lossOf L M) (y := L.posPnl) (by omega)
  have eFd : minU (lossOf L M - L.posPnl) H.capital = H.capital := minU_eq_right_of_le (by omega)
  have h2 := u64_sub_toNat (x := lossOf L M - L.posPnl) (y := H.capital) (by omega)
  have eLd : minU ((lossOf L M - L.posPnl) - H.capital) L.lockedMm = L.lockedMm := minU_eq_right_of_le (by omega)
  have hsfNat := shortfallOf_toNat L M H
  exact ⟨by omega, ePb, eFd, eLd, by
    dsimp only [capDebOf]
    rw [ePb, eFd, eLd], by omega⟩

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
  · simp only [hs, ↓reduceIte, wf.2.2.2.2.2.2.2.2.2.2.2.1] at hrFit ⊢
    rw [u64_sub_toNat hrFit]
    omega
  · simp only [hs, ↓reduceIte, wf.2.2.2.2.2.2.2.2.2.2.2.2.1] at hrFit ⊢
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
  · rename_i h
    rcases h with rfl | rfl
    · exact absurd hoi (by decide)
    · exact absurd hrPos (by decide)
  split
  · exact hoi
  rename_i _ h2
  have hMul := hstr.resolve_left h2
  have hb : rawB.toNat * oi.toNat / r.toNat ≤ oi.toNat := Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi.toNat hr)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb oi.toNat_lt)]
  exact (Nat.le_div_iff_mul_le hrPos).mpr (by simpa using hMul)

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
  · simp only [hs, ↓reduceIte, wf.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.1] at hoi hrFit hstr ⊢
    have hle := wdOiRed_le M.oiLong M.rawBasisLong L.rawBasis hrFit
    have hpos := wdOiRed_pos hoi (Nat.lt_of_lt_of_le hrPos hrFit) hrFit hstr
    rw [u64_sub_toNat hle]
    omega
  · simp only [hs, ↓reduceIte, wf.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.1] at hoi hrFit hstr ⊢
    have hle := wdOiRed_le M.oiShort M.rawBasisShort L.rawBasis hrFit
    have hpos := wdOiRed_pos hoi (Nat.lt_of_lt_of_le hrPos hrFit) hrFit hstr
    rw [u64_sub_toNat hle]
    omega

theorem closeWdM_oi_zero_of_raw_zero {M : Market} {side : UInt8} {rawB : UInt64}
    (hrPos : 0 < rawB.toNat) (hrFit : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hz : (if side = SIDE_LONG then (closeWdM M side rawB).rawBasisLong
      else (closeWdM M side rawB).rawBasisShort) = 0) :
    (if side = SIDE_LONG then (closeWdM M side rawB).oiLong else (closeWdM M side rawB).oiShort) = 0 := by
  unfold closeWdM at hz ⊢
  by_cases hs : side = SIDE_LONG
  all_goals
    simp only [hs, ↓reduceIte] at hrFit hz ⊢
    have heq : rawB = (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) := by
      simp only [hs, ↓reduceIte]
      exact UInt64.toNat_inj.mp (by
        have := congrArg UInt64.toNat hz
        rw [u64_sub_toNat hrFit, UInt64.toNat_zero] at this
        omega)
    simp only [hs, ↓reduceIte] at heq
    subst heq
    exact wdOiRed_eq_self_of_raw_eq hrPos

private theorem losingClearedM_oi_zero_of_raw_zero {M : Market} {L : Leg} {H : PortfolioHeader}
    (hrPos : 0 < L.rawBasis.toNat)
    (hrFit : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hz : (if L.side = SIDE_LONG then (losingClearedM M L H).rawBasisLong
      else (losingClearedM M L H).rawBasisShort) = 0) :
    (if L.side = SIDE_LONG then (losingClearedM M L H).oiLong else (losingClearedM M L H).oiShort) = 0 := by
  have wf := waterfallM_unchanged_fields M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)
  have hrFitWf : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then
      (waterfallM M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)).rawBasisLong
    else (waterfallM M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)).rawBasisShort).toNat := by
    rw [wf.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact hrFit
  unfold losingClearedM at hz ⊢
  dsimp only at hz ⊢
  have hz' : (if L.side = SIDE_LONG then (closeWdM (waterfallM M (minU (lossOf L M) L.posPnl)
        (bufChargeOf L M H) (capDebOf L M H)) L.side L.rawBasis).rawBasisLong
      else (closeWdM (waterfallM M (minU (lossOf L M) L.posPnl)
        (bufChargeOf L M H) (capDebOf L M H)) L.side L.rawBasis).rawBasisShort) = 0 := by
    by_cases hs : L.side = SIDE_LONG
    all_goals simpa only [hs, ↓reduceIte] using hz
  have hZ := closeWdM_oi_zero_of_raw_zero hrPos hrFitWf hz'
  by_cases hs : L.side = SIDE_LONG
  all_goals simpa only [hs, ↓reduceIte] using hZ

private theorem losingClearedM_unchanged_fields (M : Market) (L : Leg) (H : PortfolioHeader) :
    (losingClearedM M L H).magic = M.magic ∧
    (losingClearedM M L H).dex = M.dex ∧
    (losingClearedM M L H).status = M.status := by
  have wf := waterfallM_unchanged_fields M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)
  have cw := closeWdM_unchanged_fields (waterfallM M (minU (lossOf L M) L.posPnl)
    (bufChargeOf L M H) (capDebOf L M H)) L.side L.rawBasis
  unfold losingClearedM
  dsimp only
  exact ⟨cw.1.trans wf.1, cw.2.2.2.1.trans wf.2.2.2.1, cw.2.1.trans wf.2.1⟩

private theorem waterfallM_effNat_eq (L : Leg) (M : Market) (pb buf capDeb : UInt64) :
    effNat L (waterfallM M pb buf capDeb) = effNat L M := by
  have wf := waterfallM_unchanged_fields M pb buf capDeb
  unfold effNat
  rw [wf.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.1]

private theorem waterfallM_kSideOf_eq (L : Leg) (M : Market) (pb buf capDeb : UInt64) :
    kSideOf L (waterfallM M pb buf capDeb) = kSideOf L M := by
  have wf := waterfallM_unchanged_fields M pb buf capDeb
  unfold TypedGeneralLiveness.kSideOf
  rw [wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]

private theorem waterfallM_newMargin_eq (L : Leg) (M : Market) (pb buf capDeb : UInt64) :
    newMarginNat L (waterfallM M pb buf capDeb) (waterfallM M pb buf capDeb).mmBps = newMarginNat L M M.mmBps := by
  have wf := waterfallM_unchanged_fields M pb buf capDeb
  unfold newMarginNat marginAdlFloorNat adlDustNat marginReqNat
  rw [waterfallM_effNat_eq, wf.2.2.2.2.1, wf.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.1,
    wf.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.1]

theorem creditedD_bucketSum {D : Dex} {M : Market} {amt : UInt64}
    (hTIns : D.totalInsurance.toNat + (minU amt M.insFronted).toNat < 2 ^ 64)
    (hTRes : D.totalResidual.toNat + (amt - minU amt M.insFronted).toNat < 2 ^ 64) :
    let D' := creditedD D M amt
    D'.totalInsurance.toNat + D'.totalResidual.toNat =
      D.totalInsurance.toNat + D.totalResidual.toNat + amt.toNat ∧
    D'.totalCapital = D.totalCapital ∧ D'.totalBuffer = D.totalBuffer ∧
    D'.totalRewards = D.totalRewards ∧ D'.vaultBalance = D.vaultBalance := by
  dsimp only [creditedD]
  have hm := minU_le_left_toNat amt M.insFronted
  rw [u64_add_toNat hTIns, u64_add_toNat hTRes, u64_sub_toNat hm]
  exact ⟨by omega, rfl, rfl, rfl, rfl⟩

/-! ### 2. Kernel Building Blocks (Waterfall, Margin Sync, Trailing Market Lookup, Freshness Loop) -/

private theorem ctx_sub_M {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (off v : UInt64) (proj : Market → UInt64) {M' : Market} (hfit : off.toNat + 8 ≤ Market.size.toNat)
    (hmem : ⟨off, 8⟩ ∈ Market.fieldSpans) (hv : v.toNat ≤ (proj M).toNat)
    (hAfter : ∀ r s', LeanSVM.subU64At m off v Err.arithmeticOverflow s = .ok r s' →
      Market.read s' m = M' ∧ StructMemWrites m [⟨off, 8⟩] s s')
    (hproj : s.readU64 (m + off) = proj (Market.read s m) := by rfl) :
    ∃ r s', LeanSVM.subU64At m off v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D M' H L := by
  have hv' : v.toNat ≤ (s.readU64 (m + off)).toNat := (hproj.trans (congrArg proj c.rm)).symm ▸ hv
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m) (off := off) (delta := v) (s := s) hv'
  obtain ⟨rd, w⟩ := hAfter r s' hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wM f hfit hmem rd w⟩

private theorem ctx_add_M {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (off v : UInt64) (proj : Market → UInt64) {M' : Market} (hfit : off.toNat + 8 ≤ Market.size.toNat)
    (hmem : ⟨off, 8⟩ ∈ Market.fieldSpans) (hv : (proj M).toNat + v.toNat < 2 ^ 64)
    (hAfter : ∀ r s', addU64AtErr m off v Err.arithmeticOverflow s = .ok r s' →
      Market.read s' m = M' ∧ StructMemWrites m [⟨off, 8⟩] s s')
    (hproj : s.readU64 (m + off) = proj (Market.read s m) := by rfl) :
    ∃ r s', addU64AtErr m off v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D M' H L := by
  have hv' : (s.readU64 (m + off)).toNat + v.toNat < 2 ^ 64 := (hproj.trans (congrArg proj c.rm)).symm ▸ hv
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m) (off := off) (delta := v) (s := s) hv'
  obtain ⟨rd, w⟩ := hAfter r s' hk
  exact ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wM f hfit hmem rd w⟩

private theorem ctx_sub_D {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (off v : UInt64) (proj : Dex → UInt64) {D' : Dex} (hfit : off.toNat + 8 ≤ Dex.size.toNat)
    (hmem : ⟨off, 8⟩ ∈ Dex.fieldSpans) (hv : v.toNat ≤ (proj D).toNat)
    (hAfter : ∀ r s', LeanSVM.subU64At d off v Err.arithmeticOverflow s = .ok r s' →
      Dex.read s' d = D' ∧ StructMemWrites d [⟨off, 8⟩] s s')
    (hproj : s.readU64 (d + off) = proj (Dex.read s d) := by rfl) :
    ∃ r s', LeanSVM.subU64At d off v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D' M H L := by
  have hv' : v.toNat ≤ (s.readU64 (d + off)).toNat := (hproj.trans (congrArg proj c.rd)).symm ▸ hv
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d) (off := off) (delta := v) (s := s) hv'
  obtain ⟨rd, w⟩ := hAfter r s' hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wD f hfit hmem rd w⟩

private theorem ctx_add_D {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (off v : UInt64) (proj : Dex → UInt64) {D' : Dex} (hfit : off.toNat + 8 ≤ Dex.size.toNat)
    (hmem : ⟨off, 8⟩ ∈ Dex.fieldSpans) (hv : (proj D).toNat + v.toNat < 2 ^ 64)
    (hAfter : ∀ r s', addU64AtErr d off v Err.arithmeticOverflow s = .ok r s' →
      Dex.read s' d = D' ∧ StructMemWrites d [⟨off, 8⟩] s s')
    (hproj : s.readU64 (d + off) = proj (Dex.read s d) := by rfl) :
    ∃ r s', addU64AtErr d off v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D' M H L := by
  have hv' : (s.readU64 (d + off)).toNat + v.toNat < 2 ^ 64 := (hproj.trans (congrArg proj c.rd)).symm ▸ hv
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d) (off := off) (delta := v) (s := s) hv'
  obtain ⟨rd, w⟩ := hAfter r s' hk
  exact ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wD f hfit hmem rd w⟩

private theorem ctx_set_M {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (act : SolanaM Unit) {fsp : FieldSpan} {M' : Market} (hfit : fsp.off.toNat + fsp.size.toNat ≤ Market.size.toNat)
    (hmem : fsp ∈ Market.fieldSpans) {s' : SvmState} (hact : act s = .ok () s') (hsp : s'.stackSp = s.stackSp)
    (hAfter : Market.read s' m = M' ∧ StructMemWrites m [fsp] s s') :
    ∃ s', act s = .ok () s' ∧ s'.stackSp = s.stackSp ∧ Ctx s0 s' d m p lp D M' H L :=
  ⟨s', hact, hsp, c.wM f hfit hmem hAfter.1 hAfter.2⟩

private theorem if_unit_bind_step {α : Type} {c : Prop} [Decidable c] {m : SolanaM Unit}
    {k : SolanaM α} {s s1 s2 : SvmState} {r : α}
    (hm : (if c then m else pure ()) s = .ok () s1) (hk : k s1 = .ok r s2) :
    (if c then m >>= fun () => k else k) s = .ok r s2 := by
  simpa only [pure_bind] using HandlerStepAuto.step_if_bind (bind_step hm hk)

private theorem if_unit_bind_step_ign {α β : Type} {c : Prop} [Decidable c] {a : SolanaM α}
    {k : SolanaM β} {s s1 s2 : SvmState} {r : β}
    (hm : (if c then a >>= fun _ => pure () else pure ()) s = .ok () s1) (hk : k s1 = .ok r s2) :
    (if c then a >>= fun _ => k else k) s = .ok r s2 := by
  have h0 : ((if c then a >>= fun _ => pure () else pure ()) >>= fun () => k) s = .ok r s2 := bind_step hm hk
  simpa only [pure_bind, bind_assoc] using HandlerStepAuto.step_if_bind h0

private theorem if_unit_bind_step_seq {α β : Type} {c : Prop} [Decidable c] {a : SolanaM α}
    {b : α → SolanaM Unit} {k : SolanaM β} {s s1 s2 : SvmState} {r : β}
    (hm : (if c then a >>= b else pure ()) s = .ok () s1) (hk : k s1 = .ok r s2) :
    (if c then a >>= fun x => b x >>= fun () => k else k) s = .ok r s2 := by
  simpa only [pure_bind, bind_assoc] using HandlerStepAuto.step_if_bind (bind_step hm hk)

private theorem if_unit_bind_step_seq_ign {α β γ : Type} {c : Prop} [Decidable c] {a : SolanaM α}
    {b : α → SolanaM β} {k : SolanaM γ} {s s1 s2 : SvmState} {r : γ}
    (hm : (if c then a >>= fun x => b x >>= fun _ => pure () else pure ()) s = .ok () s1)
    (hk : k s1 = .ok r s2) :
    (if c then a >>= fun x => b x >>= fun _ => k else k) s = .ok r s2 := by
  have h0 : ((if c then a >>= fun x => b x >>= fun _ => pure () else pure ()) >>= fun () => k) s = .ok r s2 :=
    bind_step hm hk
  simpa only [pure_bind, bind_assoc] using HandlerStepAuto.step_if_bind h0

theorem creditMarketFromLoser_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (capDeb : UInt64)
    (hIns : M.insurance.toNat + (minU capDeb M.insFronted).toNat < 2 ^ 64)
    (hTIns : D.totalInsurance.toNat + (minU capDeb M.insFronted).toNat < 2 ^ 64)
    (hPool : M.realizedPool.toNat + (capDeb - minU capDeb M.insFronted).toNat < 2 ^ 64)
    (hRes : D.totalResidual.toNat + (capDeb - minU capDeb M.insFronted).toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.creditMarketFromLoser d m capDeb s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp (creditedD D M capDeb) (creditedM M capDeb) H L := by
  let repay := minU capDeb M.insFronted
  let toR := capDeb - repay
  obtain ⟨s1, h1, sp1, c1⟩ : ∃ s1, (if repay > 0 then (do
        let _ ← Market.sub_insFronted m repay
        let _ ← Market.add_insurance m repay
        let _ ← Dex.add_totalInsurance d repay
        Market.set_cumRepaid m ((← Market.get_cumRepaid m) + repay)) else pure ()) s = .ok () s1 ∧
      s1.stackSp = s.stackSp ∧ Ctx s0 s1 d m p lp
        { D with totalInsurance := D.totalInsurance + repay }
        { M with insFronted := M.insFronted - repay, insurance := M.insurance + repay,
                 cumRepaid := M.cumRepaid + repay } H L := by
    by_cases hp : repay > 0
    · rw [ite_eq_left hp]
      obtain ⟨_, sA, hA, spA, cA⟩ := ctx_sub_M f c Market.insFrontedOff repay Market.insFronted (by decide)
        (by decide) (minU_le_right_toNat capDeb M.insFronted) fun _ _ hk =>
          let ⟨rd, _, _, _, w⟩ := Market.read_after_sub_insFronted _ _ _ _ _ _ f.vm hk
          ⟨c.rm ▸ rd, w⟩
      obtain ⟨_, sB, hB, spB, cB⟩ := ctx_add_M f cA Market.insuranceOff repay Market.insurance (by decide)
        (by decide) hIns fun _ _ hk =>
          let ⟨rd, _, _, _, w⟩ := Market.read_after_add_insurance _ _ _ _ _ f.vm hk
          ⟨cA.rm ▸ rd, w⟩
      obtain ⟨_, sC, hC, spC, cC⟩ := ctx_add_D f cB Dex.totalInsuranceOff repay Dex.totalInsurance (by decide)
        (by decide) hTIns fun _ _ hk =>
          let ⟨rd, _, _, _, w⟩ := Dex.read_after_add_totalInsurance _ _ _ _ _ f.vd hk
          ⟨cB.rd ▸ rd, w⟩
      obtain ⟨rdD, wD⟩ := Market.read_after_set_cumRepaid m (M.cumRepaid + repay) sC _ f.vm rfl
      obtain ⟨sD, hD, spD, cD⟩ := ctx_set_M f cC (Market.set_cumRepaid m (M.cumRepaid + repay))
        (by decide) (by decide) rfl rfl ⟨cC.rm ▸ rdD, wD⟩
      exact ⟨sD, bind_step hA (bind_step hB (bind_step hC (bind_step (fieldRun Market.cumRepaid cC.rm) hD))),
        spD.trans (spC.trans (spB.trans spA)), cD⟩
    · rw [ite_eq_right hp]
      have hz := u64_eq_zero_of_not_pos hp
      exact ⟨s, rfl, rfl, c.cc (by simp [hz]) (by
        cases M
        simp [hz]) rfl rfl⟩
  obtain ⟨s2, h2, sp2, c2⟩ : ∃ s2, (if toR > 0 then (do
        let _ ← Market.add_realizedPool m toR
        let _ ← Dex.add_totalResidual d toR
        pure ()) else pure ()) s1 = .ok () s2 ∧
      s2.stackSp = s1.stackSp ∧ Ctx s0 s2 d m p lp (creditedD D M capDeb) (creditedM M capDeb) H L := by
    by_cases hq : toR > 0
    · rw [ite_eq_left hq]
      obtain ⟨_, sA, hA, spA, cA⟩ := ctx_add_M f c1 Market.realizedPoolOff toR Market.realizedPool (by decide)
        (by decide) hPool fun _ _ hk =>
          let ⟨rd, _, _, _, w⟩ := Market.read_after_add_realizedPool _ _ _ _ _ f.vm hk
          ⟨c1.rm ▸ rd, w⟩
      obtain ⟨_, sB, hB, spB, cB⟩ := ctx_add_D f cA Dex.totalResidualOff toR Dex.totalResidual (by decide)
        (by decide) hRes fun _ _ hk =>
          let ⟨rd, _, _, _, w⟩ := Dex.read_after_add_totalResidual _ _ _ _ _ f.vd hk
          ⟨cA.rd ▸ rd, w⟩
      exact ⟨sB, bind_step hA (bind_step hB rfl), spB.trans spA, cB⟩
    · rw [ite_eq_right hq]
      have hz := u64_eq_zero_of_not_pos hq
      exact ⟨s1, rfl, rfl, c1.cc (by simp [creditedD, hz, repay, toR]) (by simp [creditedM, hz, repay, toR]) rfl rfl⟩
  refine ⟨s2, ?_, sp2.trans sp1, c2⟩
  unfold Core.Kernels.creditMarketFromLoser
  refine bind_step (fieldRun Market.insFronted c.rm) ?_
  dsimp only
  have h12 := if_unit_bind_step h1 h2
  simp only [bind_assoc, repay, toR, minU] at h12
  exact h12

theorem writeOffShortfall_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (sf : UInt64)
    (allowBankrupt : Bool) (hab : sf ≠ 0 → allowBankrupt = true)
    (hTBuf : (minU sf M.buffer).toNat ≤ D.totalBuffer.toNat)
    (hIns : M.insurance.toNat + (minU (minU sf M.buffer) M.insFronted).toNat < 2 ^ 64)
    (hTIns : D.totalInsurance.toNat + (minU (minU sf M.buffer) M.insFronted).toNat < 2 ^ 64)
    (hPool : M.realizedPool.toNat + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted).toNat < 2 ^ 64)
    (hRes : D.totalResidual.toNat + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted).toNat < 2 ^ 64) :
    let bufCharge := minU sf M.buffer
    let M1 := { M with buffer := M.buffer - bufCharge, cumBadDebtPaid := M.cumBadDebtPaid + bufCharge }
    let D1 := { D with totalBuffer := D.totalBuffer - bufCharge }
    ∃ s', Core.Kernels.writeOffShortfall d m sf allowBankrupt s = .ok sf s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp (creditedD D1 M1 bufCharge) (creditedM M1 bufCharge) H L := by
  by_cases hsf : sf = 0
  · subst hsf
    simp only [minU_zero_left, UInt64.sub_zero, UInt64.add_zero]
    exact ⟨s, by simp [Core.Kernels.writeOffShortfall], rfl,
      c.cc (by
        cases D
        simp [creditedD, minU_zero_left]) (by
        cases M
        simp [creditedM, minU_zero_left]) rfl rfl⟩
  have habT := hab hsf
  subst habT
  let bufCharge := minU sf M.buffer
  have hPre (t : SvmState) (k : (if bufCharge > 0 then (do
        let _ ← Market.sub_buffer m bufCharge
        let _ ← Dex.sub_totalBuffer d bufCharge
        Market.set_cumBadDebtPaid m ((← Market.get_cumBadDebtPaid m) + bufCharge)
        Core.Kernels.creditMarketFromLoser d m bufCharge) else pure ()) s = .ok () t) :
      Core.Kernels.writeOffShortfall d m sf true s = .ok sf t := by
    unfold Core.Kernels.writeOffShortfall
    rw [ite_eq_right (by simpa using hsf), ite_eq_right (by decide)]
    refine bind_step (fieldRun Market.buffer c.rm) ?_
    dsimp only
    simpa only [bind_assoc, bufCharge, minU] using if_unit_bind_step k (rfl : (pure sf : SolanaM UInt64) t = .ok sf t)
  by_cases hc : bufCharge > 0
  · obtain ⟨_, s1, h1, sp1, c1⟩ := ctx_sub_M f c Market.bufferOff bufCharge Market.buffer (by decide)
      (by decide) (minU_le_right_toNat sf M.buffer) fun _ _ hk =>
        let ⟨rd, _, _, _, w⟩ := Market.read_after_sub_buffer _ _ _ _ _ _ f.vm hk
        ⟨c.rm ▸ rd, w⟩
    obtain ⟨_, s2, h2, sp2, c2⟩ := ctx_sub_D f c1 Dex.totalBufferOff bufCharge Dex.totalBuffer (by decide)
      (by decide) hTBuf fun _ _ hk =>
        let ⟨rd, _, _, _, w⟩ := Dex.read_after_sub_totalBuffer _ _ _ _ _ _ f.vd hk
        ⟨c1.rd ▸ rd, w⟩
    obtain ⟨rd3, w3⟩ := Market.read_after_set_cumBadDebtPaid m (M.cumBadDebtPaid + bufCharge) s2 _ f.vm rfl
    obtain ⟨s3, h3, sp3, c3⟩ := ctx_set_M f c2 (Market.set_cumBadDebtPaid m (M.cumBadDebtPaid + bufCharge))
      (by decide) (by decide) rfl rfl ⟨c2.rm ▸ rd3, w3⟩
    obtain ⟨s4, h4, sp4, c4⟩ := creditMarketFromLoser_exists f c3 bufCharge hIns hTIns hPool hRes
    exact ⟨s4, hPre s4 (by
      rw [ite_eq_left hc]
      exact bind_step h1 (bind_step h2 (bind_step (fieldRun Market.cumBadDebtPaid c2.rm) (bind_step h3 h4)))),
      sp4.trans (sp3.trans (sp2.trans sp1)), c4⟩
  · have eBuf0 : minU sf M.buffer = 0 := u64_eq_zero_of_not_pos hc
    exact ⟨s, hPre s (by
      rw [ite_eq_right hc]
      rfl), rfl, c.cc (by simp only [eBuf0, UInt64.sub_zero, creditedD, minU_zero_left, UInt64.add_zero])
      (by simp only [eBuf0, UInt64.sub_zero, UInt64.add_zero, creditedM, minU_zero_left]) rfl rfl⟩

/-- Constructive `settleFirewallLoss` matching the exact waterfall (`waterfallD`, `waterfallM`). -/
theorem settleFirewallLoss_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (loss : UInt64) (allowBankrupt : Bool)
    (hab : ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
      minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm ≠ 0 →
      allowBankrupt = true)
    (hPbLe : (minU loss L.posPnl).toNat ≤ M.totalPosPnl.toNat)
    (hLdLe : (minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
      L.lockedMm).toNat ≤ H.totalLockedMm.toNat)
    (_hCapDebFit : (minU (loss - minU loss L.posPnl) H.capital).toNat +
      (minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
        L.lockedMm).toNat < 2 ^ 64)
    (hCapDebLe : (minU (loss - minU loss L.posPnl) H.capital +
      minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
        L.lockedMm).toNat ≤ D.totalCapital.toNat)
    (hTBuf : (minU (((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
      minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm)
        M.buffer).toNat ≤ D.totalBuffer.toNat)
    (hIns : M.insurance.toNat +
      (minU (((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm)
          M.buffer).toNat +
      (minU (loss - minU loss L.posPnl) H.capital +
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
          L.lockedMm).toNat < 2 ^ 64)
    (hTIns : D.totalInsurance.toNat +
      (minU (((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm)
          M.buffer).toNat +
      (minU (loss - minU loss L.posPnl) H.capital +
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
          L.lockedMm).toNat < 2 ^ 64)
    (hPool : M.realizedPool.toNat +
      (minU (((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm)
          M.buffer).toNat +
      (minU (loss - minU loss L.posPnl) H.capital +
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
          L.lockedMm).toNat < 2 ^ 64)
    (hRes : D.totalResidual.toNat +
      (minU (((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm)
          M.buffer).toNat +
      (minU (loss - minU loss L.posPnl) H.capital +
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
          L.lockedMm).toNat < 2 ^ 64) :
    let pb := minU loss L.posPnl
    let fd := minU (loss - pb) H.capital
    let ld := minU ((loss - pb) - fd) L.lockedMm
    let sf := ((loss - pb) - fd) - ld
    let buf := minU sf M.buffer
    let capDeb := fd + ld
    ∃ s', Core.Kernels.settleFirewallLoss d m p lp L.posPnl loss allowBankrupt s =
        .ok (L.posPnl - pb, sf) s' ∧
      s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp (waterfallD D M pb buf capDeb) (waterfallM M pb buf capDeb)
        { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
        { L with lockedMm := L.lockedMm - ld } := by
  let pb := minU loss L.posPnl
  let fd := minU (loss - pb) H.capital
  let ld := minU ((loss - pb) - fd) L.lockedMm
  let sf := ((loss - pb) - fd) - ld
  let buf := minU sf M.buffer
  let capDeb := fd + ld
  have hBuf1 := minU_le_left_toNat buf M.insFronted
  have hBuf2 := sub_minU_le_left buf M.insFronted
  obtain ⟨s1, h1, sp1, c1⟩ : ∃ s1, (if pb > 0 then (do
        let _ ← Market.sub_totalPosPnl m pb
        pure ()) else pure ()) s =
      .ok () s1 ∧ s1.stackSp = s.stackSp ∧
      Ctx s0 s1 d m p lp D { M with totalPosPnl := M.totalPosPnl - pb } H L := by
    by_cases hp : pb > 0
    · rw [ite_eq_left hp]
      obtain ⟨_, sA, hA, spA, cA⟩ := ctx_sub_M f c Market.totalPosPnlOff pb Market.totalPosPnl (by decide)
        (by decide) hPbLe fun _ _ hk =>
          let ⟨rd, _, _, _, w⟩ := Market.read_after_sub_totalPosPnl _ _ _ _ _ _ f.vm hk
          ⟨c.rm ▸ rd, w⟩
      exact ⟨sA, bind_step hA rfl, spA, cA⟩
    · rw [ite_eq_right hp]
      exact ⟨s, rfl, rfl, c.cc rfl (by simp [u64_eq_zero_of_not_pos hp]) rfl rfl⟩
  obtain ⟨s2, h2, sp2, c2⟩ : ∃ s2, (if fd > 0 then PortfolioHeader.set_capital p (H.capital - fd) else pure ()) s1 =
      .ok () s2 ∧ s2.stackSp = s1.stackSp ∧
      Ctx s0 s2 d m p lp D { M with totalPosPnl := M.totalPosPnl - pb } { H with capital := H.capital - fd } L := by
    by_cases hp : fd > 0
    · rw [ite_eq_left hp]
      exact ctx_set_PortfolioHeader_capital f c1 (H.capital - fd)
    · rw [ite_eq_right hp]
      exact ⟨s1, rfl, rfl, c1.cc rfl rfl (by simp [u64_eq_zero_of_not_pos hp]) rfl⟩
  obtain ⟨s3, h3, sp3, c3⟩ : ∃ s3, (if ld > 0 then (do
        Leg.set_lockedMm lp (L.lockedMm - ld)
        let _ ← PortfolioHeader.sub_totalLockedMm p ld
        pure ()) else pure ()) s2 = .ok () s3 ∧
      s3.stackSp = s2.stackSp ∧
      Ctx s0 s3 d m p lp D { M with totalPosPnl := M.totalPosPnl - pb }
        { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
        { L with lockedMm := L.lockedMm - ld } := by
    by_cases hp : ld > 0
    · rw [ite_eq_left hp]
      obtain ⟨sA, hA, spA, cA⟩ := ctx_set_Leg_lockedMm f c2 (L.lockedMm - ld)
      obtain ⟨_, sB, hB, spB, cB⟩ := ctx_sub_PortfolioHeader_totalLockedMm f cA ld hLdLe
      exact ⟨sB, bind_step hA (bind_step hB rfl), spB.trans spA, cB⟩
    · rw [ite_eq_right hp]
      have hz := u64_eq_zero_of_not_pos hp
      exact ⟨s2, rfl, rfl, c2.cc rfl rfl (by simp [hz]) (by simp [hz])⟩
  change M.insurance.toNat + buf.toNat + capDeb.toNat < 2 ^ 64 at hIns
  change D.totalInsurance.toNat + buf.toNat + capDeb.toNat < 2 ^ 64 at hTIns
  change M.realizedPool.toNat + buf.toNat + capDeb.toNat < 2 ^ 64 at hPool
  change D.totalResidual.toNat + buf.toNat + capDeb.toNat < 2 ^ 64 at hRes
  obtain ⟨s4, h4, sp4, c4⟩ := writeOffShortfall_exists f c3 sf allowBankrupt hab hTBuf
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hBuf1 M.insurance.toNat) (by omega))
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hBuf1 D.totalInsurance.toNat) (by omega))
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hBuf2 M.realizedPool.toNat) (by omega))
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hBuf2 D.totalResidual.toNat) (by omega))
  let M2 := creditedM { M with totalPosPnl := M.totalPosPnl - pb, buffer := M.buffer - buf,
                               cumBadDebtPaid := M.cumBadDebtPaid + buf } buf
  obtain ⟨s5, h5, sp5, c5⟩ : ∃ s5, (if capDeb > 0 then (do
        let _ ← Dex.sub_totalCapital d capDeb
        Core.Kernels.creditMarketFromLoser d m capDeb) else pure ()) s4 = .ok () s5 ∧
      s5.stackSp = s4.stackSp ∧
      Ctx s0 s5 d m p lp (waterfallD D M pb buf capDeb) (waterfallM M pb buf capDeb)
        { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
        { L with lockedMm := L.lockedMm - ld } := by
    by_cases hp : capDeb > 0
    · rw [ite_eq_left hp]
      obtain ⟨_, sA, hA, spA, cA⟩ := ctx_sub_D f c4 Dex.totalCapitalOff capDeb Dex.totalCapital (by decide)
        (by decide) hCapDebLe fun _ _ hk =>
          let ⟨rd, _, _, _, w⟩ := Dex.read_after_sub_totalCapital _ _ _ _ _ _ f.vd hk
          ⟨c4.rd ▸ rd, w⟩
      obtain ⟨sB, hB, spB, cB⟩ := creditMarketFromLoser_exists f cA capDeb
        (u64_add_bound hBuf1 hIns (minU_le_left_toNat capDeb M2.insFronted))
        (u64_add_bound hBuf1 hTIns (minU_le_left_toNat capDeb M2.insFronted))
        (u64_add_bound hBuf2 hPool (sub_minU_le_left capDeb M2.insFronted))
        (u64_add_bound hBuf2 hRes (sub_minU_le_left capDeb M2.insFronted))
      exact ⟨sB, bind_step hA hB, spB.trans spA, cB⟩
    · rw [ite_eq_right hp]
      have eCap0 := u64_eq_zero_of_not_pos hp
      exact ⟨s4, rfl, rfl, c4.cc
        (by
          simp only [waterfallD, creditedD, eCap0, UInt64.sub_zero, minU_zero_left, UInt64.add_zero]
          cases D
          rfl)
        (by
          simp only [waterfallM, creditedM, eCap0, minU_zero_left, UInt64.sub_zero, UInt64.add_zero]
          cases M
          rfl) rfl rfl⟩
  refine ⟨s5, ?_, sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))), c5⟩
  unfold Core.Kernels.settleFirewallLoss
  dsimp only
  exact if_unit_bind_step_ign h1 (bind_step (fieldRun PortfolioHeader.capital c1.rh)
    (if_unit_bind_step h2 (bind_step (fieldRun Leg.lockedMm c2.rl)
      (if_unit_bind_step_seq_ign h3 (bind_step h4 (if_unit_bind_step_seq h5 rfl))))))

/-! ### 3. General `syncLegMargins` and `settleAndRefreshLeg` Existence -/

/-- Portfolio header after `syncLegMargins` refreshes leg `L` to margins `nM`/`nI`. -/
def syncH (H : PortfolioHeader) (L : Leg) (nM nI : UInt64) : PortfolioHeader :=
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
           capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
           totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }

/-- Leg after `syncLegMargins` refreshes it to margins `nM`/`nI` at `curSlot`. -/
def syncL (L : Leg) (los : UInt64) (H : PortfolioHeader) (curSlot nM nI : UInt64) : Leg :=
  { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
           postOracle := (if (los == curSlot) = true then 1 else 0)
           lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 }

private theorem effQtyCeil_exists_clean (rawB oi raw : UInt64) {s : SvmState} (hSp : StackRoom s 8) :
    ∃ r t, Core.Kernels.effQtyCeil rawB oi raw s = .ok r t ∧ StackStep s t 8 ∧ MemStackOr s t (fun _ => False) := by
  unfold Core.Kernels.effQtyCeil
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  rename_i hge
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)))
  obtain ⟨q, t, run, -, -, step, mem, -⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s
    (by simpa using ‹¬ (raw == 0) = true›) (Nat.lt_of_le_of_lt le rawB.toNat_lt) hSp
  exact ⟨q, t, run, step, memStackOr_false_of_stack mem⟩

private theorem cmaf_exists_clean (eff oi raw mark bps floor : UInt64) {s : SvmState} (hSp : StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h3 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, Core.Kernels.computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t ∧
      StackStep s t 16 ∧ MemStackOr s t (fun _ => False) := by
  unfold Core.Kernels.computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp [he], StackStep.refl _ _, MemStackOr.refl _ _⟩
  rw [ite_eq_right he]
  obtain ⟨q1, s1, r1, hq1, -, hs1, hm1, -⟩ := mulDiv64Ceil_succeeds_full eff mark POS_SCALE s (by decide) h1
    (hSp.mono (by omega))
  have hne : eff.toNat ≠ 0 := fun e => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
  have hmr : marginReqNat eff.toNat mark.toNat bps.toNat = (q1.toNat * bps.toNat + 10000 - 1) / 10000 := by
    rw [marginReqNat, ite_eq_right hne, hq1]
    rfl
  have h2' : (q1.toNat * bps.toNat + 10000 - 1) / 10000 < 2 ^ 64 := hmr ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h3
  obtain ⟨q2, s2, r2, -, -, hs2, hm2, -⟩ := mulDiv64Ceil_succeeds_full q1 bps BPS_DEN s1 (by decide) h2'
    (StackStep.room_after (need := 8) (k := 8) hSp hs1)
  have hReq : Core.Kernels.computeMarginReq eff mark bps s = .ok q2 s2 := by
    rw [Core.Kernels.computeMarginReq, ite_eq_right he]
    exact bind_step r1 r2
  have hq2 := (computeMarginReq_spec hSp hReq).1
  refine ⟨_, s2, bind_step hReq (bind_step (checkedAdd64_succeeds _ _ s2 (by
    rwa [adlDustMargin_toNat, hq2])) rfl), (hs1.trans hs2).mono (by omega),
    (memStackOr_false_of_stack hm1).trans_same (memStackOr_false_of_stack hm2)⟩

private theorem openMargins_clean {L : Leg} {M : Market} {s : SvmState} (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) (room : StackRoom s 40)
    (notional : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (mm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (im : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64) :
    ∃ eff a nM b nI t,
      Core.Kernels.effQtyCeil L.rawBasis (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) s = .ok eff a ∧
      Core.Kernels.computeMarginWithAdlFloor eff (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.mmBps M.minMm a = .ok nM b ∧
      Core.Kernels.computeMarginWithAdlFloor eff (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.imBps M.minMm b = .ok nI t ∧
      StackStep s t 40 ∧ MemStackOr s t (fun _ => False) ∧
      (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (nM < M.minMm)) = true
        then M.minMm else nM).toNat = newMarginNat L M M.mmBps ∧
      (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (nI < M.minMm)) = true
        then M.minMm else nI).toNat = newMarginNat L M M.imBps := by
  let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨eff, a, run, stA, memA⟩ := effQtyCeil_exists_clean L.rawBasis oi raw (room.mono (by omega))
  obtain ⟨eq, _⟩ := effQtyCeil_spec (room.mono (by omega)) run
  have value : eff.toNat = effNat L M := by simp [eq, effNat, hs, UInt64.pos_iff_ne_zero.mp hr, oi, raw]
  have roomA := StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) stA
  obtain ⟨nM, b, runM, stB, memB⟩ := cmaf_exists_clean eff oi raw M.markPrice M.mmBps M.minMm roomA
    (value ▸ notional) (value ▸ mm)
  obtain ⟨mVal, _⟩ := computeMarginWithAdlFloor_spec roomA runM
  have roomB := StackStep.room_after (need := 16) (k := 24) room (stA.trans stB)
  obtain ⟨nI, t, runI, stC, memC⟩ := cmaf_exists_clean eff oi raw M.markPrice M.imBps M.minMm roomB
    (value ▸ notional) (value ▸ im)
  obtain ⟨iVal, _⟩ := computeMarginWithAdlFloor_spec roomB runI
  exact ⟨eff, a, nM, b, nI, t, run, runM, runI, ((stA.trans stB).trans stC).mono (by omega),
    (memA.trans_same memB).trans_same memC, newMargin_toNat value mVal rfl, newMargin_toNat value iVal rfl⟩

private theorem sync_write_cache {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (curSlot tM tI nM nI : UInt64) :
    ∃ s', s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D M { H with totalMm := tM, totalIm := tI }
        { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 } ∧
      ∀ {α : Type} (k : SolanaM α) (r : α) (t : SvmState), k s' = .ok r t →
        (PortfolioHeader.set_totalMm p tM >>= fun () =>
         PortfolioHeader.set_totalIm p tI >>= fun () =>
         Leg.set_cachedMm lp nM >>= fun () =>
         Leg.set_cachedIm lp nI >>= fun () =>
         Leg.set_lastRefreshSlot lp curSlot >>= fun () =>
         Leg.set_bankruptMark lp 0 >>= fun () =>
         Market.get_lastOracleSlot m >>= fun mktOracle =>
         Leg.set_postOracle lp (if (mktOracle == curSlot) = true then 1 else 0) >>= fun () => k) s = .ok r t := by
  obtain ⟨_, hM1, sp1, c1⟩ := ctx_set_PortfolioHeader_totalMm f c tM
  obtain ⟨_, hI1, sp2, c2⟩ := ctx_set_PortfolioHeader_totalIm f c1 tI
  obtain ⟨_, hCM, sp3, c3⟩ := ctx_set_Leg_cachedMm f c2 nM
  obtain ⟨_, hCI, sp4, c4⟩ := ctx_set_Leg_cachedIm f c3 nI
  obtain ⟨_, hLR, sp5, c5⟩ := ctx_set_Leg_lastRefreshSlot f c4 curSlot
  obtain ⟨_, hBM, sp6, c6⟩ := ctx_set_Leg_bankruptMark f c5 0
  obtain ⟨sPO, hPO, sp7, c7⟩ := ctx_set_Leg_postOracle f c6
    (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
  exact ⟨sPO, sp7.trans (sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))))), c7,
    fun _ _ _ hk => bind_step hM1 (bind_step hI1 (bind_step hCM (bind_step hCI (bind_step hLR (bind_step hBM
      (bind_step (fieldRun Market.lastOracleSlot c6.rm) (bind_step hPO hk)))))))⟩

private theorem lift_step {α : Type} {f g : SolanaM α} {s s' : SvmState}
    (h : ∀ r t, f s' = .ok r t → g s = .ok r t)
    (hx : ∃ r t, f s' = .ok r t ∧ True) : ∃ r t, g s = .ok r t ∧ True :=
  let ⟨r, t, h1, h2⟩ := hx
  ⟨r, t, h r t h1, h2⟩

theorem syncLegMargins_act_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hF : SyncFits L M H) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M (syncH H L nM nI)
        (syncL L M.lastOracleSlot H curSlot nM nI) ∧
      StackStep s s' 40 ∧ LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  obtain ⟨hE1, _, hDm, _, hDi, hMm, hIm, hlock, hcap⟩ := hF
  have f := pf.leg hi
  obtain ⟨eff, sA, n0, sB, n1, sC, hEffRun, hCm1, hCm2, _, _, mm, im⟩ :=
    openMargins_clean hs hr hSp hE1 hDm hDi
  have hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr
  have stA := (effQtyCeil_spec (hSp.mono (by omega)) hEffRun).2
  have roomA := StackStep.room_after (need := 16) (k := 8) (hSp.mono (by omega)) stA.1
  have stB := (computeMarginWithAdlFloor_spec roomA hCm1).2
  have stB2 := (computeMarginWithAdlFloor_spec (StackStep.room_after (need := 16) (k := 24) hSp (stA.1.trans stB.1))
    hCm2).2
  have runBody : ∃ (b : Unit) (t : SvmState), Core.Kernels.syncLegMargins m p i curSlot s = .ok b t ∧ True := by
    unfold Core.Kernels.syncLegMargins
    refine bind_totP _ (fieldRun Leg.cachedMm c.rl) (bind_totP _ (fieldRun Leg.cachedIm c.rl)
      (bind_totP _ (fieldRun Leg.side c.rl) (bind_totP _ (fieldRun Leg.rawBasis c.rl)
        (bind_totP _ (load_sideSel s m L.side Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort
          (congrArg Market.oiLong c.rm) (congrArg Market.oiShort c.rm))
          (bind_totP _ (load_sideSel s m L.side Market.rawBasisLongOff Market.rawBasisShortOff
            M.rawBasisLong M.rawBasisShort (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm))
            (bind_totP eff ((congrFun (ite_eq_left hact) s).trans hEffRun) ?_))))))
    have cA := c.stackOnly f stA.2.1
    refine bind_totP _ (fieldRun Market.markPrice cA.rm) (bind_totP _ (fieldRun Market.minMm cA.rm)
      (bind_totP _ (fieldRun Market.mmBps cA.rm) (bind_totP n0 hCm1 ?_)))
    have cB := cA.stackOnly f stB.2.1
    refine bind_totP _ (fieldRun Market.imBps cB.rm) (bind_totP n1 hCm2 ?_)
    have cC := cB.stackOnly f stB2.2.1
    refine bind_totP _ (fieldRun PortfolioHeader.totalMm cC.rh)
      (bind_totP _ (fieldRun PortfolioHeader.totalIm cC.rh) ?_)
    generalize (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true
      then M.minMm else n0) = nM at mm ⊢
    generalize (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n1 < M.minMm)) = true
      then M.minMm else n1) = nI at im ⊢
    refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega))
      (bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_)
    obtain ⟨sPO, _, cPO, hW⟩ := sync_write_cache f cC curSlot _ _ nM nI
    refine lift_step (hW _) ?_
    refine bind_totP _ (fieldRun Leg.lockedMm cPO.rl) ?_
    by_cases hA : L.lockedMm > nM
    · rw [ite_eq_left hA]
      have hsub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hA)
      obtain ⟨_, hLk, _, cLk⟩ := ctx_set_Leg_lockedMm f cPO nM
      obtain ⟨r1, _, h9, _, c9⟩ := ctx_sub_PortfolioHeader_totalLockedMm f cLk (L.lockedMm - nM) (by
        dsimp only
        omega)
      obtain ⟨r2, s10, h10, _, _⟩ := ctx_add_PortfolioHeader_capital f c9 (L.lockedMm - nM) (by
        dsimp only
        omega)
      exact bind_totP () hLk (bind_totP r1 h9 (bind_totP r2 h10 ⟨(), s10, rfl, trivial⟩))
    · rw [ite_eq_right hA]
      by_cases hB : nM > L.lockedMm
      · rw [ite_eq_left hB]
        refine bind_totP _ (fieldRun PortfolioHeader.capital cPO.rh) ?_
        generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
        have htu : tu.toNat ≤ H.capital.toNat := hTU ▸ minU_le_right_toNat (nM - L.lockedMm) H.capital
        by_cases hT : tu > 0
        · rw [ite_eq_left hT]
          obtain ⟨_, hCp, _, cCp⟩ := ctx_set_PortfolioHeader_capital f cPO (H.capital - tu)
          obtain ⟨r1, _, h9, _, c9⟩ := ctx_add_PortfolioHeader_totalLockedMm f cCp tu (by
            dsimp only
            omega)
          obtain ⟨s10, h10, _, _⟩ := ctx_set_Leg_lockedMm f c9 (L.lockedMm + tu)
          exact bind_totP () hCp (bind_totP r1 h9 ⟨(), s10, h10, trivial⟩)
        · rw [ite_eq_right hT]
          exact ⟨(), _, rfl, trivial⟩
      · rw [ite_eq_right hB]
        exact ⟨(), _, rfl, trivial⟩
  obtain ⟨_, t, run, _⟩ := runBody
  obtain ⟨nM, nI, vM, vI, ct, hLF, _⟩ := syncLegMargins_spec pf hi curSlot s t c.rd c.rm c.rh c.rl hSp run
  exact ⟨t, nM, nI, run, vM, vI, c.trans ct,
    Percolator.Verify.TypedKernelInvPfl.syncLegMargins_stack pf hi curSlot s t hSp run, hLF⟩

/-! ### 4. Losing / Non-Losing `settleAndRefreshLeg`, Mixed-Leg `checkAllLegsFreshLoop`, and `closeWd` -/

theorem realizeWinner_winddown_clean (d m p : Ptr) (pp : UInt64) (s : SvmState) {M : Market}
    (hM : Market.read s m = M) (hSt : M.status = STATUS_WINDDOWN) :
    Core.Kernels.realizeWinnerPnl d m p pp s = .ok pp s := by
  by_cases hp : pp = 0
  · subst pp
    rfl
  have different : (s.readU8 (m + Market.statusOff) != STATUS_ACTIVE) = true := by
    have h1 : (Market.read s m).status = STATUS_WINDDOWN := hM.symm ▸ hSt
    exact bne_iff_ne.mpr (fun e => by cases h1.symm.trans e)
  unfold Core.Kernels.realizeWinnerPnl
  rw [ite_eq_right (by simpa using hp)]
  refine bind_step rfl (bind_step rfl (bind_step rfl ?_))
  rw [ite_eq_left different]
  rfl

private theorem margin_congr_losing (L : Leg) (M : Market) (kS pp' lk pb buf capDeb bps : UInt64) :
    newMarginNat { { { L with entryK := kS } with posPnl := pp' } with lockedMm := lk }
      (waterfallM M pb buf capDeb) bps = newMarginNat L M bps := rfl

private theorem mulDiv64Sat_ok_clean (a b d : UInt64) (s : SvmState) (hd : d ≠ 0) (hSp : StackRoom s 8) :
    ∃ q s', Core.Kernels.mulDiv64Sat a b d s = .ok q s' ∧ StackStep s s' 8 ∧ MemStackOr s s' (fun _ => False) := by
  unfold Core.Kernels.mulDiv64Sat
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  obtain ⟨q, t, run, _, _, step, mem, -⟩ := mulDiv64_succeeds_full a b d s hd
    (mulHi_lt (UInt64.not_le.mp ‹_›)) hSp
  exact ⟨q, t, run, step, memStackOr_false_of_stack mem⟩

private theorem StackStep.of_sp_eq_left {a b c : SvmState} {k : Nat}
    (h : b.stackSp = a.stackSp) (st : StackStep b c k) : StackStep a c k :=
  ⟨h ▸ st.1, h ▸ st.2⟩

private theorem finK_win_tail {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot kS pp sf : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : StackRoom s 40)
    (hSt : M.status = STATUS_WINDDOWN) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hF : SyncFits L M H) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      finK d m p i curSlot kS pp sf s = .ok sf s' ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M (syncH H L nM nI)
        (syncL { { L with entryK := kS } with posPnl := pp } M.lastOracleSlot H curSlot nM nI) ∧
      StackStep s s' 40 ∧ LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  obtain ⟨s1, hE, sp1, c1⟩ := ctx_set_Leg_entryK f c kS
  have hRw := realizeWinner_winddown_clean d m p pp s1 c1.rm hSt
  obtain ⟨s2, hP, sp2, c2⟩ := ctx_set_Leg_posPnl f c1 pp
  have hSp2 : StackRoom s2 40 := hSp.of_sp_eq (sp2.trans sp1)
  have hF2 : SyncFits { { L with entryK := kS } with posPnl := pp } M H := hF
  obtain ⟨s', nM, nI, hSync, hnM, hnI, cFin, stSync, hLF⟩ :=
    syncLegMargins_act_exists pf hi curSlot c2 hSp2 hs hr hF2
  exact ⟨s', nM, nI, by
    unfold finK tailK
    exact bind_step hE (bind_step hRw (bind_step hP (bind_step hSync rfl))),
    hnM, hnI, cFin, StackStep.of_sp_eq_left (sp2.trans sp1) stSync, hLF⟩

private theorem settle_open_prefix {d m p : Ptr} {i curSlot r : UInt64} {allowBankrupt : Bool}
    {s0 s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hBody : (if kSideOf L M > L.entryK then do
        let rawGain ← Core.Kernels.mulDiv64Sat L.rawBasis (kSideOf L M - L.entryK) (POS_SCALE * K_SCALE)
        let posPnl ← Core.Kernels.creditSatGain m L.posPnl rawGain
        finK d m p i curSlot (kSideOf L M) posPnl 0
      else if L.entryK > kSideOf L M then do
        let loss ← Core.Kernels.mulDiv64CeilSat L.rawBasis (L.entryK - kSideOf L M) (POS_SCALE * K_SCALE)
        let (pp', sf') ← Core.Kernels.settleFirewallLoss d m p (Core.Kernels.legPtrAt p i)
          L.posPnl loss allowBankrupt
        if sf' > 0 then
          if (← Market.get_status m) == STATUS_ACTIVE && (← Market.get_buffer m) == 0 then
            Market.set_status m STATUS_WINDDOWN
        finK d m p i curSlot (kSideOf L M) pp' sf'
      else finK d m p i curSlot (kSideOf L M) L.posPnl 0) s = .ok r s') :
    Core.Kernels.settleAndRefreshLeg d m p i curSlot allowBankrupt s = .ok r s' := by
  have hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr
  unfold Core.Kernels.settleAndRefreshLeg
  refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
    (bind_step (fieldRun Leg.posPnl c.rl) ?_))
  rw [ite_eq_left hact]
  refine bind_step (load_sideSel s m L.side Market.kLongOff Market.kShortOff M.kLong M.kShort
    (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)) (bind_step (fieldRun Leg.entryK c.rl) ?_)
  exact hBody

/-- `settleAndRefreshLeg` on a losing open leg (`kSideOf L M < L.entryK`) in `STATUS_WINDDOWN`. -/
theorem settle_losing_win_run {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) (allowBankrupt : Bool) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : StackRoom s 48)
    (hSt : M.status = STATUS_WINDDOWN) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hLt : kSideOf L M < L.entryK)
    (hab : shortfallOf L M H ≠ 0 → allowBankrupt = true)
    (hPbLe : (minU (lossOf L M) L.posPnl).toNat ≤ M.totalPosPnl.toNat)
    (hLdLe : (minU ((lossOf L M - minU (lossOf L M) L.posPnl) -
      minU (lossOf L M - minU (lossOf L M) L.posPnl) H.capital) L.lockedMm).toNat ≤ H.totalLockedMm.toNat)
    (hCapDebLe : (capDebOf L M H).toNat ≤ D.totalCapital.toNat)
    (hTBuf : (bufChargeOf L M H).toNat ≤ D.totalBuffer.toNat)
    (hIns : M.insurance.toNat + (bufChargeOf L M H).toNat + (capDebOf L M H).toNat < 2 ^ 64)
    (hTIns : D.totalInsurance.toNat + (bufChargeOf L M H).toNat + (capDebOf L M H).toNat < 2 ^ 64)
    (hPool : M.realizedPool.toNat + (bufChargeOf L M H).toNat + (capDebOf L M H).toNat < 2 ^ 64)
    (hRes : D.totalResidual.toNat + (bufChargeOf L M H).toNat + (capDebOf L M H).toNat < 2 ^ 64)
    (hE1 : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hQm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64)
    (hDm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hQi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64)
    (hDi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat +
      newMarginNat L M M.mmBps < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat +
      newMarginNat L M M.imBps < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    let loss := lossOf L M
    let pb := minU loss L.posPnl
    let fd := minU (loss - pb) H.capital
    let ld := minU ((loss - pb) - fd) L.lockedMm
    let sf := shortfallOf L M H
    let buf := bufChargeOf L M H
    let capDeb := capDebOf L M H
    let D1 := waterfallD D M pb buf capDeb
    let M1 := waterfallM M pb buf capDeb
    let H1 := { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
    let L1 := { { { L with entryK := kSideOf L M } with posPnl := L.posPnl - pb } with
      lockedMm := L.lockedMm - ld }
    ∃ (s' : SvmState) (nM nI : UInt64),
      Core.Kernels.settleAndRefreshLeg d m p i curSlot allowBankrupt s = .ok sf s' ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D1 M1 (syncH H1 L1 nM nI)
        (syncL L1 M.lastOracleSlot H1 curSlot nM nI) ∧
      StackStep s s' 48 ∧ LockFacts L1.lockedMm nM H1.capital H1.totalLockedMm := by
  have f := pf.leg hi
  obtain ⟨lossV, sA, hCeil, hLossNat, hLossMem⟩ := ceil_sat_run (a := L.rawBasis)
    (b := L.entryK - kSideOf L M) (d := POS_SCALE * K_SCALE) (by decide) (hSp.mono (by omega))
  have hLossStep := (mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hCeil).2
  have hLossEq : lossV = lossOf L M := (UInt64.ofNat_toNat (x := lossV)).symm.trans (congrArg UInt64.ofNat hLossNat)
  let pb := minU lossV L.posPnl
  let fd := minU (lossV - pb) H.capital
  let ld := minU ((lossV - pb) - fd) L.lockedMm
  let sf := ((lossV - pb) - fd) - ld
  let buf := minU sf M.buffer
  let capDeb := fd + ld
  have hSfEq : sf = shortfallOf L M H := by simp only [sf, fd, ld, pb, hLossEq, shortfallOf]
  have hBufEq : buf = bufChargeOf L M H := by simp only [buf, bufChargeOf, hSfEq]
  have hCapEq : capDeb = capDebOf L M H := by simp only [capDeb, fd, ld, pb, hLossEq, capDebOf]
  have hFdLe : fd.toNat ≤ H.capital.toNat := minU_le_right_toNat (lossV - pb) H.capital
  have hLdLeL : ld.toNat ≤ L.lockedMm.toNat := minU_le_right_toNat ((lossV - pb) - fd) L.lockedMm
  have hLdLe' : ld.toNat ≤ H.totalLockedMm.toNat := by simpa only [ld, fd, pb, hLossEq] using hLdLe
  have hCapDebFit : fd.toNat + ld.toNat < 2 ^ 64 := by omega
  have hab' : sf ≠ 0 → allowBankrupt = true := hSfEq ▸ hab
  rw [← hCapEq] at hCapDebLe hIns hTIns hPool hRes
  rw [← hBufEq] at hTBuf hIns hTIns hPool hRes
  obtain ⟨sB, hSfl, spB, cB⟩ := settleFirewallLoss_exists f (c.stackOnly f hLossMem) lossV allowBankrupt hab'
    (by simpa only [pb, hLossEq] using hPbLe) hLdLe' hCapDebFit hCapDebLe hTBuf hIns hTIns hPool hRes
  let Mwf := waterfallM M pb buf capDeb
  let H1 := { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
  have wf := waterfallM_unchanged_fields M pb buf capDeb
  have cB' : Ctx s0 sB d m p (Core.Kernels.legPtrAt p i) (waterfallD D M pb buf capDeb) Mwf H1
      { L with lockedMm := L.lockedMm - ld } := cB.cc rfl rfl rfl rfl
  obtain ⟨s', nM, nI, hTail, hnM, hnI, cFin, stTail, hLF⟩ :=
    finK_win_tail pf hi curSlot (kSideOf L M) (L.posPnl - pb) sf cB'
      ((StackStep.room_after (need := 40) (k := 8) (hSp.mono (by omega)) hLossStep.1).of_sp_eq spB)
      (wf.2.1.trans hSt) hs hr ⟨hE1, hQm, hDm, hQi, hDi, hMm, hIm,
        by dsimp only [H1]
           rw [u64_sub_toNat hLdLeL, u64_sub_toNat hLdLe']
           omega,
        by dsimp only [H1]
           rw [u64_sub_toNat hFdLe, u64_sub_toNat hLdLe']
           omega⟩
  refine ⟨s', nM, nI, hSfEq ▸ settle_open_prefix c hs hr ?_, hnM.trans (margin_congr_losing ..),
    hnI.trans (margin_congr_losing ..), cFin.cc (by simp only [pb, hLossEq, hBufEq, hCapEq])
      (by simp only [Mwf, pb, hLossEq, hBufEq, hCapEq]) (by simp only [syncH, H1, pb, fd, ld, hLossEq])
      (by
        unfold syncL
        rw [wf.2.2.2.2.2.1]
        simp only [H1, pb, fd, ld, hLossEq]),
    (hLossStep.1.trans (StackStep.of_sp_eq_left spB stTail)).mono (by omega),
    by simpa only [H1, pb, fd, ld, hLossEq] using hLF⟩
  rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt hLt)), ite_eq_left hLt]
  refine bind_step hCeil (bind_step hSfl ?_)
  dsimp only
  by_cases hsfPos : sf > 0
  · rw [ite_eq_left hsfPos]
    refine bind_step (fieldRun Market.status cB.rm) ?_
    rw [beq_false_of_ne (by
      rw [wf.2.1.trans hSt]
      decide)]
    exact hTail
  · rw [ite_eq_right hsfPos]
    exact hTail

/-- `settleAndRefreshLeg` on a non-losing open leg (`L.entryK ≤ kSideOf L M`) in `STATUS_WINDDOWN`. -/
theorem settle_nonlosing_win_run {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) (allowBankrupt : Bool) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : StackRoom s 48)
    (hSt : M.status = STATUS_WINDDOWN) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : L.entryK ≤ kSideOf L M) (hF : SyncFits L M H) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      Core.Kernels.settleAndRefreshLeg d m p i curSlot allowBankrupt s = .ok 0 s' ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D { M with totalPosPnl := M.totalPosPnl + winGain L M }
        (syncH H L nM nI)
        (syncL { { L with entryK := kSideOf L M } with posPnl := L.posPnl + winGain L M }
          M.lastOracleSlot H curSlot nM nI) ∧
      StackStep s s' 48 ∧ LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  by_cases hg : kSideOf L M > L.entryK
  · obtain ⟨rg, sA, hrg, stA, memA⟩ := mulDiv64Sat_ok_clean L.rawBasis (kSideOf L M - L.entryK)
      (POS_SCALE * K_SCALE) s (by decide) (hSp.mono (by omega))
    obtain ⟨hrgv, _⟩ := mulDiv64Sat_spec (by decide) (hSp.mono (by omega)) hrg
    have cA := c.stackOnly f memA
    obtain ⟨pn, sB, hcs⟩ : ∃ r t, Core.Kernels.creditSatGain m L.posPnl rg sA = .ok r t := ⟨_, _, rfl⟩
    obtain ⟨rfl, spB, -, cB⟩ := creditSatGain_spec f _ _ _ _ _ cA.rd cA.rm cA.rh cA.rl hcs
    have hwin : winGain L M = Core.Kernels.satAddGain rg L.posPnl M.totalPosPnl := by
      rw [winGain, ite_eq_left hg, winRawGain, ← hrgv, UInt64.ofNat_toNat]
    have cAB := (cA.trans cB).cc rfl (by rw [← hwin]) rfl rfl
    have hSpB := (StackStep.room_after (need := 40) (k := 8) (hSp.mono (by omega)) stA).of_sp_eq spB
    obtain ⟨s', nM, nI, hTail, hnM, hnI, cFin, stTail, hLF⟩ :=
      finK_win_tail pf hi curSlot (kSideOf L M) (L.posPnl + winGain L M) 0 cAB hSpB hSt hs hr hF
    refine ⟨s', nM, nI, settle_open_prefix c hs hr ?_, hnM, hnI, cFin,
      (stA.trans (StackStep.of_sp_eq_left spB stTail)).mono (by omega), hLF⟩
    rw [ite_eq_left hg]
    exact bind_step hrg (bind_step (hwin ▸ hcs) hTail)
  · have hw0 : winGain L M = 0 := by rw [winGain, ite_eq_right hg]
    obtain ⟨s', nM, nI, hTail, hnM, hnI, cFin, stTail, hLF⟩ :=
      finK_win_tail pf hi curSlot (kSideOf L M) L.posPnl 0 c (hSp.mono (by omega)) hSt hs hr hF
    refine ⟨s', nM, nI, settle_open_prefix c hs hr ?_, hnM, hnI,
      by rw [hw0, UInt64.add_zero, UInt64.add_zero]
         exact cFin, stTail.mono (by omega), hLF⟩
    rw [ite_eq_right hg, ite_eq_right (UInt64.not_lt.mpr hk)]
    exact hTail

private theorem verifyLegFresh_prefix (pflData lp mkt progId curSlot : UInt64) {s s' : SvmState}
    {L : Leg} {M : Market} (hL : Leg.read s lp = L) (hM : Market.read s (AccountView.dataPtr mkt) = M)
    (hOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId)
    (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size) (hMagic : M.magic = MAGIC_MARKET)
    (hBody : (let mData := AccountView.dataPtr mkt
      let kSide := kSideOf L M
      if (L.bankruptMark == 0 || false) = true then do
        SolanaM.require (L.bankruptMark == 0) PErr.insufficientMargin
        SolanaM.require (L.entryK == kSide) PErr.stalePortfolioLeg
        let lastOrac ← Market.get_lastOracleSlot mData
        SolanaM.require (lastOrac != curSlot || (← Leg.get_postOracle lp) == 1) PErr.stalePortfolioLeg
        let rawB ← Leg.get_rawBasis lp
        let isLong := L.side == SIDE_LONG
        let oiSide ← loadU64 mData (if isLong then Market.oiLongOff else Market.oiShortOff)
        let rawSide ← loadU64 mData (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
        let markP ← Market.get_markPrice mData
        let mmBps ← Market.get_mmBps mData
        let minMm ← Market.get_minMm mData
        let _ ← Market.get_imBps mData
        let effRaw ← Core.Kernels.effQtyCeil rawB oiSide rawSide
        let expMm0 ← Core.Kernels.computeMarginWithAdlFloor effRaw oiSide rawSide markP mmBps minMm
        let expMm := if rawB > 0 && expMm0 < minMm then minMm else expMm0
        SolanaM.require ((← Leg.get_cachedMm lp) == expMm) PErr.stalePortfolioLeg
        pure ()
      else do
        SolanaM.require (L.entryK > kSide) PErr.stalePortfolioLeg
        let rawB ← Leg.get_rawBasis lp
        let loss ← Core.Kernels.mulDiv64CeilSat rawB (L.entryK - kSide) (POS_SCALE * K_SCALE)
        let avail1 ← checkedAdd64 (← Leg.get_posPnl lp) (← PortfolioHeader.get_capital pflData)
        let availTot ← checkedAdd64 avail1 (← Leg.get_lockedMm lp)
        SolanaM.require (loss > availTot) PErr.stalePortfolioLeg) s = .ok () s') :
    Core.Kernels.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot false s = .ok () s' := by
  unfold Core.Kernels.verifyLegFreshAgainstMkt
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩)
    (bind_step (rfl : AccountView.dataLen mkt s = .ok (s.readU64 (mkt + ABI.accDataLenOffset)) s)
      (bind_step (guard (beq_iff_eq.mpr hLen)) (bind_step (fieldRun Market.magic hM)
        (bind_step (guard (beq_iff_eq.mpr hMagic)) (bind_step (fieldRun Leg.side hL)
          (bind_step (load_sideSel s (AccountView.dataPtr mkt) L.side Market.kLongOff Market.kShortOff
              M.kLong M.kShort (congrArg Market.kLong hM) (congrArg Market.kShort hM))
            (bind_step (fieldRun Leg.entryK hL) (bind_step (fieldRun Leg.bankruptMark hL) hBody))))))))

/-- `verifyLegFreshAgainstMkt` with `requireLocked = false` succeeds for a solvent/refreshed leg
    (`bk = 0`, `entryK = kSide`, `lastOracleSlot ≠ curSlot ∨ postOracle = 1`, `cachedMm = expMm`),
    even on an arbitrarily stale oracle in `STATUS_WINDDOWN`. -/
theorem verifyLegFreshAgainstMkt_solvent_exists (pflData lp mkt progId curSlot : UInt64)
    {s : SvmState} {L : Leg} {M : Market}
    (hvL : SpanValid lp Leg.size) (hL : Leg.read s lp = L) (hM : Market.read s (AccountView.dataPtr mkt) = M)
    (hOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId)
    (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size) (hMagic : M.magic = MAGIC_MARKET)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hbk : L.bankruptMark = 0)
    (hK : L.entryK = kSideOf L M) (hOrac : M.lastOracleSlot ≠ curSlot ∨ L.postOracle = 1)
    (hCm : L.cachedMm.toNat = newMarginNat L M M.mmBps) (hSp : StackRoom s 24)
    (hE1 : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hDm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot false s = .ok () s' ∧
      StackStep s s' 24 ∧ MemStackOr s s' (fun _ => False) := by
  let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨eff, sA, hEffRun, stA, memA⟩ := effQtyCeil_exists_clean L.rawBasis oi raw (hSp.mono (by omega))
  obtain ⟨eq, _⟩ := effQtyCeil_spec (hSp.mono (by omega)) hEffRun
  have value : eff.toNat = effNat L M := by simp [eq, effNat, hs, UInt64.pos_iff_ne_zero.mp hr, oi, raw]
  have roomA := StackStep.room_after (need := 16) (k := 8) (hSp.mono (by omega)) stA
  obtain ⟨nM, sB, hCmRun, stB, memB⟩ := cmaf_exists_clean eff oi raw M.markPrice M.mmBps M.minMm roomA
    (value ▸ hE1) (value ▸ hDm)
  obtain ⟨mVal, _⟩ := computeMarginWithAdlFloor_spec roomA hCmRun
  have mmNat := newMargin_toNat value mVal rfl
  simp only [bne_iff_ne.mpr hs, Bool.true_and] at mmNat
  have mmOk : (L.cachedMm == if (decide (L.rawBasis > 0) && decide (nM < M.minMm)) = true then M.minMm else nM) =
      true := beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [hCm, ← mmNat]))
  have hLC := (Leg.read_eq_of_memStackOr hvL memB (by simp)).trans
    ((Leg.read_eq_of_memStackOr hvL memA (by simp)).trans hL)
  refine ⟨sB, verifyLegFresh_prefix pflData lp mkt progId curSlot hL hM hOwn hLen hMagic ?_,
    (stA.trans stB).mono (by omega), memA.trans_same memB⟩
  dsimp only
  rw [ite_eq_left (by simp [hbk])]
  have hOrB : ((M.lastOracleSlot != curSlot) || (L.postOracle == 1)) = true :=
    (Bool.or_eq_true _ _).mpr (hOrac.elim (Or.inl ∘ bne_iff_ne.mpr) (Or.inr ∘ beq_iff_eq.mpr))
  exact bind_step (guard (beq_iff_eq.mpr hbk)) (bind_step (guard (beq_iff_eq.mpr hK))
    (bind_step (fieldRun Market.lastOracleSlot hM) (bind_step (fieldRun Leg.postOracle hL)
      (bind_step (guard hOrB) (bind_step (fieldRun Leg.rawBasis hL)
        (bind_step (load_sideSel s (AccountView.dataPtr mkt) L.side Market.oiLongOff Market.oiShortOff
            M.oiLong M.oiShort (congrArg Market.oiLong hM) (congrArg Market.oiShort hM))
          (bind_step (load_sideSel s (AccountView.dataPtr mkt) L.side Market.rawBasisLongOff Market.rawBasisShortOff
              M.rawBasisLong M.rawBasisShort (congrArg Market.rawBasisLong hM) (congrArg Market.rawBasisShort hM))
            (bind_step (fieldRun Market.markPrice hM) (bind_step (fieldRun Market.mmBps hM)
              (bind_step (fieldRun Market.minMm hM) (bind_step (fieldRun Market.imBps hM)
                (bind_step hEffRun (bind_step hCmRun (bind_step (fieldRun Leg.cachedMm hLC)
                  (bind_step (guard mmOk) rfl)))))))))))))))

/-- `verifyLegFreshAgainstMkt` with `requireLocked = false` succeeds for a bankrupt-marked leg
    (`bk ≠ 0`, `entryK > kSide`, `loss > posPnl + capital + lockedMm`). -/
theorem verifyLegFreshAgainstMkt_bankrupt_exists (pflData lp mkt progId curSlot : UInt64)
    {s : SvmState} {L : Leg} {M : Market} {H : PortfolioHeader}
    (hvL : SpanValid lp Leg.size) (hvH : SpanValid pflData PortfolioHeader.size)
    (hL : Leg.read s lp = L) (hM : Market.read s (AccountView.dataPtr mkt) = M)
    (hH : PortfolioHeader.read s pflData = H)
    (hOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId)
    (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size) (hMagic : M.magic = MAGIC_MARKET)
    (hbk : L.bankruptMark ≠ 0) (hLt : kSideOf L M < L.entryK)
    (hAvail : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < (lossOf L M).toNat)
    (hSp : StackRoom s 24) :
    ∃ s', Core.Kernels.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot false s = .ok () s' ∧
      StackStep s s' 24 ∧ MemStackOr s s' (fun _ => False) := by
  obtain ⟨lossV, sA, hCeil, hLossNat, hLossMem⟩ := ceil_sat_run (a := L.rawBasis)
    (b := L.entryK - kSideOf L M) (d := POS_SCALE * K_SCALE) (by decide) (hSp.mono (by omega))
  have hLossStep := (mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hCeil).2
  have hLossEq : lossV = lossOf L M := (UInt64.ofNat_toNat (x := lossV)).symm.trans (congrArg UInt64.ofNat hLossNat)
  have hLA := (Leg.read_eq_of_memStackOr hvL hLossMem (by simp)).trans hL
  have hHA := (PortfolioHeader.read_eq_of_memStackOr hvH hLossMem (by simp)).trans hH
  have hAvailV : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < lossV.toNat := hLossEq ▸ hAvail
  have hFit1 : L.posPnl.toNat + H.capital.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) lossV.toNat_lt
  have hFit2 : (L.posPnl + H.capital).toNat + L.lockedMm.toNat < 2 ^ 64 := by
    rw [u64_add_toNat hFit1]
    exact Nat.lt_of_le_of_lt (by omega) lossV.toNat_lt
  have hGt : L.posPnl + H.capital + L.lockedMm < lossV := UInt64.lt_iff_toNat_lt.mpr (by
    rw [u64_add_toNat hFit2, u64_add_toNat hFit1]
    exact hAvailV)
  refine ⟨sA, verifyLegFresh_prefix pflData lp mkt progId curSlot hL hM hOwn hLen hMagic ?_,
    hLossStep.1.mono (by omega), hLossMem⟩
  dsimp only
  rw [ite_eq_right (by simpa [beq_iff_eq] using hbk)]
  exact bind_step (guard (decide_eq_true hLt)) (bind_step (fieldRun Leg.rawBasis hL) (bind_step hCeil
    (bind_step (fieldRun Leg.posPnl hLA) (bind_step (fieldRun PortfolioHeader.capital hHA)
      (bind_step (checkedAdd64_succeeds _ _ sA hFit1) (bind_step (fieldRun Leg.lockedMm hLA)
        (bind_step (checkedAdd64_succeeds _ _ sA hFit2) (guard (decide_eq_true hGt)))))))))

private theorem slot_hdr_spanValid {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {i : Fin n} (hnd : b.nonDup i = true) :
    SpanValid (b.slotPtr i.val) 88 := by
  have hInfo := b.slot_info hnd
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  exact ⟨Nat.le_trans hSt hInfo.1, Nat.lt_of_le_of_lt (by
    rw [h88]
    omega) hInfo.2.1⟩

private theorem slot_hdr_nonDup_mark {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {s : SvmState} {i : Fin n}
    (hnd : b.nonDup i = true) (hHdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88) :
    s.readU8 (b.slotPtr i.val) = ABI.nonDupMarker := by
  have h0 := (hHdr.readU8 (slot_hdr_spanValid hnd) (off := 0) (by decide)).symm
  rw [u64_add_0] at h0
  exact h0.trans (b.slot_info hnd).2.2.1

theorem nextCursor_of_hdrUnchanged {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {s : SvmState} {i : Fin n}
    (hi : i.val < metas.length) (hnd : b.nonDup i = true) (hHdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88) :
    AccountView.nextCursor (b.slotPtr i.val) s = .ok (b.slotPtr (i.val + 1)) s := by
  have hPre := b.nextCursor_at hi
  have hU64 : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) =
      b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) :=
    (hHdr.readU64 (slot_hdr_spanValid hnd) (by decide)).symm
  unfold AccountView.nextCursor at hPre ⊢
  obtain ⟨w1, s1, hr1, hr1k⟩ := (bind_ok_iff ..).mp hPre
  obtain ⟨hw1, rfl⟩ := (rawLoadU8_ok_iff ..).mp hr1
  subst hw1
  rw [ite_eq_left (beq_iff_eq.mpr (show b.sPre.readU8 (b.slotPtr i.val) = ABI.nonDupMarker from
    (b.slot_info hnd).2.2.1))] at hr1k
  obtain ⟨dlen, s2, hr2, hr2k⟩ := (bind_ok_iff ..).mp hr1k
  obtain ⟨hdlen, rfl⟩ := (rawLoadU64_ok_iff ..).mp hr2
  obtain ⟨hRes, _⟩ := (pure_ok_iff ..).mp hr2k
  refine bind_step ((rawLoadU8_ok_iff ..).mpr ⟨(slot_hdr_nonDup_mark hnd hHdr).symm, rfl⟩) ?_
  rw [ite_eq_left (by decide)]
  exact bind_step ((rawLoadU64_ok_iff ..).mpr ⟨(hU64.trans hdlen.symm).symm, rfl⟩) (by
    rw [hRes]
    rfl)

private theorem findMktInTrailLoop_step {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {s : SvmState}
    (trailing : List Pubkey) (hLen : n = 3 + trailing.length) (hmLen : metas.length = n)
    (hNd : ∀ i : Fin n, b.nonDup i = true)
    (hHdr : ∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hKeys : ∀ r : Fin trailing.length, b.key ⟨3 + r.val, by omega⟩ = trailing[r.val])
    (hTrailNd : trailing.Nodup) (lpKey : Ptr)
    (r : Fin trailing.length) (hMatch : readPubkey s lpKey = trailing[r.val]) :
    ∀ rem k : Nat, k + rem = trailing.length → k ≤ r.val →
      Core.Kernels.findMktInTrailLoop (b.slotPtr (3 + k)) lpKey (UInt64.ofNat rem) s =
        .ok (b.slotPtr (3 + r.val)) s := by
  intro rem
  induction rem with
  | zero =>
    intro k hSum hLe
    omega
  | succ rem' ih =>
    intro k hSum hLe
    have hkLt : k < trailing.length := by omega
    have h64 : 3 + trailing.length < 2 ^ 64 :=
      (by simpa only [TxSlotBundle.specs, txAccSpecs_length, hmLen] using hLen : b.specs.length = _) ▸
        b.validInput.lenLt64
    have hfit1 : rem' + 1 < 2 ^ 64 := by omega
    have hrk : UInt64.ofNat (rem' + 1) > 0 := u64_ofNat_pos (Nat.succ_pos _) hfit1
    have hremSub : UInt64.ofNat (rem' + 1) - 1 = UInt64.ofNat rem' :=
      u64_ofNat_sub_eq (Nat.succ_le_succ (Nat.zero_le _)) hfit1
    let idxFin : Fin n := ⟨3 + k, by omega⟩
    have hKeyAt : readPubkey s (AccountView.keyPtr (b.slotPtr (3 + k))) = trailing[k] :=
      (b.slot_hdr_info_of_unchanged (hNd idxFin) (hHdr idxFin)).1.trans (hKeys ⟨k, hkLt⟩)
    rw [Core.Kernels.findMktInTrailLoop, dite_eq_left hrk]
    refine bind_step ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [ite_eq_left (beq_iff_eq.mpr (slot_hdr_nonDup_mark (hNd idxFin) (hHdr idxFin)))]
    by_cases heq : k = r.val
    · subst heq
      have hPk : pubkeyEq (AccountView.keyPtr (b.slotPtr (3 + r.val))) lpKey s = .ok true s :=
        (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true (hKeyAt.trans hMatch.symm)).symm, rfl⟩
      exact bind_step hPk rfl
    · have hNePk : trailing[k] ≠ trailing[r.val] :=
        (List.pairwise_iff_getElem.mp hTrailNd) k r.val hkLt r.isLt (Nat.lt_of_le_of_ne hLe heq)
      have hPk : pubkeyEq (AccountView.keyPtr (b.slotPtr (3 + k))) lpKey s = .ok false s :=
        (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false fun e => hNePk (hKeyAt.symm.trans (e.trans hMatch))).symm, rfl⟩
      have hNext := nextCursor_of_hdrUnchanged (i := idxFin) (by omega) (hNd idxFin) (hHdr idxFin)
      rw [show (3 + k) + 1 = 3 + (k + 1) from by omega] at hNext
      rw [hremSub]
      exact bind_step hPk (by
        rw [ite_eq_right (by decide)]
        exact bind_step hNext (ih (k + 1) (by omega) (by omega)))

/-- `findMktInTrailLoop` resolves any market key present in `trailing` to its exact slot pointer. -/
theorem findMktInTrailLoop_mem {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {s : SvmState}
    (trailing : List Pubkey) (hLen : n = 3 + trailing.length) (hmLen : metas.length = n)
    (hNd : ∀ i : Fin n, b.nonDup i = true)
    (hHdr : ∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hKeys : ∀ r : Fin trailing.length, b.key ⟨3 + r.val, by omega⟩ = trailing[r.val])
    (hTrailNd : trailing.Nodup) (lpKey : Ptr)
    (r : Fin trailing.length) (hMatch : readPubkey s lpKey = trailing[r.val]) :
    Core.Kernels.findMktInTrailLoop (b.slotPtr 3) lpKey (UInt64.ofNat trailing.length) s =
      .ok (b.slotPtr (3 + r.val)) s := by
  simpa only [Nat.add_zero] using findMktInTrailLoop_step trailing hLen hmLen hNd hHdr hKeys hTrailNd
    lpKey r hMatch trailing.length 0 (Nat.zero_add _) (Nat.zero_le _)

private theorem close_floor_run {a b d : UInt64} {s : SvmState} (room : StackRoom s 8) (hd : d ≠ 0)
    (fit : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ t, LeanSVM.Math.mulDiv64 a b d s = .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 := by
  obtain ⟨q, t, run, eq, _, stack, mem, _⟩ := mulDiv64_succeeds_full a b d s hd fit room
  have value : q = UInt64.ofNat _ := (UInt64.ofNat_toNat (x := q)).symm.trans (congrArg UInt64.ofNat eq)
  exact ⟨t, value ▸ run, memStackOr_false_of_stack mem, stack⟩

private theorem close_deriveAdl_run (oi r : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ t, Core.Kernels.deriveAdlU64 oi r s = .ok (wdAdl oi r) t ∧ MemStackOr s t (fun _ => False) := by
  by_cases stop : r = 0 ∨ oi ≥ r
  · simp only [Core.Kernels.deriveAdlU64, wdAdl, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, stop, ↓reduceIte]
    exact ⟨s, rfl, MemStackOr.refl _ _⟩
  have le := Nat.le_of_lt (Nat.lt_of_not_le (mt UInt64.le_iff_toNat_le.mpr (fun h => stop (Or.inr h))))
  have product := Nat.mul_le_mul_right ADL_ONE.toNat le
  rw [Nat.mul_comm oi.toNat ADL_ONE.toNat] at product
  obtain ⟨t, run, mem, _⟩ := close_floor_run room (fun h => stop (Or.inl h))
    (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul product) ADL_ONE.toNat_lt)
  exact ⟨t, by simpa [Core.Kernels.deriveAdlU64, wdAdl, stop] using run, mem⟩

private theorem close_oiRed_run (oi r rawB : UInt64) {s : SvmState} (room : StackRoom s 8)
    (hr : rawB.toNat ≤ r.toNat) :
    ∃ t, (if oi == 0 || r == 0 then pure 0 else if rawB == r then pure oi
          else LeanSVM.Math.mulDiv64 rawB oi r) s = .ok (wdOiRed oi r rawB) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 ∧ (wdOiRed oi r rawB).toNat ≤ oi.toNat := by
  simp only [wdOiRed, Bool.or_eq_true, beq_iff_eq]
  split
  · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.zero_le _⟩
  split
  · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.le_refl _⟩
  have bound := Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi.toNat hr)
  have fit := Nat.lt_of_le_of_lt bound oi.toNat_lt
  obtain ⟨t, run, mem, stack⟩ := close_floor_run room (fun e => ‹¬ (oi = 0 ∨ r = 0)› (Or.inr e)) fit
  exact ⟨t, run, mem, stack, by simpa only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit] using bound⟩

/-- Wind-down `closeSingleLegSide` succeeds for any `rawB ≤ rawSide`, updating `oiSide`, `rawBasisSide`,
    and `adlSide` via `closeWdM`. -/
theorem close_wd_run_clean {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64) (hSp : StackRoom s 16)
    (hr : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ s', (if side == SIDE_LONG then
        Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB true
      else
        Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB true) s
        = .ok () s' ∧ StackStep s s' 16 ∧ Ctx s0 s' d m p lp D (closeWdM M side rawB) H L := by
  let oi := if side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨a, reduce, fa, sa, le⟩ := close_oiRed_run oi raw rawB (hSp.mono (by omega)) hr
  have ca := c.stackOnly f fa
  have readOi := load_sideSel s m side Market.oiLongOff Market.oiShortOff _ _ (congrArg Market.oiLong c.rm)
    (congrArg Market.oiShort c.rm)
  have readRaw := load_sideSel s m side Market.rawBasisLongOff Market.rawBasisShortOff _ _
    (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)
  change _ = SvmStep.ok oi s at readOi
  change _ = SvmStep.ok raw s at readRaw
  by_cases hl : side = SIDE_LONG
  all_goals simp only [closeWdM, beq_iff_eq, hl, ↓reduceIte] at readOi readRaw ⊢
  case' pos =>
    obtain ⟨_, putOi, sp₁, c₁⟩ := ctx_set_Market_oiLong f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp₂, c₂⟩ := ctx_set_Market_rawBasisLong f c₁ (raw - rawB)
  case' neg =>
    obtain ⟨_, putOi, sp₁, c₁⟩ := ctx_set_Market_oiShort f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp₂, c₂⟩ := ctx_set_Market_rawBasisShort f c₁ (raw - rawB)
  all_goals
    have room := (StackStep.room_after (need := 8) (k := 8) hSp sa).of_sp_eq (sp₂.trans sp₁)
    obtain ⟨_, adl, fw⟩ := close_deriveAdl_run (oi - wdOiRed oi raw rawB) (raw - rawB) room
    have cb := c₂.stackOnly f fw
    let nextAdl := wdAdl (oi - wdOiRed oi raw rawB) (raw - rawB)
  case' pos => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlLong f cb nextAdl
  case' neg => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlShort f cb nextAdl
  all_goals
    refine ⟨t, ?run, TypedLiqPhases.closeSingleLegSide_stack _ _ _ _ _ _ hSp ?run, ?_⟩
    case run =>
      unfold Core.Kernels.closeSingleLegSide
      refine bind_step readOi (bind_step readRaw ?_)
      rw [ite_eq_right (by decide)]
      refine bind_step (checkedSub64_succeeds _ _ _ _ hr) ?_
      by_cases flat : (oi == 0 || raw == 0) = true
      all_goals simp only [flat, ↓reduceIte] at reduce ⊢
      all_goals try apply HandlerStepAuto.step_if_bind
      all_goals exact bind_step reduce (bind_step (checkedSub64_succeeds _ _ _ a le)
        (bind_step putOi (bind_step putRaw (bind_step adl putAdl))))
    simpa only [nextAdl, oi, raw, hl, ↓reduceIte] using post

/-! ### 5. Req 1: Constructive `RefreshLeg` (`optFlag = 0` & `optFlag = 2` `probeBankrupt` Sibling Sequences) -/

def refreshSolIx : ByteArray := ⟨#[IxOp.refreshLeg, 0]⟩

private theorem freeLegIfEmpty_open_noop {s : SvmState} {p idx : UInt64} {L : Leg}
    (hL : Leg.read s (Core.Kernels.legPtrAt p idx) = L) (hSide : L.side ≠ SIDE_FLAT) :
    Core.Kernels.freeLegIfEmpty p idx s = .ok () s := by
  unfold Core.Kernels.freeLegIfEmpty
  refine bind_step (fieldRun Leg.active hL) ?_
  by_cases hA : (L.active != 0) = true
  · rw [ite_eq_left hA]
    refine bind_step (fieldRun Leg.side hL) (bind_step (fieldRun Leg.rawBasis hL)
      (bind_step (fieldRun Leg.posPnl hL) (bind_step (fieldRun Leg.lockedMm hL) ?_)))
    rw [beq_false_of_ne hSide, Bool.false_and, Bool.false_and, Bool.false_and, ite_eq_right (by decide)]
    rfl
  · rw [ite_eq_right hA]
    rfl

private theorem optFlag_byte_read {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c metas [] ix pid) {clk : SvmState} (hLen : 2 ≤ ix.size)
    (clockFrame : MemStackOr S.slots.sPre clk (fun _ => False)) (hByte : byteArrayRead ix 1 = v) :
    loadU8 (ixSlice S.slots).ptr 1 clk = .ok v clk := by
  have hLen' : (1 : UInt64).toNat + 1 ≤ (ixSlice S.slots).len.toNat := by
    change (1 : UInt64).toNat + 1 ≤ S.slots.ixSlice.len.toNat
    rw [S.slots.ixSlice_len_toNat]
    exact hLen
  exact (loadU8_ok_iff ..).mpr ⟨((clockFrame.readU8_outside S.slots.ixSpanValid hLen' (by simp)).trans
    ((S.ixByte 1 hLen).trans hByte)).symm, rfl⟩

private theorem syncL_losing_preserved (L : Leg) (k pp lk lo : UInt64) (H : PortfolioHeader)
    (slot nM nI : UInt64) :
    let L' := syncL { { { L with entryK := k } with posPnl := pp } with lockedMm := lk } lo H slot nM nI
    L'.side = L.side ∧ L'.rawBasis = L.rawBasis ∧ L'.cachedMm = nM ∧ L'.entryK = k ∧
    L'.postOracle = (if (lo == slot) = true then 1 else 0) ∧
    L'.active = L.active ∧ L'.market = L.market ∧ L'.posPnl = pp :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem flat_zero_fields (L : Leg) (b0 : UInt64) (c0 : UInt8) (d0 e0 : UInt64) :
    let Lf := { { { L with side := SIDE_FLAT } with rawBasis := 0 } with
      cachedMm := 0, cachedIm := 0, lastRefreshSlot := b0, bankruptMark := 0, postOracle := c0 }
    let Lf2 := { { { L with side := SIDE_FLAT } with rawBasis := 0 } with
      cachedMm := d0, cachedIm := e0, lastRefreshSlot := b0, bankruptMark := 0, postOracle := c0 }
    Lf.active = L.active ∧ Lf.side = SIDE_FLAT ∧ Lf.rawBasis = 0 ∧ Lf.posPnl = L.posPnl ∧
    Lf2.active = L.active :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem op10_refreshLeg_wd_core {c : Chain} {pid dexKey mktKey pflKey : Pubkey}
    {d m f : ChainAcct} (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshSolIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    {idx : UInt64} (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey)
    (D' : Dex) (M' : Market) (H' : UInt64 → UInt64 → PortfolioHeader) (L' : UInt64 → UInt64 → Leg)
    (hSettleEx : ∀ (dP mP pP : Ptr), PFrame dP mP pP → ∀ (clk : SvmState),
      Ctx clk clk dP mP pP (Core.Kernels.legPtrAt pP idx)
        (Dex.readBytes d.data) (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx.toNat) →
      StackRoom clk 48 →
      ∃ sFin nM nI, Core.Kernels.settleAndRefreshLeg dP mP pP idx c.slot false clk = .ok 0 sFin ∧
        nM.toNat = newMarginNat (portfolioLayout.readSlotBytes f.data idx.toNat)
          (Market.readBytes m.data) (Market.readBytes m.data).mmBps ∧
        nI.toNat = newMarginNat (portfolioLayout.readSlotBytes f.data idx.toNat)
          (Market.readBytes m.data) (Market.readBytes m.data).imBps ∧
        Ctx clk sFin dP mP pP (Core.Kernels.legPtrAt pP idx) D' M' (H' nM nI) (L' nM nI) ∧
        (L' nM nI).side ≠ SIDE_FLAT) :
    let M0 := Market.readBytes m.data
    let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
    ∃ t nM nI, Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid) = .ok () t ∧
      nM.toNat = newMarginNat L0 M0 M0.mmBps ∧ nI.toNat = newMarginNat L0 M0 M0.imBps ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = D' ∧ Market.readBytes m'.data = M' ∧
        PortfolioHeader.readBytes f'.data = H' nM nI ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = L' nM nI ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  let S := exitSetup (ix := refreshSolIx) pid (by decide) distinct hd hm hf size
  let b : TxSlotBundle c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid 3 := S.slots
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size magic linked idxLt first target
  obtain ⟨clk, clock, clockFrame, hspv⟩ := clock_sample b
  obtain ⟨pre, _⟩ := rd _ (MemStackOr.refl _ _)
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  obtain ⟨sFin, nM, nI, hSettle, hnM, hnI, cFin, hSideFin⟩ := hSettleEx _ _ _ pf clk c0 (by
    rw [StackRoom, hspv]
    decide)
  have hFree := freeLegIfEmpty_open_noop cFin.rl hSideFin
  have hRun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO b.sPre = .ok () sFin := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step (dexMarketPortfolio_unpack b rfl rfl rfl) <| checks _ _ <|
      bind_step (fieldRun Market.status pre.rm) <|
      bind_step (guard ((Bool.or_eq_true _ _).mpr (Or.inr (beq_iff_eq.mpr winddown)))) <|
      bind_step clock <| scan _ _ ?_
    rw [ite_eq_left (show UInt64.ofNat refreshSolIx.size ≥ 2 by decide)]
    refine bind_step (optFlag_byte_read S (v := 0) (by decide) clockFrame rfl) ?_
    dsimp only
    rw [ite_eq_right (by decide)]
    exact bind_step (guard (by decide)) (bind_step hSettle hFree)
  refine ⟨sFin, nM, nI, hRun, (route_serialized bounds (by decide)).trans hRun, hnM, hnI, ?_⟩
  apply epi clk sFin clockFrame (op17_wall_of_ctx (pf.leg idxLt) cFin)
  intro d' m' f' eD eM eH eL eO
  exact ⟨eD.trans cFin.rd, eM.trans cFin.rm, eH.trans cFin.rh, eL.trans cFin.rl, eO⟩

/-- Constructive `RefreshLeg` (`optFlag = 0`) in `STATUS_WINDDOWN` for any non-losing open leg,
    regardless of open interest (`oiLong`/`oiShort ≥ 0`) or oracle staleness. -/
theorem op10_refreshLeg_winddown_nonlosing_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
    (d m f : ChainAcct) (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshSolIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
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
    (notLosing : (portfolioLayout.readSlotBytes f.data idx.toNat).entryK ≤
      kSideOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data))
    (syncFits : SyncFits (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
      (PortfolioHeader.readBytes f.data)) :
    let M0 := Market.readBytes m.data
    let H0 := PortfolioHeader.readBytes f.data
    let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
    ∃ t nM nI, Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid) = .ok () t ∧
      nM.toNat = newMarginNat L0 M0 M0.mmBps ∧ nI.toNat = newMarginNat L0 M0 M0.imBps ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data = { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } ∧
        PortfolioHeader.readBytes f'.data = syncH H0 L0 nM nI ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          syncL { { L0 with entryK := kSideOf L0 M0 } with posPnl := L0.posPnl + winGain L0 M0 }
            M0.lastOracleSlot H0 c.slot nM nI ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨active, marketId, marketKey, openLeg, positive⟩ := target
  let M0 := Market.readBytes m.data
  let H0 := PortfolioHeader.readBytes f.data
  let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
  let M1 := { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 }
  let L1 := { { L0 with entryK := kSideOf L0 M0 } with posPnl := L0.posPnl + winGain L0 M0 }
  refine op10_refreshLeg_wd_core bounds distinct hd hm hf owner size magic linked winddown idxLt first
    ⟨active, marketId, marketKey⟩ (Dex.readBytes d.data) M1 (fun nM nI => syncH H0 L0 nM nI)
    (fun nM nI => syncL L1 M0.lastOracleSlot H0 c.slot nM nI) fun _ _ _ pf clk c0 room => ?_
  obtain ⟨sFin, nM, nI, hSettle, hnM, hnI, cFin, -, -⟩ :=
    settle_nonlosing_win_run pf idxLt c.slot false c0 room winddown openLeg positive notLosing syncFits
  exact ⟨sFin, nM, nI, hSettle, hnM, hnI, cFin, by simpa only [syncL, L1] using openLeg⟩

/-- Constructive `RefreshLeg` (`optFlag = 0`) in `STATUS_WINDDOWN` for a small-loss open leg whose loss
    is fully absorbed by `posPnl + capital + lockedMm` (`shortfallOf = 0`). -/
theorem op10_refreshLeg_winddown_zero_shortfall_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
    (d m f : ChainAcct) (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshSolIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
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
    (hLt : kSideOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data) <
      (portfolioLayout.readSlotBytes f.data idx.toNat).entryK)
    (hsf0 : shortfallOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
      (PortfolioHeader.readBytes f.data) = 0)
    (hPbLe : (minU (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data))
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl).toNat ≤
      (Market.readBytes m.data).totalPosPnl.toNat)
    (hLdLe : (minU ((lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data) -
      minU (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data))
        (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl) -
      minU (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data) -
        minU (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data))
          (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl)
        (PortfolioHeader.readBytes f.data).capital)
      (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (hCapDebLe : (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
      (PortfolioHeader.readBytes f.data)).toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
    (hIns : (Market.readBytes m.data).insurance.toNat + (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat < 2 ^ 64)
    (hTIns : (Dex.readBytes d.data).totalInsurance.toNat + (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat < 2 ^ 64)
    (hPool : (Market.readBytes m.data).realizedPool.toNat + (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat < 2 ^ 64)
    (hRes : (Dex.readBytes d.data).totalResidual.toNat + (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat < 2 ^ 64)
    (syncFits : SyncFits (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
      (PortfolioHeader.readBytes f.data)) :
    let D0 := Dex.readBytes d.data
    let M0 := Market.readBytes m.data
    let H0 := PortfolioHeader.readBytes f.data
    let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
    let loss := lossOf L0 M0
    let pb := minU loss L0.posPnl
    let fd := minU (loss - pb) H0.capital
    let ld := minU ((loss - pb) - fd) L0.lockedMm
    let capDeb := capDebOf L0 M0 H0
    let H1 := { H0 with capital := H0.capital - fd, totalLockedMm := H0.totalLockedMm - ld }
    let L1 := { { { L0 with entryK := kSideOf L0 M0 } with posPnl := L0.posPnl - pb } with
      lockedMm := L0.lockedMm - ld }
    ∃ t nM nI, Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid) = .ok () t ∧
      nM.toNat = newMarginNat L0 M0 M0.mmBps ∧ nI.toNat = newMarginNat L0 M0 M0.imBps ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = waterfallD D0 M0 pb 0 capDeb ∧
        Market.readBytes m'.data = waterfallM M0 pb 0 capDeb ∧
        PortfolioHeader.readBytes f'.data = syncH H1 L1 nM nI ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          syncL L1 M0.lastOracleSlot H1 c.slot nM nI ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨active, marketId, marketKey, openLeg, positive⟩ := target
  let D0 := Dex.readBytes d.data
  let M0 := Market.readBytes m.data
  let H0 := PortfolioHeader.readBytes f.data
  let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
  let loss := lossOf L0 M0
  let pb := minU loss L0.posPnl
  let fd := minU (loss - pb) H0.capital
  let ld := minU ((loss - pb) - fd) L0.lockedMm
  let capDeb := capDebOf L0 M0 H0
  let H1 := { H0 with capital := H0.capital - fd, totalLockedMm := H0.totalLockedMm - ld }
  let L1 := { { { L0 with entryK := kSideOf L0 M0 } with posPnl := L0.posPnl - pb } with
    lockedMm := L0.lockedMm - ld }
  have hBuf0 : bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
      (PortfolioHeader.readBytes f.data) = 0 := by simp [bufChargeOf, hsf0, minU]
  obtain ⟨hE1, hQm, hDm, hQi, hDi, hMm, hIm, hlock, hcap⟩ := syncFits
  refine op10_refreshLeg_wd_core bounds distinct hd hm hf owner size magic linked winddown idxLt first
    ⟨active, marketId, marketKey⟩ (waterfallD D0 M0 pb 0 capDeb) (waterfallM M0 pb 0 capDeb)
    (fun nM nI => syncH H1 L1 nM nI) (fun nM nI => syncL L1 M0.lastOracleSlot H1 c.slot nM nI)
    fun _ _ _ pf clk c0 room => ?_
  obtain ⟨sFin, nM, nI, hSettle, hnM, hnI, cFin, -, -⟩ :=
    settle_losing_win_run pf idxLt c.slot false c0 room winddown openLeg positive hLt
      (fun h => absurd hsf0 h) hPbLe hLdLe hCapDebLe (by simp [hBuf0])
      (by simpa [hBuf0] using hIns) (by simpa [hBuf0] using hTIns)
      (by simpa [hBuf0] using hPool) (by simpa [hBuf0] using hRes)
      hE1 hQm hDm hQi hDi hMm hIm hlock hcap
  exact ⟨sFin, nM, nI, hsf0 ▸ hSettle, hnM, hnI, hBuf0 ▸ cFin, by simpa only [syncL, L1] using openLeg⟩

/-- Constructive `RefreshLeg(optFlag = 2, probeBankrupt)` in `STATUS_WINDDOWN`: marks the losing
    bankrupt leg (`bankruptMark := 1`, `lastRefreshSlot := c.slot`) via `Core.dispatch` without mutating
    dex, market, header, or sibling slots. -/
theorem op10_probeBankrupt_winddown_constructive (E : Pr) {dexKey mktKey pflKey : Pubkey}
    {c : Chain} {d m f : ChainAcct} {idx : UInt64}
    (cdb : ChainDataBounded c) (nd : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (da : Acc E.pid dexKey d f) (ma : MAcc E.pid dexKey m)
    (_winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (po : Pk mktKey (Market.readBytes m.data) (PortfolioHeader.readBytes f.data) (VW f) idx) :
    ∃ c' d' m' f', StpOp E IxOp.refreshLeg c c' ∧ ChainDataBounded c' ∧
      c'.accts dexKey = some d' ∧ c'.accts mktKey = some m' ∧ c'.accts pflKey = some f' ∧
      Acc E.pid dexKey d' f' ∧ MAcc E.pid dexKey m' ∧
      Dex.readBytes d'.data = Dex.readBytes d.data ∧ Market.readBytes m'.data = Market.readBytes m.data ∧
      PortfolioHeader.readBytes f'.data = PortfolioHeader.readBytes f.data ∧
      portfolioLayout.readSlotBytes f'.data idx.toNat =
        { portfolioLayout.readSlotBytes f.data idx.toNat with bankruptMark := 1, lastRefreshSlot := c.slot } ∧
      (∀ j, j < 8 → j ≠ idx.toNat →
        portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      c'.slot = c.slot ∧ ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflKey → c'.accts k = c.accts k :=
by
  obtain ⟨c', d', m', f', st, rest⟩ := op10_probeBankrupt_marks_leg E cdb nd hd hm hf da ma po
  exact ⟨c', d', m', f', st.1, rest⟩

/-- One solvent sibling leg refresh target for `RefreshLeg(optFlag = 0)`. -/
structure RefreshSol where
  mkt : Pubkey
  macct : ChainAcct
  idx : UInt64

/-- Header update after `RefreshLeg(optFlag = 0)` on `L` against `M`. -/
def nextSolH (H : PortfolioHeader) (L : Leg) (M : Market) : PortfolioHeader :=
  syncH H L (UInt64.ofNat (newMarginNat L M M.mmBps)) (UInt64.ofNat (newMarginNat L M M.imBps))

/-- Single-step preconditions for refreshing a non-losing solvent sibling leg in `STATUS_WINDDOWN`. -/
structure SolOk (pid dexKey : Pubkey) (c : Chain) (H : PortfolioHeader) (f : ChainAcct)
    (sol : RefreshSol) : Prop where
  hm : c.accts sol.mkt = some sol.macct
  ma : MAcc pid dexKey sol.macct
  wind : (Market.readBytes sol.macct.data).status = STATUS_WINDDOWN
  lt : sol.idx.toNat < 8
  first : ∀ j < sol.idx.toNat, (portfolioLayout.readSlotBytes f.data j).active = 0 ∨
    (portfolioLayout.readSlotBytes f.data j).marketId ≠ (Market.readBytes sol.macct.data).marketId
  target : let L := portfolioLayout.readSlotBytes f.data sol.idx.toNat
    let M := Market.readBytes sol.macct.data
    L.active ≠ 0 ∧ L.marketId = M.marketId ∧ L.market = sol.mkt ∧ L.side ≠ SIDE_FLAT ∧
      0 < L.rawBasis.toNat
  notLosing : let L := portfolioLayout.readSlotBytes f.data sol.idx.toNat
    let M := Market.readBytes sol.macct.data
    L.entryK ≤ kSideOf L M
  fits : SyncFits (portfolioLayout.readSlotBytes f.data sol.idx.toNat) (Market.readBytes sol.macct.data) H

/-- Recursive preconditions over a sequence of solvent sibling `RefreshLeg(optFlag = 0)` steps. -/
def SolAllFit (pid dexKey : Pubkey) (c : Chain) (f : ChainAcct) : List RefreshSol → PortfolioHeader → Prop
  | [], _ => True
  | s :: ss, H =>
    SolOk pid dexKey c H f s ∧
      SolAllFit pid dexKey c f ss (nextSolH H (portfolioLayout.readSlotBytes f.data s.idx.toNat)
        (Market.readBytes s.macct.data))

/-- Deterministic portfolio header after refreshing `sols` sequentially. -/
def foldSolH (f : ChainAcct) (H : PortfolioHeader) : List RefreshSol → PortfolioHeader
  | [] => H
  | s :: ss => foldSolH f (nextSolH H (portfolioLayout.readSlotBytes f.data s.idx.toNat)
      (Market.readBytes s.macct.data)) ss

theorem stepsNOp_slot_eq {E : Pr} {op : UInt8} :
    ∀ {k : Nat} {a b : Chain}, StepsNOp E op k a b → b.slot = a.slot
  | 0, _, _, rfl => rfl
  | _ + 1, _, _, ⟨_, h1, h2⟩ =>
    (stepsNOp_slot_eq h2).trans (by
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h1
      rfl)

private theorem stepsN_append (E : Pr) (op : UInt8) :
    ∀ n m a b c, StepsNOp E op n a b → StepsNOp E op m b c → StepsNOp E op (n + m) a c
  | 0, _, _, _, _, rfl, h2 => by simpa using h2
  | n + 1, m, _, _, _, ⟨x, hx, h1⟩, h2 => by
    rw [Nat.add_right_comm]
    exact ⟨x, hx, stepsN_append E op n m x _ _ h1 h2⟩

/-- One `RefreshLeg(optFlag = 0)` step on a non-losing solvent sibling leg. -/
theorem refresh_sol_step (E : Pr) {dexKey pflKey : Pubkey} {c : Chain} {d f : ChainAcct}
    (sol : RefreshSol) (cdb : ChainDataBounded c) (nd : [dexKey, sol.mkt, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f) (da : Acc E.pid dexKey d f)
    (hs : SolOk E.pid dexKey c (PortfolioHeader.readBytes f.data) f sol) :
    let M0 := Market.readBytes sol.macct.data
    let H0 := PortfolioHeader.readBytes f.data
    let L0 := portfolioLayout.readSlotBytes f.data sol.idx.toNat
    ∃ c' d' m' f', (StpOp E IxOp.refreshLeg c c' ∧
      ExactTx E (op17Metas dexKey sol.mkt pflKey) refreshSolIx c c') ∧ ChainDataBounded c' ∧
      c'.accts dexKey = some d' ∧ c'.accts sol.mkt = some m' ∧ c'.accts pflKey = some f' ∧
      Acc E.pid dexKey d' f' ∧ MAcc E.pid dexKey m' ∧
      Dex.readBytes d'.data = Dex.readBytes d.data ∧
      Market.readBytes m'.data = { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } ∧
      PortfolioHeader.readBytes f'.data = nextSolH H0 L0 M0 ∧
      (∃ nM nI : UInt64, nM.toNat = newMarginNat L0 M0 M0.mmBps ∧
        nI.toNat = newMarginNat L0 M0 M0.imBps ∧
        portfolioLayout.readSlotBytes f'.data sol.idx.toNat =
          syncL { { L0 with entryK := kSideOf L0 M0 } with posPnl := L0.posPnl + winGain L0 M0 }
            M0.lastOracleSlot H0 c.slot nM nI) ∧
      (∀ j, j < 8 → j ≠ sol.idx.toNat →
        portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      c'.slot = c.slot ∧ ∀ k, k ≠ dexKey → k ≠ sol.mkt → k ≠ pflKey → c'.accts k = c.accts k := by
  have bd : AgaveTxBounds c (op17Metas dexKey sol.mkt pflKey) [] refreshSolIx :=
    bounds_of_cdb _ _ _ cdb (by simp [op17Metas]) (by decide)
  obtain ⟨t, nM, nI, ok, disp, hnM, hnI,
      ⟨d', m', f', hd', hm', hf', od, om, ofp, sd, sm, sf, rd, rm, rh, rs, sib⟩, fr⟩ :=
    op10_refreshLeg_winddown_nonlosing_constructive c E.pid dexKey sol.mkt pflKey d sol.macct f bd nd
      hd hs.hm hf ⟨da.dOwn, hs.ma.own, da.fOwn⟩ ⟨da.dSize, hs.ma.size, da.fSize⟩
      ⟨da.dMagic, hs.ma.magic, da.fMagic⟩ ⟨hs.ma.dex, da.fDex⟩ hs.wind sol.idx hs.lt hs.first
      hs.target hs.notLosing hs.fits
  have eNm : UInt64.ofNat (newMarginNat (portfolioLayout.readSlotBytes f.data sol.idx.toNat)
      (Market.readBytes sol.macct.data) (Market.readBytes sol.macct.data).mmBps) = nM :=
    UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hnM ▸ nM.toNat_lt), hnM])
  have eNi : UInt64.ofNat (newMarginNat (portfolioLayout.readSlotBytes f.data sol.idx.toNat)
      (Market.readBytes sol.macct.data) (Market.readBytes sol.macct.data).imBps) = nI :=
    UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hnI ▸ nI.toNat_lt), hnI])
  refine ⟨_, d', m', f', ⟨⟨agaveStep_of_dispatch_ok bd disp (by simp), _, _, t, bd, by decide, by decide,
      disp, rfl⟩, ⟨t, bd, disp, rfl⟩⟩, cdb_update3 cdb hd hs.hm hf hd' hm' hf' sd sm sf fr, hd', hm', hf',
    ⟨od, ofp, sd.trans da.dSize, sf.trans da.fSize, rd ▸ da.dMagic, rh ▸ da.fMagic, rh ▸ da.fDex⟩,
    ⟨om, sm.trans hs.ma.size, rm ▸ hs.ma.magic, rm ▸ hs.ma.dex, rm ▸ hs.wind ▸ Or.inr rfl⟩,
    rd, rm, ?_, ⟨nM, nI, hnM, hnI, rs⟩, sib, rfl, fr⟩
  rw [rh, nextSolH, eNm, eNi]

private theorem SyncFits.congr_L {L L' : Leg} {M : Market} {H : PortfolioHeader}
    (h : L' = L) (hf : SyncFits L M H) : SyncFits L' M H := by
  subst h
  exact hf

private theorem SolOk.congr {pid dexKey : Pubkey} {c c' : Chain} {H : PortfolioHeader} {f f' : ChainAcct}
    {sol : RefreshSol} (hs : SolOk pid dexKey c H f sol) (hm : c'.accts sol.mkt = c.accts sol.mkt)
    (hsame : portfolioLayout.readSlotBytes f'.data sol.idx.toNat = portfolioLayout.readSlotBytes f.data sol.idx.toNat)
    (hact : ∀ j < 8,
        (portfolioLayout.readSlotBytes f'.data j).active = (portfolioLayout.readSlotBytes f.data j).active ∧
      (portfolioLayout.readSlotBytes f'.data j).marketId = (portfolioLayout.readSlotBytes f.data j).marketId) :
    SolOk pid dexKey c' H f' sol := by
  have hlt := hs.lt
  refine ⟨hm.trans hs.hm, hs.ma, hs.wind, hlt, fun j hj => ?_, ?_, ?_, SyncFits.congr_L hsame hs.fits⟩
  · rcases hs.first j hj with h0 | hne
    · exact Or.inl ((hact j (by omega)).1.trans h0)
    · exact Or.inr ((hact j (by omega)).2.symm ▸ hne)
  · rw [hsame]
    exact hs.target
  · rw [hsame]
    exact hs.notLosing

private theorem SolAllFit.lt_of_mem {pid dexKey : Pubkey} {c : Chain} {f : ChainAcct} :
    ∀ {sols : List RefreshSol} {H : PortfolioHeader},
      SolAllFit pid dexKey c f sols H → ∀ s ∈ sols, s.idx.toNat < 8
  | [], _, _, _, hm => absurd hm List.not_mem_nil
  | _ :: ss, _, ⟨h0, hRest⟩, s', hm => by
    rcases List.mem_cons.mp hm with rfl | h'
    · exact h0.lt
    · exact SolAllFit.lt_of_mem hRest s' h'

private theorem SolAllFit.hm_mkt_of_mem {pid dexKey : Pubkey} {c : Chain} {f : ChainAcct} :
    ∀ {sols : List RefreshSol} {H : PortfolioHeader},
      SolAllFit pid dexKey c f sols H →
      ∀ s ∈ sols, c.accts s.mkt = some s.macct ∧
        (portfolioLayout.readSlotBytes f.data s.idx.toNat).market = s.mkt
  | [], _, _, _, hm => absurd hm List.not_mem_nil
  | _ :: ss, _, ⟨h0, hRest⟩, s', hm => by
    rcases List.mem_cons.mp hm with rfl | h'
    · exact ⟨h0.hm, h0.target.2.2.1⟩
    · exact SolAllFit.hm_mkt_of_mem hRest s' h'

private theorem SolAllFit.congr {pid dexKey : Pubkey} {c c' : Chain} {f f' : ChainAcct} :
    ∀ (sols : List RefreshSol) (H : PortfolioHeader),
      SolAllFit pid dexKey c f sols H →
      (∀ s ∈ sols, s.idx.toNat < 8 →
        c'.accts s.mkt = c.accts s.mkt ∧
        portfolioLayout.readSlotBytes f'.data s.idx.toNat = portfolioLayout.readSlotBytes f.data s.idx.toNat) →
      (∀ j < 8, (portfolioLayout.readSlotBytes f'.data j).active = (portfolioLayout.readSlotBytes f.data j).active ∧
        (portfolioLayout.readSlotBytes f'.data j).marketId = (portfolioLayout.readSlotBytes f.data j).marketId) →
      SolAllFit pid dexKey c' f' sols H
  | [], _, _, _, _ => trivial
  | s :: ss, H, ⟨h0, hRest⟩, hMems, hAct => by
    have hPair := hMems s (List.mem_cons_self ..) h0.lt
    refine ⟨SolOk.congr h0 hPair.1 hPair.2 hAct, ?_⟩
    rw [hPair.2]
    exact SolAllFit.congr ss _ hRest (fun s' hs' => hMems s' (List.mem_cons_of_mem _ hs')) hAct

private theorem foldSolH_congr {f f' : ChainAcct} :
    ∀ (sols : List RefreshSol) (H : PortfolioHeader),
      (∀ s ∈ sols, portfolioLayout.readSlotBytes f'.data s.idx.toNat =
        portfolioLayout.readSlotBytes f.data s.idx.toNat) →
      foldSolH f' H sols = foldSolH f H sols
  | [], _, _ => rfl
  | s :: ss, H, hSame => by
    dsimp only [foldSolH]
    rw [hSame s (List.mem_cons_self ..)]
    exact foldSolH_congr ss _ (fun s' hs' => hSame s' (List.mem_cons_of_mem _ hs'))

private theorem nodup_cons3_head {α : Type} {a b c : α} {xs : List α} (h : (a :: b :: c :: xs).Nodup) :
    [a, c, b].Nodup ∧ (a :: b :: xs).Nodup ∧ c ≠ a ∧ c ≠ b ∧ c ∉ xs := by
  have h1 := List.nodup_cons.mp h
  have h2 := List.nodup_cons.mp h1.2
  have h3 := List.nodup_cons.mp h2.2
  have hca : c ≠ a := fun e => h1.1 (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self ..))
  have hcb : c ≠ b := fun e => h2.1 (e ▸ List.mem_cons_self ..)
  have hab : a ≠ b := fun e => h1.1 (e ▸ List.mem_cons_self ..)
  exact ⟨by simp [hab, hca.symm, hcb],
    h.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_cons_self _ _))), hca, hcb, h3.1⟩

private theorem nodup_cons3_mem_ne {α : Type} {a b c : α} {xs : List α} (h : (a :: b :: c :: xs).Nodup)
    {k : α} (hk : k ∈ xs) : k ≠ a ∧ k ≠ b ∧ k ≠ c := by
  have h1 := List.nodup_cons.mp h
  have h2 := List.nodup_cons.mp h1.2
  have h3 := List.nodup_cons.mp h2.2
  exact ⟨fun e => h1.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (e ▸ hk))),
    fun e => h2.1 (List.mem_cons_of_mem _ (e ▸ hk)), fun e => h3.1 (e ▸ hk)⟩

private theorem nodup_cons2_append {α : Type} {a b : α} {xs ys : List α} (h : (a :: b :: (xs ++ ys)).Nodup) :
    (a :: b :: xs).Nodup ∧ (a :: b :: ys).Nodup ∧
    (∀ x ∈ xs, x ≠ a ∧ x ≠ b ∧ x ∉ ys) ∧ (∀ y ∈ ys, y ≠ a ∧ y ≠ b ∧ y ∉ xs) := by
  have h1 := List.nodup_cons.mp h
  have h2 := List.nodup_cons.mp h1.2
  have h3 := List.nodup_append.mp h2.2
  exact ⟨h.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_append_left ..))),
    h.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_append_right ..))),
    fun x hx => ⟨fun e => h1.1 (List.mem_cons_of_mem _ (List.mem_append_left _ (e ▸ hx))),
      fun e => h2.1 (List.mem_append_left _ (e ▸ hx)), fun hy => h3.2.2 x hx x hy rfl⟩,
    fun y hy => ⟨fun e => h1.1 (List.mem_cons_of_mem _ (List.mem_append_right _ (e ▸ hy))),
      fun e => h2.1 (List.mem_append_right _ (e ▸ hy)), fun hx => h3.2.2 y hx y hy rfl⟩⟩

private theorem nodup_map_ne_head {α β : Type} {f : α → β} {x : α} {xs : List α}
    (h : ((x :: xs).map f).Nodup) {y : α} (hy : y ∈ xs) : f y ≠ f x :=
  fun e => (List.nodup_cons.mp h).1 (List.mem_map.mpr ⟨y, hy, e⟩)

private theorem nodup_map_append_disj {α β γ : Type} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β}
    (h : (xs.map f ++ ys.map g).Nodup) {x : α} (hx : x ∈ xs) {y : β} (hy : y ∈ ys) : f x ≠ g y :=
  fun e => (List.nodup_append.mp h).2.2 (f x) (List.mem_map_of_mem hx) (g y) (List.mem_map_of_mem hy) e

private theorem sol_entry_rewrite {L0 L0' L1 : Leg} {M0 M' : Market} {s0 s1 : UInt64}
    (hL : L0' = L0) (hSlot : s1 = s0)
    (h : M' = { M0 with totalPosPnl := M0.totalPosPnl + winGain L0' M0 } ∧
      L1.active = L0'.active ∧ L1.marketId = L0'.marketId ∧ L1.market = L0'.market ∧
      L1.side = L0'.side ∧ L1.rawBasis = L0'.rawBasis ∧ L1.bankruptMark = 0 ∧
      L1.lastRefreshSlot = s1 ∧ L1.entryK = kSideOf L0' M0 ∧
      L1.postOracle = (if (M0.lastOracleSlot == s1) = true then 1 else 0) ∧
      L1.cachedMm.toNat = newMarginNat L0' M0 M0.mmBps) :
    M' = { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } ∧
    L1.active = L0.active ∧ L1.marketId = L0.marketId ∧ L1.market = L0.market ∧
    L1.side = L0.side ∧ L1.rawBasis = L0.rawBasis ∧ L1.bankruptMark = 0 ∧
    L1.lastRefreshSlot = s0 ∧ L1.entryK = kSideOf L0 M0 ∧
    L1.postOracle = (if (M0.lastOracleSlot == s0) = true then 1 else 0) ∧
    L1.cachedMm.toNat = newMarginNat L0 M0 M0.mmBps := by
  subst hL hSlot
  exact h

/-- Permissionless `sols.length`-step `RefreshLeg(optFlag = 0)` sequence refreshing all non-losing
    solvent sibling legs in distinct markets of one portfolio. -/
theorem refresh_solvent_sequence (E : Pr) {dexKey pflKey : Pubkey} :
    ∀ (sols : List RefreshSol) {c : Chain} {d f : ChainAcct},
      ChainDataBounded c → (dexKey :: pflKey :: sols.map RefreshSol.mkt).Nodup →
      c.accts dexKey = some d → c.accts pflKey = some f → Acc E.pid dexKey d f →
      (sols.map (·.idx.toNat)).Nodup →
      SolAllFit E.pid dexKey c f sols (PortfolioHeader.readBytes f.data) →
      ∃ c' d' f', (StepsNOp E IxOp.refreshLeg sols.length c c' ∧
        ExactTxs E (sols.map fun s => (op17Metas dexKey s.mkt pflKey, refreshSolIx)) c c') ∧ ChainDataBounded c' ∧
        c'.accts dexKey = some d' ∧ c'.accts pflKey = some f' ∧ Acc E.pid dexKey d' f' ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        PortfolioHeader.readBytes f'.data = foldSolH f (PortfolioHeader.readBytes f.data) sols ∧
        (∀ s ∈ sols, ∃ m', c'.accts s.mkt = some m' ∧ MAcc E.pid dexKey m' ∧
          let L0 := portfolioLayout.readSlotBytes f.data s.idx.toNat
          let M0 := Market.readBytes s.macct.data
          let L1 := portfolioLayout.readSlotBytes f'.data s.idx.toNat
          Market.readBytes m'.data = { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } ∧
          L1.active = L0.active ∧ L1.marketId = L0.marketId ∧ L1.market = L0.market ∧
          L1.side = L0.side ∧ L1.rawBasis = L0.rawBasis ∧ L1.bankruptMark = 0 ∧
          L1.lastRefreshSlot = c.slot ∧ L1.entryK = kSideOf L0 M0 ∧
          L1.postOracle = (if (M0.lastOracleSlot == c.slot) = true then 1 else 0) ∧
          L1.cachedMm.toNat = newMarginNat L0 M0 M0.mmBps) ∧
        (∀ j, j < 8 → (∀ s ∈ sols, s.idx.toNat ≠ j) →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
        c'.slot = c.slot ∧
        ∀ k, k ≠ dexKey → k ≠ pflKey → k ∉ sols.map RefreshSol.mkt → c'.accts k = c.accts k := by
  intro sols
  induction sols with
  | nil =>
    exact fun {c d f} cdb _ hd hf da _ _ => ⟨c, d, f, ⟨rfl, rfl⟩, cdb, hd, hf, da, rfl, rfl,
      fun _ h => absurd h List.not_mem_nil, fun _ _ _ => rfl, rfl, fun _ _ _ _ => rfl⟩
  | cons sol ss ih =>
    intro c d f cdb nd hf0 hf1 da hidx ⟨h0, hRest⟩
    obtain ⟨nd3, nd2, hneD, hneP, hnotIn⟩ := nodup_cons3_head nd
    obtain ⟨c1, d1, m1, f1, st1, cdb1, hd1, hm1, hf1', da1, ma1, rdx1, rm1, rh1,
        ⟨nM, nI, hnM, hnI, rs1⟩, sib1, rslot1, fr1⟩ :=
      refresh_sol_step E sol cdb nd3 hf0 hf1 da h0
    have neMkt (s' : RefreshSol) (hs' : s' ∈ ss) := nodup_cons3_mem_ne nd (List.mem_map_of_mem hs')
    have neIdx (s' : RefreshSol) (hs' : s' ∈ ss) := nodup_map_ne_head hidx hs'
    have hActNat (j : Nat) (hj : j < 8) :
        (portfolioLayout.readSlotBytes f1.data j).active = (portfolioLayout.readSlotBytes f.data j).active ∧
        (portfolioLayout.readSlotBytes f1.data j).marketId = (portfolioLayout.readSlotBytes f.data j).marketId := by
      by_cases e : j = sol.idx.toNat
      · subst e
        simp only [rs1, syncL, and_self]
      · rw [sib1 j hj e]
        exact ⟨rfl, rfl⟩
    have hFit1 : SolAllFit E.pid dexKey c1 f1 ss (PortfolioHeader.readBytes f1.data) := by
      rw [rh1]
      exact SolAllFit.congr ss _ hRest (fun s' hs' hlt =>
        ⟨fr1 s'.mkt (neMkt s' hs').1 (neMkt s' hs').2.2 (neMkt s' hs').2.1,
         sib1 s'.idx.toNat hlt (neIdx s' hs')⟩) hActNat
    obtain ⟨c2, d2, f2, st2, cdb2, hd2, hf2, da2, rdx2, rhd2, hSols2, sib2, rslot2, fr2⟩ :=
      ih cdb1 nd2 hd1 hf1' da1 (List.nodup_cons.mp hidx).2 hFit1
    refine ⟨c2, d2, f2, ⟨⟨c1, st1.1, st2.1⟩, ⟨c1, st1.2, st2.2⟩⟩, cdb2, hd2, hf2, da2,
      rdx2.trans rdx1, by
        rw [rhd2, rh1]
        exact foldSolH_congr ss _ (fun s' hs' => sib1 s'.idx.toNat (SolAllFit.lt_of_mem hRest s' hs') (neIdx s' hs')),
      fun s' hs' => ?_, fun j hj hne => (sib2 j hj fun s' hs' => hne s' (List.mem_cons_of_mem _ hs')).trans
        (sib1 j hj fun e => hne sol (List.mem_cons_self ..) e.symm),
      rslot2.trans rslot1, fun k h1 h2 h3 =>
        let h3' : k ≠ sol.mkt ∧ k ∉ ss.map RefreshSol.mkt := by simpa using h3
        (fr2 k h1 h2 h3'.2).trans (fr1 k h1 h3'.1 h2)⟩
    rcases List.mem_cons.mp hs' with rfl | h'
    · refine ⟨m1, (fr2 s'.mkt hneD hneP hnotIn).trans hm1, ma1, rm1, ?_⟩
      rw [sib2 s'.idx.toNat h0.lt neIdx, rs1]
      simp [syncL, hnM]
    · obtain ⟨m', hm', ma', hRestS⟩ := hSols2 s' h'
      exact ⟨m', hm', ma', sol_entry_rewrite (sib1 s'.idx.toNat (SolAllFit.lt_of_mem hRest s' h') (neIdx s' h'))
        rslot1 hRestS⟩

private theorem probeBankrupt_seq_with_mkts (E : Pr) {dexKey pflKey : Pubkey} :
    ∀ (bs : List Pb) {c : Chain} {d f : ChainAcct}, ChainDataBounded c → (dexKey :: pflKey :: bs.map Pb.mkt).Nodup →
    c.accts dexKey = some d → c.accts pflKey = some f → Acc E.pid dexKey d f → (bs.map (·.idx.toNat)).Nodup →
    (∀ b ∈ bs, c.accts b.mkt = some b.macct ∧ MAcc E.pid dexKey b.macct ∧
      Pk b.mkt (Market.readBytes b.macct.data) (PortfolioHeader.readBytes f.data) (VW f) b.idx) →
    ∃ c' d' f', (StepsNOp E IxOp.refreshLeg bs.length c c' ∧
      ExactTxs E (bs.map fun b => (probeMetas dexKey b.mkt pflKey, probeIx)) c c') ∧
      ChainDataBounded c' ∧ c'.accts dexKey = some d' ∧
      c'.accts pflKey = some f' ∧ Acc E.pid dexKey d' f' ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
      PortfolioHeader.readBytes f'.data = PortfolioHeader.readBytes f.data ∧
      (∀ b ∈ bs, portfolioLayout.readSlotBytes f'.data b.idx.toNat = { portfolioLayout.readSlotBytes f.data b.idx.toNat
        with bankruptMark := 1, lastRefreshSlot := c.slot }) ∧
      (∀ j, j < 8 → (∀ b ∈ bs, b.idx.toNat ≠ j) → portfolioLayout.readSlotBytes f'.data j =
        portfolioLayout.readSlotBytes f.data j) ∧
      (∀ b ∈ bs, ∃ m', c'.accts b.mkt = some m' ∧ MAcc E.pid dexKey m' ∧
        Market.readBytes m'.data = Market.readBytes b.macct.data) ∧
      c'.slot = c.slot ∧
      ∀ k, k ≠ dexKey → k ≠ pflKey → k ∉ bs.map Pb.mkt → c'.accts k = c.accts k := by
  intro bs
  induction bs with
  | nil =>
    exact fun {c d f} cdb _ hd hf da _ _ => ⟨c, d, f, ⟨rfl, rfl⟩, cdb, hd, hf, da, rfl, rfl,
      fun _ h => absurd h List.not_mem_nil, fun _ _ _ => rfl, fun _ h => absurd h List.not_mem_nil,
      rfl, fun _ _ _ _ => rfl⟩
  | cons b bs ih =>
    intro c d f cdb nd hd hf da hidx hb
    have hb0 := hb b (List.mem_cons_self ..)
    obtain ⟨nd3, ndTail, hneD, hneP, hnotIn⟩ := nodup_cons3_head nd
    obtain ⟨c1, d1, m1, f1, st, cdb1, hd1, hm1, hf1, da1, ma1, rdx, rm1, rhd, rslot, rsib, rcs, rfr⟩ :=
      op10_probeBankrupt_marks_leg E cdb nd3 hd hb0.1 hf da hb0.2.1 hb0.2.2
    have hbTail : ∀ b' ∈ bs, c1.accts b'.mkt = some b'.macct ∧ MAcc E.pid dexKey b'.macct ∧
        Pk b'.mkt (Market.readBytes b'.macct.data) (PortfolioHeader.readBytes f1.data) (VW f1) b'.idx := by
      intro b' hb'
      have hb'0 := hb b' (List.mem_cons_of_mem _ hb')
      have hne := nodup_cons3_mem_ne nd (List.mem_map_of_mem hb')
      refine ⟨(rfr b'.mkt hne.1 hne.2.2 hne.2.1).trans hb'0.1, hb'0.2.1, hb'0.2.2.congr (fun k hk => ?_) rhd⟩
      by_cases ek : k = b.idx.toNat
      · subst ek
        simp [VW, rslot, LegV]
      · simp [VW, rsib k hk ek]
    obtain ⟨c2, d2, f2, st2, cdb2, hd2, hf2, da2, rdx2, rhd2, hbs2, rsib2, rmk2, rcs2, rfr2⟩ :=
      ih cdb1 ndTail hd1 hf1 da1 (List.nodup_cons.mp hidx).2 hbTail
    refine ⟨c2, d2, f2, ⟨⟨c1, st.1, st2.1⟩, ⟨c1, st.2, st2.2⟩⟩, cdb2, hd2, hf2, da2,
      rdx2.trans rdx, rhd2.trans rhd, fun b' hb' => ?_,
      fun k hk hne => (rsib2 k hk fun b' hb' => hne b' (List.mem_cons_of_mem _ hb')).trans
        (rsib k hk fun e => hne b (List.mem_cons_self ..) e.symm),
      fun b' hb' => (List.mem_cons.mp hb').elim (fun e => e ▸ ⟨m1, (rfr2 b.mkt hneD hneP hnotIn).trans hm1, ma1, rm1⟩)
        (rmk2 b'),
      rcs2.trans rcs, fun k h1 h2 h3 =>
        let h3' : k ≠ b.mkt ∧ k ∉ bs.map Pb.mkt := by simpa using h3
        (rfr2 k h1 h2 h3'.2).trans (rfr k h1 h3'.1 h2)⟩
    rcases List.mem_cons.mp hb' with rfl | hb''
    · rw [rsib2 b'.idx.toNat hb0.2.2.lt (fun _ hx => nodup_map_ne_head hidx hx), rslot]
    · rw [hbs2 b' hb'', rsib b'.idx.toNat (hb b' (List.mem_cons_of_mem _ hb'')).2.2.lt
        (nodup_map_ne_head hidx hb''), rcs]

private theorem probe_and_refresh_full (E : Pr) {dexKey pflKey : Pubkey}
    (bs : List Pb) (sols : List RefreshSol) {c : Chain} {d f : ChainAcct}
    (cdb : ChainDataBounded c)
    (nd : (dexKey :: pflKey :: (bs.map Pb.mkt ++ sols.map RefreshSol.mkt)).Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f) (da : Acc E.pid dexKey d f)
    (hidx : (bs.map (·.idx.toNat) ++ sols.map (·.idx.toNat)).Nodup)
    (hb : ∀ b ∈ bs, c.accts b.mkt = some b.macct ∧ MAcc E.pid dexKey b.macct ∧
      Pk b.mkt (Market.readBytes b.macct.data) (PortfolioHeader.readBytes f.data) (VW f) b.idx)
    (hsol : SolAllFit E.pid dexKey c f sols (PortfolioHeader.readBytes f.data)) :
    ∃ c' d' f', (StepsNOp E IxOp.refreshLeg (bs.length + sols.length) c c' ∧
      ExactTxs E ((bs.map fun b => (probeMetas dexKey b.mkt pflKey, probeIx)) ++
        (sols.map fun s => (op17Metas dexKey s.mkt pflKey, refreshSolIx))) c c') ∧
      ChainDataBounded c' ∧ c'.accts dexKey = some d' ∧ c'.accts pflKey = some f' ∧
      Acc E.pid dexKey d' f' ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
      PortfolioHeader.readBytes f'.data = foldSolH f (PortfolioHeader.readBytes f.data) sols ∧
      (∀ b ∈ bs, portfolioLayout.readSlotBytes f'.data b.idx.toNat =
        { portfolioLayout.readSlotBytes f.data b.idx.toNat with
          bankruptMark := 1, lastRefreshSlot := c.slot }) ∧
      (∀ b ∈ bs, ∃ m', c'.accts b.mkt = some m' ∧ MAcc E.pid dexKey m' ∧
        Market.readBytes m'.data = Market.readBytes b.macct.data) ∧
      (∀ s ∈ sols, ∃ m', c'.accts s.mkt = some m' ∧ MAcc E.pid dexKey m' ∧
        let L0 := portfolioLayout.readSlotBytes f.data s.idx.toNat
        let M0 := Market.readBytes s.macct.data
        let L1 := portfolioLayout.readSlotBytes f'.data s.idx.toNat
        Market.readBytes m'.data = { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } ∧
        L1.active = L0.active ∧ L1.marketId = L0.marketId ∧ L1.market = L0.market ∧
        L1.side = L0.side ∧ L1.rawBasis = L0.rawBasis ∧ L1.bankruptMark = 0 ∧
        L1.lastRefreshSlot = c.slot ∧ L1.entryK = kSideOf L0 M0 ∧
        L1.postOracle = (if (M0.lastOracleSlot == c.slot) = true then 1 else 0) ∧
        L1.cachedMm.toNat = newMarginNat L0 M0 M0.mmBps) ∧
      (∀ j, j < 8 → (∀ b ∈ bs, b.idx.toNat ≠ j) → (∀ s ∈ sols, s.idx.toNat ≠ j) →
        portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      c'.slot = c.slot ∧
      ∀ k, k ≠ dexKey → k ≠ pflKey → k ∉ bs.map Pb.mkt → k ∉ sols.map RefreshSol.mkt →
        c'.accts k = c.accts k := by
  obtain ⟨ndBs, ndSols, hBsMkt, hSolsMkt⟩ := nodup_cons2_append nd
  obtain ⟨c1, d1, f1, st1, cdb1, hd1, hf1, da1, rdx1, rh1, hbs1, sib1, rmk1, hSlot1, fr1⟩ :=
    probeBankrupt_seq_with_mkts E bs cdb ndBs hd hf da (hidx.sublist (List.sublist_append_left ..)) hb
  have hAct1 : ∀ j < 8, (portfolioLayout.readSlotBytes f1.data j).active =
      (portfolioLayout.readSlotBytes f.data j).active ∧
      (portfolioLayout.readSlotBytes f1.data j).marketId =
      (portfolioLayout.readSlotBytes f.data j).marketId := by
    intro j hj
    by_cases hex : ∃ b ∈ bs, b.idx.toNat = j
    · obtain ⟨b, hbMem, rfl⟩ := hex
      simp only [hbs1 b hbMem, and_self]
    · rw [sib1 j hj fun b hbMem e => hex ⟨b, hbMem, e⟩]
      exact ⟨rfl, rfl⟩
  have hFit1 : SolAllFit E.pid dexKey c1 f1 sols (PortfolioHeader.readBytes f1.data) := by
    rw [rh1]
    exact SolAllFit.congr sols _ hsol (fun s hs hlt =>
      let hm := hSolsMkt s.mkt (List.mem_map_of_mem hs)
      ⟨fr1 s.mkt hm.1 hm.2.1 hm.2.2,
       sib1 s.idx.toNat hlt fun b hbMem => nodup_map_append_disj hidx hbMem hs⟩) hAct1
  obtain ⟨c2, d2, f2, st2, cdb2, hd2, hf2, da2, rdx2, rh2, hSols2, sib2, rslot2, fr2⟩ :=
    refresh_solvent_sequence E sols cdb1 ndSols hd1 hf1 da1 (hidx.sublist (List.sublist_append_right ..)) hFit1
  refine ⟨c2, d2, f2, ⟨stepsN_append E IxOp.refreshLeg bs.length sols.length c c1 c2 st1.1 st2.1,
      exactTxs_append E _ _ c c1 c2 st1.2 st2.2⟩,
    cdb2, hd2, hf2, da2, rdx2.trans rdx1, rh2.trans (by
      rw [rh1]
      exact foldSolH_congr sols _ fun s hs =>
        sib1 s.idx.toNat (SolAllFit.lt_of_mem hsol s hs) fun b hbMem => nodup_map_append_disj hidx hbMem hs),
    fun b hbMem => by
      rw [sib2 b.idx.toNat (hb b hbMem).2.2.lt fun s hs e => nodup_map_append_disj hidx hbMem hs e.symm, hbs1 b hbMem],
    fun b hbMem =>
      let ⟨m', hm1, ma', rm'⟩ := rmk1 b hbMem
      let hm := hBsMkt b.mkt (List.mem_map_of_mem hbMem)
      ⟨m', (fr2 b.mkt hm.1 hm.2.1 hm.2.2).trans hm1, ma', rm'⟩,
    fun s hs => ?_, fun j hj hnb hns => (sib2 j hj hns).trans (sib1 j hj hnb),
    rslot2.trans hSlot1, fun k h1 h2 h3 h4 => (fr2 k h1 h2 h4).trans (fr1 k h1 h2 h3)⟩
  obtain ⟨m', hm', ma', hRestS⟩ := hSols2 s hs
  exact ⟨m', hm', ma', sol_entry_rewrite
    (sib1 s.idx.toNat (SolAllFit.lt_of_mem hsol s hs) fun b hbMem => nodup_map_append_disj hidx hbMem hs)
    hSlot1 hRestS⟩

/-- Combined permissionless `RefreshLeg` sequence (`bs.length + sols.length` steps of `IxOp.refreshLeg`):
    first runs `probeBankrupt` (`optFlag = 2`) on all bankrupt legs `bs`, then runs `RefreshLeg(optFlag = 0)`
    on all non-losing solvent sibling legs `sols`. Leaves every bankrupt leg marked (`bankruptMark = 1,
    lastRefreshSlot = c.slot`), every solvent leg freshly stamped (`lastRefreshSlot = c.slot,
    bankruptMark = 0, entryK = kSide, postOracle, cachedMm`), and all other slots untouched. -/
theorem refresh_and_probe_siblings_sequence (E : Pr) {dexKey pflKey : Pubkey}
    (bs : List Pb) (sols : List RefreshSol) {c : Chain} {d f : ChainAcct}
    (cdb : ChainDataBounded c)
    (nd : (dexKey :: pflKey :: (bs.map Pb.mkt ++ sols.map RefreshSol.mkt)).Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f) (da : Acc E.pid dexKey d f)
    (hidx : (bs.map (·.idx.toNat) ++ sols.map (·.idx.toNat)).Nodup)
    (hb : ∀ b ∈ bs, c.accts b.mkt = some b.macct ∧ MAcc E.pid dexKey b.macct ∧
      Pk b.mkt (Market.readBytes b.macct.data) (PortfolioHeader.readBytes f.data) (VW f) b.idx)
    (hsol : SolAllFit E.pid dexKey c f sols (PortfolioHeader.readBytes f.data)) :
    ∃ c' d' f', StepsNOp E IxOp.refreshLeg (bs.length + sols.length) c c' ∧
      ChainDataBounded c' ∧ c'.accts dexKey = some d' ∧ c'.accts pflKey = some f' ∧
      Acc E.pid dexKey d' f' ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
      PortfolioHeader.readBytes f'.data = foldSolH f (PortfolioHeader.readBytes f.data) sols ∧
      (∀ b ∈ bs, portfolioLayout.readSlotBytes f'.data b.idx.toNat =
        { portfolioLayout.readSlotBytes f.data b.idx.toNat with
          bankruptMark := 1, lastRefreshSlot := c.slot }) ∧
      (∀ s ∈ sols, ∃ m', c'.accts s.mkt = some m' ∧ MAcc E.pid dexKey m' ∧
        let L0 := portfolioLayout.readSlotBytes f.data s.idx.toNat
        let M0 := Market.readBytes s.macct.data
        let L1 := portfolioLayout.readSlotBytes f'.data s.idx.toNat
        Market.readBytes m'.data = { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } ∧
        L1.active = L0.active ∧ L1.marketId = L0.marketId ∧ L1.market = L0.market ∧
        L1.side = L0.side ∧ L1.rawBasis = L0.rawBasis ∧ L1.bankruptMark = 0 ∧
        L1.lastRefreshSlot = c.slot ∧ L1.entryK = kSideOf L0 M0 ∧
        L1.postOracle = (if (M0.lastOracleSlot == c.slot) = true then 1 else 0) ∧
        L1.cachedMm.toNat = newMarginNat L0 M0 M0.mmBps) ∧
      (∀ j, j < 8 → (∀ b ∈ bs, b.idx.toNat ≠ j) → (∀ s ∈ sols, s.idx.toNat ≠ j) →
        portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      c'.slot = c.slot ∧
      ∀ k, k ≠ dexKey → k ≠ pflKey → k ∉ bs.map Pb.mkt → k ∉ sols.map RefreshSol.mkt →
        c'.accts k = c.accts k := by
  obtain ⟨c', d', f', st, cdb', hd', hf', da', rd', rh', hbs', -, hsols', sib', sl', fr'⟩ :=
    probe_and_refresh_full E bs sols cdb nd hd hf da hidx hb hsol
  exact ⟨c', d', f', st.1, cdb', hd', hf', da', rd', rh', hbs', hsols', sib', sl', fr'⟩

/-! ### 6. Req 2: Constructive `ClearDeadLeg` (`Op 13`) for Losing / Bankrupt Legs (`sf > 0`, `OI > 0`) -/

/-- Transaction account metas for `ClearDeadLeg` with read-only trailing sibling market accounts. -/
def trailMetas (dexKey mktKey pflKey : Pubkey) (trailing : List Pubkey) : List TxAccMeta :=
  op17Metas dexKey mktKey pflKey ++ trailing.map (fun k => ⟨k, false⟩)

@[simp] theorem trailMetas_length (dexKey mktKey pflKey : Pubkey) (trailing : List Pubkey) :
    (trailMetas dexKey mktKey pflKey trailing).length = 3 + trailing.length := by
  simp [trailMetas, op17Metas]
  omega

/-- Constructive transaction setup with trailing read-only market accounts (`trailing.length ≤ 8`). -/
theorem trailExitSetup {c : Chain} {dexKey mktKey pflKey : Pubkey} {trailing : List Pubkey}
    {ix : ByteArray} {d m f : ChainAcct} (pid : Pubkey) (packet : ix.size ≤ PACKET_DATA_SIZE)
    (htrLen : trailing.length ≤ 8) (keys : (dexKey :: mktKey :: pflKey :: trailing).Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (hTr : ∀ k ∈ trailing, ∃ a, c.accts k = some a ∧ a.data.size = Market.size.toNat) :
    LocalTxSetup c (trailMetas dexKey mktKey pflKey trailing) [] ix pid := by
  have hBound : (trailMetas dexKey mktKey pflKey trailing).length ≤ MAX_TX_ACCOUNTS :=
    Nat.le_trans (by
      simp [trailMetas_length]
      omega) (by decide : 11 ≤ MAX_TX_ACCOUNTS)
  refine LocalTxSetup.ofLookups (fun mMeta hmem a ha => ?_) hBound packet (by
    simpa [trailMetas, op17Metas, List.map_map, Function.comp_def] using keys)
  simp only [trailMetas, op17Metas, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.mem_map] at hmem
  rcases hmem with ((rfl | rfl | rfl) | ⟨k, hk, rfl⟩)
  · cases hd.symm.trans ha
    rw [size.1]
    decide
  · cases hm.symm.trans ha
    rw [size.2.1]
    decide
  · cases hf.symm.trans ha
    rw [size.2.2]
    decide
  · obtain ⟨a', ha', hsa⟩ := hTr k hk
    cases ha'.symm.trans ha
    rw [hsa]
    decide

private theorem leg_in_pfl {p : Ptr} (fspan : SpanValid p portfolioLayout.totalSize) {idx : UInt64}
    (hi : idx.toNat < 8) {x : Ptr} (hx : inSpan (Core.Kernels.legPtrAt p idx) Leg.size x) :
    inSpan p portfolioLayout.totalSize x := by
  have hf := portfolioLayout.frame_of_spanValid fspan
  have hNW := hf.noWrap
  have hBH : (portfolioLayout.arrBase p).toNat = p.toNat + portfolioLayout.hdr.size.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hxA := (portfolioLayout.tailFrame hf).inSpan_slotAddr_sub hi (by
    change inSpan (portfolioLayout.slotPtr p idx) portfolioLayout.stride x at hx
    rwa [portfolioLayout.slotPtr_eq_slotAddr] at hx)
  unfold inSpan at hxA ⊢
  rw [hBH, (portfolioLayout.tailFrame hf).totalBytes_toNat, portfolioLayout.totalSize_toNat] at *
  exact ⟨by omega, by omega⟩

theorem trail_wall_slots {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas [] ix pid n) (hn : 3 ≤ n)
    (ndD : b.nonDup ⟨0, by omega⟩ = true) (ndM : b.nonDup ⟨1, by omega⟩ = true)
    (ndF : b.nonDup ⟨2, by omega⟩ = true)
    (ds : Dex.size.toNat ≤ (b.acct ⟨0, by omega⟩).data.size)
    (ms : Market.size.toNat ≤ (b.acct ⟨1, by omega⟩).data.size)
    (fs : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨2, by omega⟩).data.size)
    {idx : UInt64} (idxLt : idx.toNat < 8) (fspan : SpanValid (b.dataPtr 2) portfolioLayout.totalSize)
    {x : UInt64} (hx : Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (Core.Kernels.legPtrAt (b.dataPtr 2) idx) x) :
    b.inDirtyDataSlots [0, 1, 2] x := by
  let d012 : List (Fin n) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
  have hd : dirtyData b d012 x := by
    rcases hx with h | h | h | h
    · exact in_dirtyData_base (dirty := d012) (i := ⟨0, by omega⟩) (by simp [d012]) ndD
        (Nat.le_trans ds (Nat.le_add_right ..)) h
    · exact in_dirtyData_base (dirty := d012) (i := ⟨1, by omega⟩) (by simp [d012]) ndM
        (Nat.le_trans ms (Nat.le_add_right ..)) h
    · exact in_dirtyData_base (dirty := d012) (i := ⟨2, by omega⟩) (by simp [d012]) ndF
        (Nat.le_trans (by decide) (Nat.le_trans fs (Nat.le_add_right ..))) h
    · exact in_dirtyData_base (dirty := d012) (i := ⟨2, by omega⟩) (by simp [d012]) ndF
        (Nat.le_trans fs (Nat.le_add_right ..)) (leg_in_pfl fspan idxLt h)
  rcases hd with ⟨i, hi, ndI, hxI⟩
  exact ⟨i, by simpa only [d012, List.map_cons, List.map_nil] using hi, ndI, hxI⟩

/-- Trailing market metadata for `trailExitFacts`. -/
structure TrailMktInfo (pid : Pubkey) (c : Chain) (k : Pubkey) : Prop where
  acct : ∃ a, c.accts k = some a ∧ a.owner = pid ∧ a.data.size = Market.size.toNat ∧
    (Market.readBytes a.data).magic = MAGIC_MARKET

private theorem parseNumAccounts_of_bundle {c : Chain} {metas : List TxAccMeta} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas [] ix pid n) (hn : metas.length = n) :
    b.sPre.readU64 ACC_MEM_LO = UInt64.ofNat n := by
  have hP := TxBuilderAuto.parseIxOnly_ok b
  unfold LeanSVM.Input.parseIxOnly LeanSVM.Input.numAccounts LeanSVM.Input.skipAccounts at hP
  obtain ⟨r, _, h1, h2⟩ := (bind_ok_iff ..).mp hP
  obtain ⟨hr, rfl⟩ := (rawLoadU64_ok_iff ..).mp h1
  obtain ⟨_, _, _, h3⟩ := (bind_ok_iff ..).mp h2
  obtain ⟨_, _, _, h4⟩ := (bind_ok_iff ..).mp h3
  obtain ⟨hp, _⟩ := (pure_ok_iff ..).mp h4
  rw [← hr, (Prod.mk.inj hp).1.symm, hn]

private theorem accMem_readU64_outside_dirty012 {c : Chain} {metas : List TxAccMeta} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas [] ix pid n) (hn : 3 ≤ n)
    (hmLen : metas.length = n)
    (ndD : b.nonDup ⟨0, by omega⟩ = true) (ndM : b.nonDup ⟨1, by omega⟩ = true)
    (ndF : b.nonDup ⟨2, by omega⟩ = true)
    {s : SvmState} (fr : MemStackOr b.sPre s (b.inDirtyDataSlots [0, 1, 2])) :
    s.readU64 ACC_MEM_LO = b.sPre.readU64 ACC_MEM_LO := by
  have hOut := fr.readU64_outside (⟨by decide, by decide⟩ : SpanValid ACC_MEM_LO 8) (off := 0) (by decide)
    (fun x hx ⟨i, hi, _, hxI⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      have hNdI : b.nonDup i = true := by
        rcases hi with h | h | h
        · exact (Fin.ext h : i = ⟨0, by omega⟩) ▸ ndD
        · exact (Fin.ext h : i = ⟨1, by omega⟩) ▸ ndM
        · exact (Fin.ext h : i = ⟨2, by omega⟩) ▸ ndF
      have hInfo := b.slot_info hNdI
      have hSlotEq : (b.slotPtr i.val).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs i.val :=
        b.validInput.accPtr_toNat (by
          rw [TxSlotBundle.specs, txAccSpecs_length, hmLen]
          omega)
      have hDa := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by
        have := hInfo.2.1
        omega)
      rcases hx with ⟨hxLo, hxHi⟩
      rw [u64_add_0] at hxLo hxHi
      have hxDa := hxI.1
      change (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 at hDa
      change x.toNat < ACC_MEM_LO.toNat + 8 at hxHi
      omega)
  simpa only [u64_add_0] using hOut

private theorem trail_key_at {c : Chain} {dexKey mktKey pflKey : Pubkey} {trailing : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c (trailMetas dexKey mktKey pflKey trailing) [] ix pid
      (trailMetas dexKey mktKey pflKey trailing).length)
    (r : Fin trailing.length) : b.key ⟨3 + r.val, by simp⟩ = trailing[r.val] := by
  change ((op17Metas dexKey mktKey pflKey ++
    trailing.map (fun k => ({ key := k, isWritable := false } : TxAccMeta)))[3 + r.val]'(by
      simp [op17Metas]
      omega)).key = trailing[r.val]
  rw [List.getElem_append_right (by simp [op17Metas])]
  simp [op17Metas]

private theorem trail_commit_readOnly (c : Chain) (dexKey mktKey pflKey : Pubkey) (trailing : List Pubkey)
    (t : SvmState) {key : Pubkey} (h1 : key ≠ dexKey) (h2 : key ≠ mktKey) (h3 : key ≠ pflKey) :
    (commitTx c (trailMetas dexKey mktKey pflKey trailing) [] t).accts key = c.accts key :=
  commitTx_readOnly_eq _ _ _ _ (by
    simp only [trailMetas, op17Metas, metaIsWritable, List.any_append, List.any_cons, List.any_nil,
      List.any_map, Bool.or_false, Function.comp_def]
    simp [beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm h3)])

/-- Pre-state reads, handler checks, trailing slot readbacks, and commit epilogue for `trailMetas`. -/
theorem trailExitFacts {c : Chain} {pid dexKey mktKey pflKey : Pubkey} {trailing : List Pubkey}
    {ix : ByteArray} {d m f : ChainAcct}
    (S : LocalTxSetup c (trailMetas dexKey mktKey pflKey trailing) [] ix pid)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    {idx : UInt64} (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey)
    (hTr : ∀ k ∈ trailing, TrailMktInfo pid c k) :
    let n := (trailMetas dexKey mktKey pflKey trailing).length
    let b : TxSlotBundle c (trailMetas dexKey mktKey pflKey trailing) [] ix pid n := S.slots
    PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧
    (∀ i : Fin n, b.nonDup i = true) ∧
    (∀ r : Fin trailing.length, b.key ⟨3 + r.val, by simp [n]⟩ = trailing[r.val]) ∧
    b.sPre.readU64 ACC_MEM_LO = UInt64.ofNat n ∧
    (∀ (next : SolanaM Unit) t, next b.sPre = .ok () t →
      ((do AccountView.requireWritable (b.slotPtr 0)
           AccountView.requireWritable (b.slotPtr 1)
           AccountView.requireWritable (b.slotPtr 2)
           checkOwnedMagic (b.slotPtr 0) b.progIdPtr Dex.size MAGIC_DEX PErr.invalidMagic
           checkOwnedMagic (b.slotPtr 1) b.progIdPtr Market.size MAGIC_MARKET PErr.invalidMagic
           checkOwnedMagic (b.slotPtr 2) b.progIdPtr PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic) >>= fun _ =>
        Market.require_dex (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch >>= fun _ =>
        PortfolioHeader.require_dex (b.dataPtr 2) (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch >>= fun _ =>
        next) b.sPre = .ok () t) ∧
    (∀ s, MemStackOr b.sPre s (fun _ => False) →
      Ctx s s (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (Core.Kernels.legPtrAt (b.dataPtr 2) idx)
        (Dex.readBytes d.data) (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx.toNat) ∧
      (∀ (next : UInt64 → SolanaM Unit) t, next idx s = .ok () t →
        withExitLeg (b.slotPtr 1) (b.slotPtr 2) next s = .ok () t)) ∧
    (∀ s, MemStackOr b.sPre s (b.inDirtyDataSlots [0, 1, 2]) →
      s.readU64 ACC_MEM_LO = UInt64.ofNat n ∧
      (∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88) ∧
      (∀ r : Fin trailing.length, ∀ a, c.accts trailing[r.val] = some a →
        Market.read s (b.dataPtr (3 + r.val)) = Market.readBytes a.data ∧
        readPubkey s (AccountView.ownerPtr (b.slotPtr (3 + r.val))) = readPubkey s b.progIdPtr ∧
        s.readU64 (b.slotPtr (3 + r.val) + ABI.accDataLenOffset) = Market.size) ∧
      readPubkey s (AccountView.ownerPtr (b.slotPtr 1)) = readPubkey s b.progIdPtr ∧
      s.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = Market.size ∧
      readPubkey s (AccountView.keyPtr (b.slotPtr 1)) = mktKey) ∧
    ∀ s t, MemStackOr b.sPre s (fun _ => False) →
      MemStackOr s t (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (Core.Kernels.legPtrAt (b.dataPtr 2) idx)) →
      ∀ {Q : ChainAcct → ChainAcct → ChainAcct → Prop}, (∀ d' m' f' : ChainAcct,
        Dex.readBytes d'.data = Dex.read t (b.dataPtr 0) → Market.readBytes m'.data = Market.read t (b.dataPtr 1) →
        PortfolioHeader.readBytes f'.data = PortfolioHeader.read t (b.dataPtr 2) →
        portfolioLayout.readSlotBytes f'.data idx.toNat = Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) idx) →
        (∀ j < 8, j ≠ idx.toNat → portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) →
        Q d' m' f') → let post := commitTx c (trailMetas dexKey mktKey pflKey trailing) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧ Q d' m' f') ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  intro n b
  have hn3 : 3 ≤ n := by simp [n, trailMetas_length]
  have hNd : ∀ i : Fin n, b.nonDup i = true := fun i => S.nonDup i
  have hKeysTr : ∀ r : Fin trailing.length, b.key ⟨3 + r.val, by simp [n]⟩ = trailing[r.val] :=
    fun r => trail_key_at b r
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have wr0 := S.metaWritable i0 rfl
  have wr1 := S.metaWritable i1 rfl
  have wr2 := S.metaWritable i2 rfl
  have ha0 : b.acct i0 = d := slot_acct b (i := i0) hd
  have ha1 : b.acct i1 = m := slot_acct b (i := i1) hm
  have ha2 : b.acct i2 = f := slot_acct b (i := i2) hf
  have facts (i : Fin n) := S.facts i i.isLt
  have ds : Dex.size.toNat ≤ (b.acct i0).data.size := ha0 ▸ Nat.le_of_eq size.1.symm
  have ms : Market.size.toNat ≤ (b.acct i1).data.size := ha1 ▸ Nat.le_of_eq size.2.1.symm
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct i2).data.size := ha2 ▸ Nat.le_of_eq size.2.2.symm
  have preD := (facts i0).readStruct (svm_codec Dex) ds
  have preM := (facts i1).readStruct (svm_codec Market) ms
  have preF := (facts i2).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    ⟨(facts i0).spanValid ds, (facts i1).spanValid ms, (facts i2).spanValid fs,
      b.lift_disj_data (i := i0) (j := i1) (by simp [Fin.ext_iff, i0, i1]) (hNd i0) (hNd i1) ds ms,
      b.lift_disj_data (i := i0) (j := i2) (by simp [Fin.ext_iff, i0, i2]) (hNd i0) (hNd i2) ds fs,
      b.lift_disj_data (i := i1) (j := i2) (by simp [Fin.ext_iff, i1, i2]) (hNd i1) (hNd i2) ms fs⟩
  have leg {s : SvmState} (fr : MemStackOr b.sPre s (fun _ => False)) (j : UInt64) (hj : j.toNat < 8) :
      portfolioLayout.readSlot s (b.dataPtr 2) j = portfolioLayout.readSlotBytes f.data j.toNat := by
    refine (leg_read_of_frame pf.vp hj fr).trans ?_
    rw [← ha2]
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat] using!
      S.readArray i2 legLayout portfolioLayout.elem fs (by decide) (j := j.toNat) hj
  refine ⟨pf, hNd, hKeysTr, parseNumAccounts_of_bundle b rfl, fun next t tail =>
    bind_step (a := ()) (t := b.sPre)
      (bind_step (writable b (i := i0) (hNd i0) wr0) (bind_step (writable b (i := i1) (hNd i1) wr1)
        (bind_step (writable b (i := i2) (hNd i2) wr2)
          (bind_step (owned_magic b (i := i0) (hNd i0) hd owner.1 size.1 (by decide) magic.1 (err := PErr.invalidMagic))
            (bind_step (owned_magic b (i := i1) (hNd i1) hm owner.2.1 size.2.1 (by decide) magic.2.1
                (err := PErr.invalidMagic))
              (owned_magic b (i := i2) (hNd i2) hf owner.2.2 size.2.2 (by decide) magic.2.2
                (err := PErr.invalidMagic)))))))
      (bind_step (a := ()) (t := b.sPre)
        ((Market.require_dex_ok_iff ..).mpr
          ⟨(congrArg Market.dex (ha1 ▸ preM)).trans (linked.1.trans (facts i0).key.symm), rfl⟩)
        (bind_step (a := ()) (t := b.sPre)
          ((PortfolioHeader.require_dex_ok_iff ..).mpr
            ⟨(congrArg PortfolioHeader.dex (ha2 ▸ preF)).trans (linked.2.trans (facts i0).key.symm), rfl⟩)
          tail)),
    ?_, ?_, fun s t fr wall Q finish => ?_⟩
  · intro s fr
    have mkey : readPubkey s (AccountView.keyPtr (b.slotPtr 1)) = mktKey := by
      have eq := fr.readPubkey_outside (facts i1).keySpan (off := 0) (by decide) (by simp)
      rw [u64_add_0] at eq
      exact eq.trans (facts i1).key
    have stable := Ctx.stackOnly (s0 := b.sPre)
      ⟨ha0 ▸ preD, ha1 ▸ preM, ha2 ▸ preF, leg (MemStackOr.refl _ _) idx idxLt, MemStackOr.refl _ _⟩
      (pf.leg idxLt) fr
    refine ⟨⟨stable.rd, stable.rm, stable.rh, stable.rl, MemStackOr.refl _ _⟩, fun next t tail => ?_⟩
    unfold withExitLeg
    exact bind_step (fieldRun Market.marketId stable.rm)
      (bind_step (find_leg_from_slots idxLt (leg fr) first ⟨target.1, target.2.1⟩)
        (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt)))
          (bind_step ((Leg.require_market_ok_iff ..).mpr
            ⟨(congrArg Leg.market stable.rl).trans (target.2.2.trans mkey.symm), rfl⟩) tail)))
  · intro s fr
    have hHdr : ∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88 := fun i =>
      b.hdr_unchanged_of_inDirtyDataSlots (dirty := [0, 1, 2]) fr (hNd i)
    have hPidS : readPubkey s b.progIdPtr = pid := bundle_progId_stable b fr (hNd i0)
    have h1Info := b.slot_hdr_info_of_unchanged (hNd i1) (hHdr i1)
    refine ⟨(accMem_readU64_outside_dirty012 b hn3 rfl (hNd i0) (hNd i1) (hNd i2) fr).trans
        (parseNumAccounts_of_bundle b rfl),
      hHdr, fun r a ha => ?_, h1Info.2.1.trans (by rw [ha1, owner.2.1, hPidS]),
      h1Info.2.2.1.trans (by
        rw [ha1, size.2.1]
        rfl), h1Info.1⟩
    let ir : Fin n := ⟨3 + r.val, by simp [n]⟩
    obtain ⟨a', ha', haOwn, haSz, -⟩ := (hTr trailing[r.val] (List.getElem_mem r.isLt)).acct
    cases ha'.symm.trans ha
    have hAcctR : b.acct ir = a := slot_acct b (i := ir) ((hKeysTr r).symm ▸ ha')
    have hUnch := b.slot_unchanged_of_memStackOr (fr.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
      (hNd ir) (by
        simp [ir]
        omega)
    have hSlInfo := b.slot_hdr_info_of_unchanged (hNd ir) (hHdr ir)
    have hSzR : Market.size.toNat ≤ (b.acct ir).data.size := hAcctR.symm ▸ Nat.le_of_eq haSz.symm
    exact ⟨(Market.read_eq_of_mem_agree ((facts ir).spanValid hSzR) fun x hx =>
        hUnch.2 x (by
          rw [hAcctR, haSz, UInt64.ofNat_toNat]
          exact hx)).trans (((facts ir).readStruct (svm_codec Market) hSzR).trans (by rw [hAcctR])),
      hSlInfo.2.1.trans (by rw [hAcctR, haOwn, hPidS]),
      hSlInfo.2.2.1.trans (by
        rw [hAcctR, haSz]
        rfl)⟩
  · have writes : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]) :=
      WireAuto.MemStackOr.stack_then fr (wall.weaken fun _ =>
        trail_wall_slots b hn3 (hNd i0) (hNd i1) (hNd i2) ds ms fs idxLt pf.vp)
    have r0 := fwd_commitTx_readback (b := b) (written := [i0, i1, i2]) writes (S.writableSlot (i := i0) wr0)
    have r1 := fwd_commitTx_readback (b := b) (written := [i0, i1, i2]) writes (S.writableSlot (i := i1) wr1)
    have r2 := fwd_commitTx_readback (b := b) (written := [i0, i1, i2]) writes (S.writableSlot (i := i2) wr2)
    let post := commitTx c (trailMetas dexKey mktKey pflKey trailing) [] t
    have fSlots (j : Nat) (hj : j < 8) : portfolioLayout.readSlotBytes (post.acctOrEmpty (b.key i2)).data j =
        Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) :=
      (TypedArrayAuto.StructArrayLens.slotReadback_codec (L := legLayout) portfolioLayout.elem r2 fs
        (by decide) hj).symm
    refine ⟨⟨_, _, _, r0.lookup, r1.lookup, r2.lookup,
      r0.owner_eq.trans (ha0 ▸ owner.1), r1.owner_eq.trans (ha1 ▸ owner.2.1), r2.owner_eq.trans (ha2 ▸ owner.2.2),
      r0.data_size_eq.trans (by rw [ha0]), r1.data_size_eq.trans (by rw [ha1]), r2.data_size_eq.trans (by rw [ha2]),
      finish _ _ _ (r0.readStruct (svm_codec Dex) ds) (r1.readStruct (svm_codec Market) ms)
        (r2.readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs))
        (by rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat])
        (fun j hj hne => by
          have hjn := legLayout.ofNat_toNat_of_lt hj
          rw [fSlots j hj, op17_other_leg pf idxLt (by omega)
            (fun e => hne (hjn.symm.trans (congrArg UInt64.toNat e))) wall]
          simpa only [hjn] using! leg fr (UInt64.ofNat j) (by omega))⟩,
      fun _ h1 h2 h3 => trail_commit_readOnly c dexKey mktKey pflKey trailing t h1 h2 h3⟩

private theorem verifyLegMktFresh_stepFrame {pflData lp freshCtx curSlot : UInt64} {s s' : SvmState}
    (h : Core.Kernels.verifyLegMktFresh pflData lp freshCtx curSlot false s = .ok () s')
    (hSp : StackRoom s 24) :
    AccountFrameAuto.StepFrame (fun _ => False) 24 s s' := by
  unfold Core.Kernels.verifyLegMktFresh Core.Kernels.verifyLegFreshAgainstMkt at h
  svm_symexec +split h using [TypedTradeAndLiqSpecs.findMktInArrLoop_pure,
    TypedTradeAndLiqSpecs.findMktInTrailLoop_readback, Core.Kernels.effQtyCeil, margin_frame, ceilSat_frame]
  all_goals
    subst_vars
    first
    | exact (by svm_step_compose)
    | exact AccountFrameAuto.StepFrame.refl _ _ _

private theorem findMktInArrLoop_hit0 {mktArr lpKey mkt : Ptr} {s : SvmState}
    (hEntry : s.readU64 mktArr = mkt)
    (hMatch : readPubkey s (AccountView.keyPtr mkt) = readPubkey s lpKey) :
    Core.Kernels.findMktInArrLoop mktArr lpKey 0 1 s = .ok mkt s := by
  rw [Core.Kernels.findMktInArrLoop, dite_eq_left (by decide), show (0 : UInt64) * 8 = 0 from rfl]
  exact bind_step ((loadU64_ok_iff (v := mkt) ..).mpr ⟨by simp [hEntry], rfl⟩)
    (bind_step ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hMatch).symm, rfl⟩) rfl)

private theorem findMktInArrLoop_miss0 {mktArr lpKey mkt : Ptr} {s : SvmState}
    (hEntry : s.readU64 mktArr = mkt)
    (hNe : readPubkey s (AccountView.keyPtr mkt) ≠ readPubkey s lpKey) :
    Core.Kernels.findMktInArrLoop mktArr lpKey 0 1 s = .ok 0 s := by
  rw [Core.Kernels.findMktInArrLoop, dite_eq_left (by decide), show (0 : UInt64) * 8 = 0 from rfl]
  refine bind_step ((loadU64_ok_iff (v := mkt) ..).mpr ⟨by simp [hEntry], rfl⟩)
    (bind_step ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false hNe).symm, rfl⟩) ?_)
  rw [Core.Kernels.findMktInArrLoop, dite_eq_right (by decide)]
  rfl

private theorem verifyLegMktFresh_prefix {p lp ctx pid arr ts tc curSlot : Ptr} {s s' : SvmState}
    (hCtx : s.readU64 ctx = pid ∧ s.readU64 (ctx + 8) = arr ∧ s.readU64 (ctx + 16) = 1 ∧
      s.readU64 (ctx + 24) = ts ∧ s.readU64 (ctx + 32) = tc)
    (hBody : (do
      let m1 ← Core.Kernels.findMktInArrLoop arr (lp + Leg.marketOff) 0 1
      let mkt ← if m1 != 0 then pure m1
        else if tc > 0 then Core.Kernels.findMktInTrailLoop ts (lp + Leg.marketOff) tc else pure 0
      SolanaM.require (mkt != 0) PErr.stalePortfolioLeg
      Core.Kernels.verifyLegFreshAgainstMkt p lp mkt pid curSlot false) s = .ok () s') :
    Core.Kernels.verifyLegMktFresh p lp ctx curSlot false s = .ok () s' := by
  unfold Core.Kernels.verifyLegMktFresh
  refine bind_step ((loadU64_ok_iff (v := pid) ..).mpr ⟨by simp [Core.Kernels.FreshCtx.progIdOff, hCtx.1], rfl⟩)
    (bind_step ((loadU64_ok_iff (v := arr) ..).mpr ⟨by simp [Core.Kernels.FreshCtx.mktArrOff, hCtx.2.1], rfl⟩)
    (bind_step ((loadU64_ok_iff (v := 1) ..).mpr ⟨by simp [Core.Kernels.FreshCtx.nArrOff, hCtx.2.2.1], rfl⟩)
    (bind_step ((loadU64_ok_iff (v := ts) ..).mpr ⟨by simp [Core.Kernels.FreshCtx.trailStartOff, hCtx.2.2.2.1], rfl⟩)
    (bind_step ((loadU64_ok_iff (v := tc) ..).mpr ⟨by simp [Core.Kernels.FreshCtx.trailCntOff, hCtx.2.2.2.2], rfl⟩)
      ?_))))
  rw [ite_eq_left (by decide)]
  exact hBody

private theorem slotPtr_ne_zero {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas [] ix pid n) {i : Fin n} (hnd : b.nonDup i = true) : b.slotPtr i.val ≠ 0 := by
  intro h0
  have hLo := (b.slot_info hnd).1
  have hPos : (b.slotPtr i.val).toNat = 0 := congrArg UInt64.toNat h0
  have : 0 < ACC_MEM_LO.toNat := by decide
  omega

/-- Freshness witness for an active open sibling leg `j ≠ idx` (in a trailing market) during `ClearDeadLeg`. -/
structure SiblingFresh (c : Chain) (mktKey : Pubkey) (trailing : List Pubkey)
    (H : PortfolioHeader) (L : Leg) : Prop where
  idxTr : ∃ r : Fin trailing.length, L.market = trailing[r.val]
  neMkt : L.market ≠ mktKey
  stamped : L.lastRefreshSlot = c.slot
  kind : ∀ m', c.accts L.market = some m' →
    let M' := Market.readBytes m'.data
    (L.bankruptMark = 0 ∧ L.entryK = kSideOf L M' ∧ (M'.lastOracleSlot ≠ c.slot ∨ L.postOracle = 1) ∧
      L.cachedMm.toNat = newMarginNat L M' M'.mmBps ∧
      (effNat L M' * M'.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat L M') M'.markPrice.toNat M'.mmBps.toNat +
        adlDustNat (effNat L M') (if L.side = SIDE_LONG then M'.oiLong else M'.oiShort).toNat
          (if L.side = SIDE_LONG then M'.rawBasisLong else M'.rawBasisShort).toNat < 2 ^ 64) ∨
    (L.bankruptMark ≠ 0 ∧ kSideOf L M' < L.entryK ∧
      L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < (lossOf L M').toNat)

private theorem verifyLegMktFresh_mem {p lp ctx arr : Ptr} {mktKey : Pubkey} {trailing : List Pubkey}
    {s : SvmState} {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas [] ix pid n)
    (hLen : n = 3 + trailing.length) (hmLen : metas.length = n)
    (hNd : ∀ i : Fin n, b.nonDup i = true)
    (hKeys : ∀ r : Fin trailing.length, b.key ⟨3 + r.val, by omega⟩ = trailing[r.val])
    (hTrailNd : trailing.Nodup) (hTr : ∀ k ∈ trailing, TrailMktInfo pid c k)
    (hMktKey : readPubkey s (AccountView.keyPtr (b.slotPtr 1)) = mktKey)
    (hHdr : ∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hTra : ∀ r : Fin trailing.length, ∀ a, c.accts trailing[r.val] = some a →
      Market.read s (b.dataPtr (3 + r.val)) = Market.readBytes a.data ∧
      readPubkey s (AccountView.ownerPtr (b.slotPtr (3 + r.val))) = readPubkey s b.progIdPtr ∧
      s.readU64 (b.slotPtr (3 + r.val) + ABI.accDataLenOffset) = Market.size)
    (hCtx : s.readU64 ctx = b.progIdPtr ∧ s.readU64 (ctx + 8) = arr ∧
      s.readU64 (ctx + 16) = 1 ∧
      s.readU64 (ctx + 24) = (if 0 < trailing.length then b.slotPtr 3 else 0) ∧
      s.readU64 (ctx + 32) = UInt64.ofNat trailing.length ∧
      s.readU64 arr = b.slotPtr 1)
    {L : Leg} {H : PortfolioHeader}
    (hvL : SpanValid lp Leg.size) (hvH : SpanValid p PortfolioHeader.size)
    (hL : Leg.read s lp = L) (hH : PortfolioHeader.read s p = H)
    (hSib : SiblingFresh c mktKey trailing H L) (hNeM : L.market ≠ mktKey)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hSp : StackRoom s 24) :
    ∃ s', Core.Kernels.verifyLegMktFresh p lp ctx c.slot false s = .ok () s' ∧
      AccountFrameAuto.StepFrame (fun _ => False) 24 s s' := by
  obtain ⟨r, hrEq⟩ := hSib.idxTr
  obtain ⟨a, ha, -, -, haMag⟩ := (hTr trailing[r.val] (List.getElem_mem r.isLt)).acct
  obtain ⟨hMr, hOwnR, hLenR⟩ := hTra r a ha
  have hLpKey : readPubkey s (lp + Leg.marketOff) = trailing[r.val] :=
    (congrArg Leg.market hL).trans hrEq
  have hArr := findMktInArrLoop_miss0 (lpKey := lp + Leg.marketOff) hCtx.2.2.2.2.2 (by
    rw [hMktKey, hLpKey, ← hrEq]
    exact Ne.symm hNeM)
  have hLen64 := b.validInput.lenLt64
  rw [TxSlotBundle.specs, txAccSpecs_length, hmLen, hLen] at hLen64
  have hTrPos : 0 < trailing.length := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hrPos : (0 : UInt64) < UInt64.ofNat trailing.length := u64_ofNat_pos hTrPos (by omega)
  have hTrLoop := findMktInTrailLoop_mem trailing hLen hmLen hNd hHdr hKeys hTrailNd (lp + Leg.marketOff) r hLpKey
  have hSlNe0 := slotPtr_ne_zero b (hNd ⟨3 + r.val, by omega⟩)
  obtain ⟨s', hVf⟩ : ∃ s',
      Core.Kernels.verifyLegFreshAgainstMkt p lp (b.slotPtr (3 + r.val)) b.progIdPtr c.slot false s = .ok () s' := by
    rcases hSib.kind a (hrEq ▸ ha) with ⟨hbk, hK, hOrac, hCm, hE1, hDm⟩ | ⟨hbk, hLt, hAv⟩
    · obtain ⟨s', run, _, _⟩ := verifyLegFreshAgainstMkt_solvent_exists p lp (b.slotPtr (3 + r.val)) b.progIdPtr c.slot
        hvL hL hMr hOwnR hLenR haMag hs hr hbk hK hOrac hCm hSp hE1 hDm
      exact ⟨s', run⟩
    · obtain ⟨s', run, _, _⟩ := verifyLegFreshAgainstMkt_bankrupt_exists p lp
        (b.slotPtr (3 + r.val)) b.progIdPtr c.slot hvL hvH hL hMr hH hOwnR hLenR haMag hbk hLt hAv hSp
      exact ⟨s', run⟩
  have hRun : Core.Kernels.verifyLegMktFresh p lp ctx c.slot false s = .ok () s' := by
    refine verifyLegMktFresh_prefix ⟨hCtx.1, hCtx.2.1, hCtx.2.2.1, hCtx.2.2.2.1.trans (ite_eq_left hTrPos),
      hCtx.2.2.2.2.1⟩ (bind_step hArr ?_)
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_left hrPos]
    exact bind_step hTrLoop (bind_step (guard (bne_iff_ne.mpr hSlNe0)) hVf)
  exact ⟨s', hRun, verifyLegMktFresh_stepFrame hRun hSp⟩

private theorem sync_flat_zero_run {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (_hSp : StackRoom s 40)
    (hFlat : L.side = SIDE_FLAT) (_hRaw : L.rawBasis = 0)
    (hLock : L.lockedMm = 0) (_hCap : H.capital = 0) :
    ∃ s', Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
                 totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0 }
        { L with cachedMm := 0, cachedIm := 0, lastRefreshSlot := curSlot, bankruptMark := 0
                 postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 } := by
  obtain ⟨sPO, spPO, cPO, hW⟩ := sync_write_cache (pf.leg hi) c curSlot
    (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0)
    (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) 0 0
  refine ⟨sPO, ?_, spPO, cPO⟩
  unfold Core.Kernels.syncLegMargins
  refine bind_step (fieldRun Leg.cachedMm c.rl) (bind_step (fieldRun Leg.cachedIm c.rl)
    (bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
      (bind_step (load_sideSel s m L.side Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort
          (congrArg Market.oiLong c.rm) (congrArg Market.oiShort c.rm))
        (bind_step (load_sideSel s m L.side Market.rawBasisLongOff Market.rawBasisShortOff
            M.rawBasisLong M.rawBasisShort (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm))
          ?_)))))
  have hBneFlat : (L.side != SIDE_FLAT) = false := by
    rw [hFlat]
    decide
  simp only [hBneFlat, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hAdd0 (x : UInt64) : x.toNat + (0 : UInt64).toNat < 2 ^ 64 := by
    rw [UInt64.toNat_zero, Nat.add_zero]
    exact UInt64.toNat_lt _
  refine bind_step rfl (bind_step (fieldRun Market.markPrice c.rm) (bind_step (fieldRun Market.minMm c.rm)
    (bind_step (fieldRun Market.mmBps c.rm) (bind_step rfl (bind_step (fieldRun Market.imBps c.rm) (bind_step rfl
      (bind_step (fieldRun PortfolioHeader.totalMm c.rh) (bind_step (fieldRun PortfolioHeader.totalIm c.rh)
        (bind_step (checkedAdd64_succeeds _ 0 s (hAdd0 _))
          (bind_step (checkedAdd64_succeeds _ 0 s (hAdd0 _)) ?_))))))))))
  rw [UInt64.add_zero, UInt64.add_zero]
  refine hW _ () sPO (bind_step (fieldRun Leg.lockedMm cPO.rl) ?_)
  rw [hLock, ite_eq_right (by decide), ite_eq_right (by decide)]
  rfl

private theorem u64_not_lt_zero (x : UInt64) : ¬ (x < 0) :=
  fun h => Nat.not_lt_zero _ (UInt64.toNat_zero ▸ UInt64.lt_iff_toNat_lt.mp h)

private theorem lockRebal_zero_cap (nM tl : UInt64) : lockRebal 0 nM 0 tl = (0, 0, tl) := by
  unfold lockRebal
  rw [ite_eq_right (u64_not_lt_zero nM)]
  by_cases h : nM > 0
  · rw [ite_eq_left h, show minU (nM - 0) 0 = 0 from ite_eq_right (u64_not_lt_zero _)]
    exact ite_eq_right (by decide)
  · rw [ite_eq_right h]

private theorem freshSetup_fields (p1 p2 ts tc arr ctx : UInt64) (sA : SvmState)
    (hArr : arr = sA.stackSp - 8) (hCtx : ctx = arr - 40)
    (hSpLo : 56 ≤ sA.stackSp.toNat) (hSpHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hArrToNat : arr.toNat = sA.stackSp.toNat - 8) (hCtxToNat : ctx.toNat = sA.stackSp.toNat - 48) :
    let sCtx := freshSetupState p1 p2 ts tc sA
    sCtx.readU64 ctx = p2 ∧ sCtx.readU64 (ctx + 8) = arr ∧ sCtx.readU64 (ctx + 16) = 1 ∧
      sCtx.readU64 (ctx + 24) = ts ∧ sCtx.readU64 (ctx + 32) = tc ∧
      sCtx.readU64 arr = p1 := by
  have hStkHiCap : STACK_MEM_HI.toNat + 8 ≤ 2 ^ 64 := by decide
  have off (n : UInt64) (hn : n.toNat ≤ 40) : (ctx + n).toNat = ctx.toNat + n.toNat :=
    u64_add_toNat_noWrap (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have disj {st : SvmState} {v x y : UInt64} (hx : x.toNat ≤ 32 := by decide) (hy : y.toNat ≤ 40 := by decide)
      (ne : x.toNat + 8 ≤ y.toNat ∨ y.toNat + 8 ≤ x.toNat := by decide) :
      (st.writeU64 (ctx + x) v).readU64 (ctx + y) = st.readU64 (ctx + y) :=
    readU64_writeU64_disjoint_span st (ctx + x) (ctx + y) v (by
      rw [off x (by omega)]
      omega) (by
      rw [off y hy]
      omega) (by
      unfold spansDisjoint
      rw [off x (by omega), off y hy, h8]
      omega)
  have r0 {st : SvmState} {v x : UInt64} (hx : x.toNat ≤ 32 := by decide) (ne : 8 ≤ x.toNat := by decide) :
      (st.writeU64 (ctx + x) v).readU64 ctx = st.readU64 ctx := by
    simpa only [u64_add_0] using disj (st := st) (v := v) (x := x) (y := 0) hx (by decide) (Or.inr ne)
  have s0 {st : SvmState} {v y : UInt64} (hy : y.toNat ≤ 40 := by decide) (ne : 8 ≤ y.toNat := by decide) :
      (st.writeU64 ctx v).readU64 (ctx + y) = st.readU64 (ctx + y) := by
    simpa only [u64_add_0] using disj (st := st) (v := v) (x := 0) (y := y) (by decide) hy (Or.inl ne)
  have arrEq : arr = ctx + 40 := UInt64.toNat_inj.mp (by
    rw [off 40 (by decide)]
    change arr.toNat = ctx.toNat + 40
    omega)
  dsimp only [freshSetupState]
  rw [← hArr, ← hCtx]
  refine ⟨by rw [r0, r0, r0, r0, SvmState.readU64_writeU64_same],
    by rw [disj, disj, disj, SvmState.readU64_writeU64_same],
    by rw [disj, disj, SvmState.readU64_writeU64_same],
    by rw [disj, SvmState.readU64_writeU64_same], SvmState.readU64_writeU64_same ..,
    by
      rw [arrEq, disj, disj, disj, disj, s0, ← arrEq]
      exact SvmState.readU64_writeU64_same ..⟩

private theorem legWrites_wall {d m p lp : Ptr} {s t : SvmState}
    (writes : StructMemWrites lp [⟨0, Leg.size⟩] s t) :
    MemStackOr s t (Op17Wall d m p lp) := MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
  cases List.mem_singleton.mp hg
  exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) writes

private theorem freshSetup_bind_run (accLo p0 p1 p2 pid ts tc n curSlot : UInt64)
    (sA sEnd sFin : SvmState) (k : SolanaM Unit)
    (hNum : LeanSVM.Input.numAccounts accLo sA = .ok n sA)
    (hTc : (if n > 3 then n - 3 else 0) = tc)
    (hNextPos : tc > 0 → AccountView.nextCursor p2
        (({ sA with stackSp := sA.stackSp - 8 }).writeU64 (sA.stackSp - 8) p1) =
      .ok ts (({ sA with stackSp := sA.stackSp - 8 }).writeU64 (sA.stackSp - 8) p1))
    (hNextNeg : ¬ (tc > 0) → ts = 0)
    (hLoop : Core.Kernels.checkAllLegsFreshLoop p0 (freshSetupState p1 pid ts tc sA).stackSp curSlot 0 false
        (freshSetupState p1 pid ts tc sA) = .ok () sEnd)
    (hk : k sEnd = .ok () sFin) :
    (do let n ← LeanSVM.Input.numAccounts accLo
        let mktArr ← stackAlloc 8
        storeU64 mktArr 0 p1
        let tc := if n > 3 then n - 3 else 0
        let ts ← if tc > 0 then AccountView.nextCursor p2 else pure 0
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 pid
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 ts
        storeU64 freshCtx 32 tc
        Core.Kernels.checkAllLegsFreshLoop p0 freshCtx curSlot 0 false
        k) sA = .ok () sFin := by
  let a := sA.stackSp - 8
  let s1 := { sA with stackSp := a }.writeU64 a p1
  have hTs : (if tc > 0 then AccountView.nextCursor p2 else pure 0) s1 = .ok ts s1 := by
    by_cases htcPos : tc > 0
    · rw [ite_eq_left htcPos]
      exact hNextPos htcPos
    · rw [ite_eq_right htcPos, hNextNeg htcPos]
      rfl
  have hSp1 : s1.stackSp = a := by simp only [s1, writeU64_stackSp]
  have hAlloc2 : stackAlloc 40 s1 = .ok (a - 40) { s1 with stackSp := a - 40 } :=
    (stackAlloc_ok_iff 40 (a - 40) s1 { s1 with stackSp := a - 40 }).mpr ⟨by
      rw [hSp1]
      rfl, rfl⟩
  refine bind_step hNum (bind_step ((stackAlloc_ok_iff 8 a sA _).mpr ⟨rfl, rfl⟩)
    (bind_step ((storeU64_ok_iff a 0 p1 () _ _).mpr (by rw [u64_add_0])) ?_))
  dsimp only
  rw [hTc]
  let s3 := ({ s1 with stackSp := a - 40 }).writeU64 ((a - 40) + 0) pid
  let s4 := s3.writeU64 ((a - 40) + 8) a
  let s5 := s4.writeU64 ((a - 40) + 16) 1
  let s6 := s5.writeU64 ((a - 40) + 24) ts
  let s7 := s6.writeU64 ((a - 40) + 32) tc
  refine HandlerStepAuto.step_if_bind (bind_step hTs (bind_step hAlloc2
    (bind_step ((storeU64_ok_iff (a - 40) 0 pid () _ s3).mpr rfl)
    (bind_step ((storeU64_ok_iff (a - 40) 8 a () s3 s4).mpr rfl)
    (bind_step ((storeU64_ok_iff (a - 40) 16 1 () s4 s5).mpr rfl)
    (bind_step ((storeU64_ok_iff (a - 40) 24 ts () s5 s6).mpr rfl)
    (bind_step ((storeU64_ok_iff (a - 40) 32 tc () s6 s7).mpr rfl) ?_)))))))
  have hCtxSp : (freshSetupState p1 pid ts tc sA).stackSp = a - 40 := by
    simp only [freshSetupState, writeU64_stackSp, a]
  have hEq : s7 = freshSetupState p1 pid ts tc sA := by
    simp only [freshSetupState, s7, s6, s5, s4, s3, s1, a, u64_add_0]
  rw [hEq, ← hCtxSp]
  exact bind_step hLoop hk

private theorem lt_of_shortfall_pos {L : Leg} {M : Market} {H : PortfolioHeader}
    (hSf : 0 < (shortfallOf L M H).toNat) :
    L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < (lossOf L M).toNat := by
  have := shortfallOf_toNat L M H
  omega

private theorem readU64_of_belowBound {ctx : Ptr} {sCtx t : SvmState}
    (hBelow : SymExec.MemBelowBoundOr ctx.toNat sCtx t (fun _ => False))
    {p : Ptr} (hp1 : ctx.toNat ≤ p.toNat) (hp2 : p.toNat + 8 ≤ 2 ^ 64) :
    t.readU64 p = sCtx.readU64 p :=
  readU64_eq_of_mem_agree hp2 fun x hx => hBelow x fun hlt =>
    hlt.elim (fun h => absurd (Nat.lt_of_lt_of_le h hp1) (Nat.not_lt.mpr hx.1)) False.elim

private theorem op13_tc_eq {m : Nat} (hm : m ≤ 8) :
    (if UInt64.ofNat (3 + m) > 3 then UInt64.ofNat (3 + m) - 3 else 0) = UInt64.ofNat m := by
  have hNn : (UInt64.ofNat (3 + m)).toNat = 3 + m := u64_ofNat_toNat_of_lt (by omega)
  have h3 : (3 : UInt64).toNat = 3 := rfl
  by_cases hp : 0 < m
  · have hgt : UInt64.ofNat (3 + m) > 3 := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rw [ite_eq_left hgt]
    have h := u64_ofNat_sub_eq (a := 3 + m) (b := 3) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at h
    exact h
  · have hm0 : m = 0 := by omega
    subst hm0
    rw [ite_eq_right (fun h => by
      have := UInt64.lt_iff_toNat_lt.mp h
      omega)]
    rfl

private theorem op13_unpack3 {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas [] ix pid n) (hn : 3 ≤ n) (hNd : ∀ i : Fin n, b.nonDup i = true) :
    Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.ixSlice, b.progIdPtr) b.sPre :=
  bind_step (fwd_unpack3 b _ hn fun j hj => match j with
    | ⟨0, _⟩ => hNd ⟨0, by omega⟩
    | ⟨1, _⟩ => hNd ⟨1, by omega⟩
    | ⟨2, _⟩ => hNd ⟨2, by omega⟩
    | ⟨k + 3, _⟩ => absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 k))).run rfl

private theorem fresh_step_next {ctx : Ptr} {sCtx t u : SvmState} {j : UInt64}
    (hLe : t.stackSp.toNat ≤ ctx.toNat)
    (hBelow : SymExec.MemBelowBoundOr ctx.toNat sCtx t (fun _ => False))
    (hRoom : StackRoom t (56 + (8 - j.toNat) * 24)) (hj : j.toNat < 8)
    (hFr : AccountFrameAuto.StepFrame (fun _ => False) 24 t u) :
    u.stackSp.toNat ≤ ctx.toNat ∧
    SymExec.MemBelowBoundOr ctx.toNat sCtx u (fun _ => False) ∧
    StackRoom u (56 + (8 - (j.toNat + 1)) * 24) :=
  ⟨Nat.le_trans hFr.spLe hLe,
    fun x hx => (hFr.mem x fun h => h.elim (fun hlt => hx (Or.inl (Nat.lt_of_lt_of_le hlt hLe))) False.elim).trans
      (hBelow x hx),
    (hFr.stack.room_after (need := 56 + (8 - (j.toNat + 1)) * 24) (hRoom.mono (by omega))).mono (by omega)⟩

/-- **Constructive `ClearDeadLeg` (`Op 13`) on a losing or bankrupt-marked leg (`sf > 0`, `OI > 0`)**:
    executes compiled `Core.TradeAndLiqOps.handleClearDeadLeg` and `Core.dispatch` cleanly,
    runs the exact `settleFirewallLoss` waterfall, runs `checkAllLegsFreshLoop` across mixed
    solvent + bankrupt-probed siblings via trailing markets, reduces the leg's side (`closeWdM`),
    zeroes the slot to `zeroLeg`, and preserves all untargeted accounts. -/
theorem op13_clearDeadLeg_losing_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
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
        newMarginNat L M M.imBps < 2 ^ 64) :
    let metas := trailMetas dexKey mktKey pflKey trailing
    ∃ t, Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO (serializeTx c metas [] clearDeadIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO (serializeTx c metas [] clearDeadIx pid) = .ok () t ∧
      let post := commitTx c metas [] t
      let D0 := Dex.readBytes d.data
      let M0 := Market.readBytes m.data
      let H0 := PortfolioHeader.readBytes f.data
      let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧ d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = losingClearedD D0 M0 L0 H0 ∧
        Market.readBytes m'.data = losingClearedM M0 L0 H0 ∧
        PortfolioHeader.readBytes f'.data = losingClearedH H0 L0 ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = Core.Kernels.Specs.zeroLeg ∧
        ∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  intro metas
  let n := metas.length
  let S : LocalTxSetup c metas [] clearDeadIx pid :=
    trailExitSetup pid (by decide) htrLen distinct hd hm hf size fun k hk =>
      let ⟨a, ha, _, hsz, _⟩ := (hTr k hk).acct
      ⟨a, ha, hsz⟩
  let b : TxSlotBundle c metas [] clearDeadIx pid n := S.slots
  have hnEq : n = 3 + trailing.length := by simp [n, metas, trailMetas_length]
  have hn3 : 3 ≤ n := by omega
  obtain ⟨active, marketId, marketKey, openSide, positive⟩ := target
  obtain ⟨pf, hNd, hKeysTr, _, checks, rd, trRd, epi⟩ :=
    trailExitFacts S hd hm hf owner size magic linked idxLt first ⟨active, marketId, marketKey⟩ hTr
  obtain ⟨clk, clock, clockFrame, hspv⟩ := clock_sample b
  obtain ⟨pre, _⟩ := rd _ (MemStackOr.refl _ _)
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  have room : StackRoom clk 344 := by
    rw [MathSpecs.StackRoom, hspv]
    decide
  let D0 := Dex.readBytes d.data
  let M0 := Market.readBytes m.data
  let H0 := PortfolioHeader.readBytes f.data
  let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
  obtain ⟨-, ePb, eFd, eLd, eCapDeb, -⟩ := shortfall_pos_of_lt (lt_of_shortfall_pos hSf)
  obtain ⟨hE1, hQm, hDm, hQi, hDi, hMm, hIm⟩ := marginFits
  obtain ⟨sA, nM, nI, hSettle, hnM, hnI, cA, stA, -⟩ := settle_losing_win_run pf idxLt c.slot true c0
    (room.mono (by omega)) winddown openSide positive hLt (fun _ => rfl) (ePb.symm ▸ hPbLe)
    (by rw [ePb, eFd, eLd]
        exact hLock)
    (eCapDeb.symm ▸ hCapDebLe.2) hTBuf (eCapDeb ▸ hIns) (eCapDeb ▸ hTIns) (eCapDeb ▸ hPool) (eCapDeb ▸ hRes)
    hE1 hQm hDm hQi hDi hMm hIm hLock hCap
  let D1 := losingClearedD D0 M0 L0 H0
  let Mwf := waterfallM M0 (minU (lossOf L0 M0) L0.posPnl) (bufChargeOf L0 M0 H0) (capDebOf L0 M0 H0)
  obtain ⟨wfMag, -, -, -, wfMp, wfLos, -, wfMm, wfMin, wfOiL, wfOiS, wfRawL, wfRawS, wfKL, wfKS, wfAct, -, -⟩ :=
    waterfallM_unchanged_fields M0 (minU (lossOf L0 M0) L0.posPnl) (bufChargeOf L0 M0 H0) (capDebOf L0 M0 H0)
  let H0' := { H0 with capital := 0, totalLockedMm := H0.totalLockedMm - L0.lockedMm }
  let L0' := { { { L0 with entryK := kSideOf L0 M0 } with posPnl := 0 } with lockedMm := 0 }
  let H1 := syncH H0' L0' nM nI
  let L1 := syncL L0' M0.lastOracleSlot H0' c.slot nM nI
  have hSyncHCap0 : H1.capital = 0 :=
    congrArg (fun p => p.2.1) (lockRebal_zero_cap nM (H0.totalLockedMm - L0.lockedMm))
  have hSyncLLk0 : L1.lockedMm = 0 :=
    congrArg Prod.fst (lockRebal_zero_cap nM (H0.totalLockedMm - L0.lockedMm))
  have cA1 : Ctx clk sA (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (Core.Kernels.legPtrAt (b.dataPtr 2) idx)
      D1 Mwf H1 L1 :=
    cA.cc rfl rfl (by simp only [H1, H0', L0', L0, M0, H0, ePb, eFd, eLd, UInt64.sub_self])
      (by simp only [L1, H0', L0', L0, M0, H0, ePb, eFd, eLd, UInt64.sub_self])
  have hSpA : StackRoom sA 296 := StackStep.room_after (need := 296) (k := 48) room stA
  have hSpLoA := hSpA.1
  have hSpHiA := hSpA.2
  have hStkHiCap : STACK_MEM_HI.toNat + 8 ≤ 2 ^ 64 := by decide
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  let i0 : Fin metas.length := ⟨0, by omega⟩
  let i1 : Fin metas.length := ⟨1, by omega⟩
  let i2 : Fin metas.length := ⟨2, by omega⟩
  have ha0 := slot_acct b (i := i0) hd
  have ha1 := slot_acct b (i := i1) hm
  have ha2 := slot_acct b (i := i2) hf
  have hWritesA : MemStackOr b.sPre sA (b.inDirtyDataSlots [0, 1, 2]) :=
    MemStackOr.stack_then clockFrame ((op17_wall_of_ctx (pf.leg idxLt) cA1).weaken fun _ =>
      trail_wall_slots b hn3 (hNd i0) (hNd i1) (hNd i2)
        (ha0 ▸ Nat.le_of_eq size.1.symm) (ha1 ▸ Nat.le_of_eq size.2.1.symm)
        (ha2 ▸ Nat.le_of_eq size.2.2.symm) idxLt pf.vp)
  obtain ⟨hNumA, hHdrA, -, -, -, -⟩ := trRd sA hWritesA
  let arr := sA.stackSp - 8
  let ts := if 0 < trailing.length then b.slotPtr 3 else 0
  let tc := UInt64.ofNat trailing.length
  let sCtx := freshSetupState (b.slotPtr 1) b.progIdPtr ts tc sA
  let ctx := sCtx.stackSp
  have hSetup := freshSetup_exists (b.slotPtr 1) b.progIdPtr ts tc sA (hSpA.mono (by omega))
  have hCtxSp : ctx = arr - 40 := by simp [ctx, sCtx, freshSetupState, arr]
  have hArrToNat : arr.toNat = sA.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  have hCtxToNat : ctx.toNat = sA.stackSp.toNat - 48 := by
    rw [hCtxSp, u64_sub_toNat_noWrap (by
      change 40 ≤ arr.toNat
      omega), hArrToNat]
    omega
  have hCtxFields := freshSetup_fields (b.slotPtr 1) b.progIdPtr ts tc arr ctx sA rfl hCtxSp.symm
    (by omega) hSpHiA hArrToNat hCtxToNat
  have hTrPos : 0 < trailing.length →
      AccountView.nextCursor (b.slotPtr 2) (({ sA with stackSp := arr }).writeU64 arr (b.slotPtr 1)) =
      .ok (b.slotPtr 3) (({ sA with stackSp := arr }).writeU64 arr (b.slotPtr 1)) := fun _ =>
    nextCursor_of_hdrUnchanged (i := i2) (by omega) (hNd i2) fun x hx => by
      have hSl2 := (b.slot_info (hNd i2)).1
      have hArr8 : (arr + 8).toNat = arr.toNat + 8 := u64_add_toNat_noWrap (by
        change arr.toNat + 8 < _
        omega)
      have hMax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
      rw [SvmState.mem_writeU64_outside { sA with stackSp := arr } arr x (b.slotPtr 1)
        (UInt64.le_iff_toNat_le.mpr (by omega)) (Or.inr (UInt64.le_iff_toNat_le.mpr (by
          have := hx.1
          omega)))]
      exact hHdrA i2 x hx
  let P (k : Nat) (t : SvmState) : Prop :=
    t.stackSp.toNat ≤ ctx.toNat ∧
    SymExec.MemBelowBoundOr ctx.toNat sCtx t (fun _ => False) ∧
    StackRoom t (56 + (8 - k) * 24)
  have hMemStackOfP : ∀ {k t}, P k t → MemStackOr sA t (fun _ => False) := fun ⟨_, hBelow, _⟩ =>
    hSetup.2.2.2.trans_same fun x hx => hBelow x fun h =>
      h.elim (fun hlt => hx (Or.inl (Nat.lt_of_lt_of_le hlt (by omega)))) False.elim
  have hCtxT : ∀ {k t}, P k t →
      t.readU64 ctx = b.progIdPtr ∧ t.readU64 (ctx + 8) = arr ∧ t.readU64 (ctx + 16) = 1 ∧
      t.readU64 (ctx + 24) = ts ∧ t.readU64 (ctx + 32) = tc ∧ t.readU64 arr = b.slotPtr 1 := by
    intro k t ⟨_, hBelow, _⟩
    have eqO (off : UInt64) (ho : off.toNat + 8 ≤ 48) : t.readU64 (ctx + off) = sCtx.readU64 (ctx + off) := by
      have hnw : (ctx + off).toNat = ctx.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      exact readU64_of_belowBound hBelow (by omega) (by omega)
    exact ⟨(readU64_of_belowBound hBelow (Nat.le_refl _) (by omega)).trans hCtxFields.1,
      (eqO 8 (by decide)).trans hCtxFields.2.1, (eqO 16 (by decide)).trans hCtxFields.2.2.1,
      (eqO 24 (by decide)).trans hCtxFields.2.2.2.1, (eqO 32 (by decide)).trans hCtxFields.2.2.2.2.1,
      (readU64_of_belowBound hBelow (by omega) (by omega)).trans hCtxFields.2.2.2.2.2⟩
  have pCtxOf : ∀ {k t}, P k t → Ctx clk t (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (Core.Kernels.legPtrAt (b.dataPtr 2) idx) D1 Mwf H1 L1 := fun hk =>
    cA1.stackOnly (pf.leg idxLt) (hMemStackOfP hk)
  have pOtherLeg : ∀ {j : UInt64} {k t}, j.toNat < 8 → j ≠ idx → P k t →
      Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) j) = portfolioLayout.readSlotBytes f.data j.toNat := by
    intro j k t hj hne ht
    refine (Ctx.other_leg pf idxLt hj hne.symm (pCtxOf ht)).trans ((leg_read_of_frame pf.vp hj clockFrame).trans ?_)
    rw [← ha2]
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, portfolioLayout.slotPtr_eq_slotAddr,
      UInt64.ofNat_toNat] using!
      S.readArray i2 legLayout portfolioLayout.elem (ha2 ▸ Nat.le_of_eq size.2.2.symm) (by decide) (j := j.toNat) hj
  obtain ⟨sEnd, hLoopRun, hLoopPost⟩ := checkAllLegsFreshLoop_live_compose (b.dataPtr 2) ctx c.slot 0 sCtx P
    ⟨Nat.le_refl _, SymExec.MemBelowBoundOr.refl _ _ _, by
      rw [MathSpecs.StackRoom, show sCtx.stackSp = ctx from rfl]
      omega⟩
    hSetup.2.1 (fun j t _ hj ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.mono (by omega)⟩)
    (fun j t _ hj ht ha hs => by
      by_cases he : j = idx
      · subst j
        rw [(pCtxOf ht).rl]
        rfl
      · have hLegJ := pOtherLeg hj he ht
        rw [hLegJ] at ha hs ⊢
        exact (hSib j.toNat hj (fun e => he (UInt64.toNat_inj.mp e)) ha hs).2.stamped)
    (fun j t _ hj ht ha hs => by
      obtain ⟨_, hHdrT, hTraT, hOwn1T, hLen1T, hKey1T⟩ :=
        trRd t (hWritesA.trans_same ((hMemStackOfP ht).weaken fun _ => False.elim))
      have hCtT := hCtxT ht
      have cT := pCtxOf ht
      have hRoom24 : StackRoom t 24 := ht.2.2.mono (by omega)
      by_cases he : j = idx
      · subst j
        have hArr := findMktInArrLoop_hit0 hCtT.2.2.2.2.2 (by
          change readPubkey t (AccountView.keyPtr (b.slotPtr 1)) =
            (Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) idx)).market
          rw [hKey1T, congrArg Leg.market cT.rl]
          exact marketKey.symm)
        have hEffWf : effNat L1 Mwf = effNat L0 M0 :=
          (waterfallM_effNat_eq L1 M0 ..).trans (by simp only [effNat, L1, syncL, L0'])
        have hMmWf : newMarginNat L1 Mwf Mwf.mmBps = newMarginNat L0 M0 M0.mmBps :=
          (waterfallM_newMargin_eq L1 M0 ..).trans (by
            simp only [newMarginNat, marginAdlFloorNat, adlDustNat, marginReqNat, effNat, L1, syncL, L0'])
        obtain ⟨u, hVf, _, _⟩ := verifyLegFreshAgainstMkt_solvent_exists (b.dataPtr 2)
          (Core.Kernels.legPtrAt (b.dataPtr 2) idx) (b.slotPtr 1) b.progIdPtr c.slot (pf.leg idxLt).vl
          cT.rl cT.rm hOwn1T hLen1T (wfMag.trans magic.2.1) (by simpa only [L1, syncL, L0'] using openSide)
          (by simpa only [L1, syncL, L0'] using positive) (by simp only [L1, syncL])
          ((by simp only [TypedGeneralLiveness.kSideOf, L1, syncL, L0'] :
              L1.entryK = TypedGeneralLiveness.kSideOf L1 M0).trans (waterfallM_kSideOf_eq L1 M0 ..).symm)
          (by
            by_cases hOr : M0.lastOracleSlot = c.slot
            · exact Or.inr (by simp [L1, syncL, hOr])
            · exact Or.inl (wfLos.symm ▸ hOr))
          (by
            rw [show L1.cachedMm = nM from by simp only [L1, syncL], hMmWf]
            exact hnM)
          hRoom24 (by
            rw [hEffWf, show Mwf.markPrice = M0.markPrice from wfMp]
            exact hE1)
          (by
            rw [hEffWf]
            simp only [L1, syncL, L0']
            dsimp only [Mwf]
            rw [wfMp, wfMm, wfOiL, wfOiS, wfRawL, wfRawS]
            exact hDm)
        have hSl1Ne0 := slotPtr_ne_zero b (hNd i1)
        have hRun : Core.Kernels.verifyLegMktFresh (b.dataPtr 2) (Core.Kernels.legPtrAt (b.dataPtr 2) idx)
            ctx c.slot false t = .ok () u := by
          refine verifyLegMktFresh_prefix ⟨hCtT.1, hCtT.2.1, hCtT.2.2.1, hCtT.2.2.2.1, hCtT.2.2.2.2.1⟩
            (bind_step hArr ?_)
          dsimp only
          rw [ite_eq_left (bne_iff_ne.mpr hSl1Ne0)]
          exact bind_step rfl (bind_step (guard (bne_iff_ne.mpr hSl1Ne0)) hVf)
        exact ⟨u, hRun, fresh_step_next ht.1 ht.2.1 ht.2.2 idxLt (verifyLegMktFresh_stepFrame hRun hRoom24)⟩
      · have hLegJ := pOtherLeg hj he ht
        have ⟨hRawPos, hSibJ⟩ := hSib j.toNat hj (fun e => he (UInt64.toNat_inj.mp e)) (hLegJ ▸ ha) (hLegJ ▸ hs)
        obtain ⟨u, hRun, hFr⟩ := verifyLegMktFresh_mem (arr := arr) b hnEq rfl hNd hKeysTr
          (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).2).2 hTr
          hKey1T hHdrT hTraT hCtT (pf.leg hj).vl (pf.vp.mono (by decide)) hLegJ cT.rh
          ⟨hSibJ.idxTr, hSibJ.neMkt, hSibJ.stamped, fun m' hm' =>
            (hSibJ.kind m' hm').elim Or.inl fun hBk => Or.inr ⟨hBk.1, hBk.2.1, by
              rw [hSyncHCap0, UInt64.toNat_zero]
              omega⟩⟩
          hSibJ.neMkt (hLegJ ▸ hs) hRawPos hRoom24
        exact ⟨u, hRun, fresh_step_next ht.1 ht.2.1 ht.2.2 hj hFr⟩)
  obtain ⟨sC1, hCloseRun, hCloseSt, cC1⟩ := close_wd_run_clean (pf.leg idxLt)
    (cA1.stackOnly (pf.leg idxLt) (hMemStackOfP hLoopPost)) L0.side L0.rawBasis
    (hLoopPost.2.2.mono (by omega)) (by
      dsimp only [Mwf]
      rw [wfRawL, wfRawS]
      exact rawFits)
  obtain ⟨sC2, hSideRun, sp2, cC2⟩ := ctx_set_Leg_side (pf.leg idxLt) cC1 SIDE_FLAT
  obtain ⟨sC3, hRawRun, sp3, cC3⟩ := ctx_set_Leg_rawBasis (pf.leg idxLt) cC2 0
  have cw := closeWdM_unchanged_fields Mwf L0.side L0.rawBasis
  obtain ⟨_, sC4, hActRun, sp4, cC4⟩ := ctx_sub_Market_activeLegs (pf.leg idxLt) cC3 1
    (by
      rw [cw.2.2.2.2.2.2.2.2.2.2.2.1, show Mwf.activeLegs = M0.activeLegs from wfAct]
      exact legsLeft)
  obtain ⟨sC5, hSyncRun, _, cC5⟩ := sync_flat_zero_run pf idxLt c.slot cC4
    ((StackStep.room_after (need := 40) (k := 16) hLoopPost.2.2 hCloseSt).of_sp_eq (sp4.trans (sp3.trans sp2)))
    rfl rfl hSyncLLk0 hSyncHCap0
  obtain ⟨sC6, hFreeRun⟩ := op17_freeLeg_total (b.dataPtr 2) idx sC5
  obtain ⟨w6, z6, _, _, hh6, dd6, mm6⟩ := freeLegIfEmpty_spec pf idx idxLt _ sC6 hFreeRun
  have hTcNat : tc.toNat = trailing.length := u64_ofNat_toNat_of_lt (by omega)
  have hRun : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
      (serializeTx c metas [] clearDeadIx pid) = .ok () sC6 := by
    unfold Core.TradeAndLiqOps.handleClearDeadLeg
    refine bind_step (op13_unpack3 b hn3 hNd) (checks _ _ (bind_step (fieldRun Market.status pre.rm)
      (bind_step (guard ((Bool.or_eq_true _ _).mpr (Or.inr (beq_iff_eq.mpr winddown)))) (bind_step clock
        (scan _ _ (bind_step (fieldRun Leg.side c0.rl) (bind_step (fieldRun Leg.rawBasis c0.rl)
          (bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr openSide,
            decide_eq_true (UInt64.lt_iff_toNat_lt.mpr positive)⟩)) (bind_step hSettle ?_)))))))))
    rw [ite_eq_left ((u64_pos_iff_toNat_pos _).mpr hSf)]
    refine freshSetup_bind_run ACC_MEM_LO (b.dataPtr 2) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr ts tc
      (UInt64.ofNat n) c.slot sA sEnd sC6 _ ((rawLoadU64_ok_iff ..).mpr ⟨hNumA.symm, rfl⟩)
      (hnEq ▸ op13_tc_eq htrLen)
      (fun hgt => by
        have hp : 0 < trailing.length := hTcNat ▸ (u64_pos_iff_toNat_pos tc).mp hgt
        rw [show ts = b.slotPtr 3 from ite_eq_left hp]
        exact hTrPos hp)
      (fun hng => ite_eq_right fun hp => hng ((u64_pos_iff_toNat_pos tc).mpr (hTcNat.symm ▸ hp)))
      hLoopRun ?_
    rw [beq_iff_eq.mpr winddown]
    by_cases hb : (L0.side == SIDE_LONG) = true
    all_goals
      simp only [L0, hb, Bool.false_eq_true, ↓reduceIte] at hCloseRun ⊢
      exact bind_step hCloseRun (bind_step hSideRun (bind_step hRawRun
        (bind_step hActRun (bind_step hSyncRun hFreeRun))))
  refine ⟨sC6, hRun, (route_serialized bounds (by decide)).trans hRun, ?_⟩
  apply epi clk sC6 clockFrame
    ((op17_wall_of_ctx (pf.leg idxLt) cC5).trans_same
      (legWrites_wall (d := S.slots.dataPtr 0) (m := S.slots.dataPtr 1) (p := S.slots.dataPtr 2) w6))
  intro d' m' f' eD eM eH eL eO
  refine ⟨eD.trans (dd6.trans cC5.rd), ?_, ?_,
    eL.trans (z6 (by
      rw [cC5.rl]
      exact ⟨by simpa only [L1, syncL, L0'] using active, rfl, rfl, by simp only [L1, syncL, L0'], hSyncLLk0⟩)), eO⟩
  · rw [eM, mm6, cC5.rm]
    unfold losingClearedM
    rw [cw.2.2.2.2.2.2.2.2.2.2.2.1, show Mwf.activeLegs = M0.activeLegs from wfAct]
  · rw [eH, hh6, cC5.rh]
    simp only [losingClearedH, H1, L1, syncH, syncL, H0', L0', lockRebal_zero_cap]
    rw [tot_back (if H0.totalMm ≥ L0.cachedMm then H0.totalMm - L0.cachedMm else 0) nM (hnM ▸ hMm),
      tot_back (if H0.totalIm ≥ L0.cachedIm then H0.totalIm - L0.cachedIm else 0) nI (hnI ▸ hIm)]

/-- Strict OI & rawBasis reduction plus explicit waterfall accounting for losing `ClearDeadLeg`. -/
theorem op13_clearDeadLeg_losing_waterfall_oi_reduction (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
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
    (oiPos : 0 < (if (portfolioLayout.readSlotBytes f.data idx.toNat).side = SIDE_LONG
        then (Market.readBytes m.data).oiLong else (Market.readBytes m.data).oiShort).toNat)
    (oiStrict : let L := portfolioLayout.readSlotBytes f.data idx.toNat
      let M := Market.readBytes m.data
      let r := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
      let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
      L.rawBasis = r ∨ r.toNat ≤ L.rawBasis.toNat * oi.toNat)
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
        newMarginNat L M M.imBps < 2 ^ 64) :
    let metas := trailMetas dexKey mktKey pflKey trailing
    ∃ t, Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO (serializeTx c metas [] clearDeadIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO (serializeTx c metas [] clearDeadIx pid) = .ok () t ∧
      let post := commitTx c metas [] t
      let D0 := Dex.readBytes d.data
      let M0 := Market.readBytes m.data
      let H0 := PortfolioHeader.readBytes f.data
      let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
      ∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧
        Dex.readBytes d'.data = losingClearedD D0 M0 L0 H0 ∧
        Market.readBytes m'.data = losingClearedM M0 L0 H0 ∧
        PortfolioHeader.readBytes f'.data = losingClearedH H0 L0 ∧
        (portfolioLayout.readSlotBytes f'.data idx.toNat).side = SIDE_FLAT ∧
        (portfolioLayout.readSlotBytes f'.data idx.toNat).rawBasis = 0 ∧
        (if L0.side = SIDE_LONG then (Market.readBytes m'.data).oiLong
          else (Market.readBytes m'.data).oiShort).toNat <
          (if L0.side = SIDE_LONG then M0.oiLong else M0.oiShort).toNat ∧
        (if L0.side = SIDE_LONG then (Market.readBytes m'.data).rawBasisLong
          else (Market.readBytes m'.data).rawBasisShort).toNat <
          (if L0.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat ∧
        ((if L0.side = SIDE_LONG then (Market.readBytes m'.data).rawBasisLong
          else (Market.readBytes m'.data).rawBasisShort) = 0 →
          (if L0.side = SIDE_LONG then (Market.readBytes m'.data).oiLong
            else (Market.readBytes m'.data).oiShort) = 0) := by
  obtain ⟨t, hRun, hDisp, ⟨d', m', f', hd', hm', hf', _, _, _, _, _, _, eD, eM, eH, eL, -⟩, -⟩ :=
    op13_clearDeadLeg_losing_constructive c pid dexKey mktKey pflKey trailing d m f bounds distinct htrLen
      hd hm hf owner size magic linked winddown idx idxLt first target hTr hSib hLt hSf rawFits legsLeft
      hPbLe hLock hCap hCapDebLe hTBuf hIns hTIns hPool hRes marginFits
  refine ⟨t, hRun, hDisp, d', m', f', hd', hm', hf', eD, eM, eH, by
    rw [eL]
    rfl, by
    rw [eL]
    rfl,
    eM.symm ▸ losingClearedM_oi_lt oiPos target.2.2.2.2 rawFits oiStrict,
    eM.symm ▸ losingClearedM_rawBasis_lt target.2.2.2.2 rawFits, fun hz => ?_⟩
  rw [eM] at hz ⊢
  exact losingClearedM_oi_zero_of_raw_zero target.2.2.2.2 rawFits hz

/-- Minimal chain invariant for wind-down exit across losing and non-losing steps. -/
structure WdEnv (pid dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) : Prop where
  cdb : ChainDataBounded c
  hd : c.accts dexKey = some d
  hm : c.accts mktKey = some m
  od : d.owner = pid
  om : m.owner = pid
  sd : d.data.size = Dex.size.toNat
  sm : m.data.size = Market.size.toNat
  dmagic : (Dex.readBytes d.data).magic = MAGIC_DEX
  mmagic : (Market.readBytes m.data).magic = MAGIC_MARKET
  mdex : (Market.readBytes m.data).dex = dexKey
  winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN

/-- `WdEnv` yields `TypedWindDownComplete.Env` once OI is drained. -/
theorem WdEnv.toEnv {pid dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct}
    (en : WdEnv pid dexKey mktKey c d m) :
    Env pid dexKey mktKey (Market.readBytes m.data) c d m :=
  ⟨en.cdb, en.hd, en.hm, en.od, en.om, en.sd, en.sm, en.dmagic, en.mmagic,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Bundled losing-leg preconditions for one `ClearDeadLeg` step with trailing markets. -/
structure LosingOk (pid dexKey mktKey : Pubkey) (c : Chain) (D : Dex) (M : Market)
    (j : Jb) (trailing : List Pubkey) : Prop where
  own : j.acct.owner = pid
  size : j.acct.data.size = portfolioLayout.totalSize.toNat
  magic : j.hdr.magic = MAGIC_PORTFOLIO
  linked : j.hdr.dex = dexKey
  idxLt : j.idx.toNat < 8
  first : ∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
    (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ M.marketId
  target : j.leg.active ≠ 0 ∧ j.leg.marketId = M.marketId ∧ j.leg.market = mktKey ∧
    j.leg.side ≠ SIDE_FLAT ∧ 0 < j.leg.rawBasis.toNat
  trLen : trailing.length ≤ 8
  hTr : ∀ k ∈ trailing, TrailMktInfo pid c k
  hSib : ∀ i : Nat, i < 8 → i ≠ j.idx.toNat →
    let li := portfolioLayout.readSlotBytes j.acct.data i
    li.active ≠ 0 → li.side ≠ SIDE_FLAT →
    0 < li.rawBasis.toNat ∧ SiblingFresh c mktKey trailing j.hdr li
  hLt : kSideOf j.leg M < j.leg.entryK
  hSf : 0 < (shortfallOf j.leg M j.hdr).toNat
  rawFits : j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat
  legsLeft : 0 < M.activeLegs.toNat
  hPbLe : j.leg.posPnl.toNat ≤ M.totalPosPnl.toNat
  hLock : j.leg.lockedMm.toNat ≤ j.hdr.totalLockedMm.toNat
  hCap : j.hdr.capital.toNat + j.hdr.totalLockedMm.toNat < 2 ^ 64
  hCapDebLe : j.leg.posPnl.toNat ≤ (lossOf j.leg M).toNat ∧
    (j.hdr.capital + j.leg.lockedMm).toNat ≤ D.totalCapital.toNat
  hTBuf : (bufChargeOf j.leg M j.hdr).toNat ≤ D.totalBuffer.toNat
  hIns : M.insurance.toNat + (bufChargeOf j.leg M j.hdr).toNat + (j.hdr.capital + j.leg.lockedMm).toNat < 2 ^ 64
  hTIns : D.totalInsurance.toNat + (bufChargeOf j.leg M j.hdr).toNat +
    (j.hdr.capital + j.leg.lockedMm).toNat < 2 ^ 64
  hPool : M.realizedPool.toNat + (bufChargeOf j.leg M j.hdr).toNat + (j.hdr.capital + j.leg.lockedMm).toNat < 2 ^ 64
  hRes : D.totalResidual.toNat + (bufChargeOf j.leg M j.hdr).toNat + (j.hdr.capital + j.leg.lockedMm).toNat < 2 ^ 64
  marginFits : (effNat j.leg M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
    marginReqNat (effNat j.leg M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64 ∧
    marginReqNat (effNat j.leg M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat j.leg M) (if j.leg.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if j.leg.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
    marginReqNat (effNat j.leg M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64 ∧
    marginReqNat (effNat j.leg M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat j.leg M) (if j.leg.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if j.leg.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
    (if j.hdr.totalMm ≥ j.leg.cachedMm then j.hdr.totalMm - j.leg.cachedMm else 0).toNat +
      newMarginNat j.leg M M.mmBps < 2 ^ 64 ∧
    (if j.hdr.totalIm ≥ j.leg.cachedIm then j.hdr.totalIm - j.leg.cachedIm else 0).toNat +
      newMarginNat j.leg M M.imBps < 2 ^ 64

/-- Chain step for `ClearDeadLeg` on one losing leg (`sf > 0`). -/
theorem clear_losing_step (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct}
    (j : Jb) (trailing : List Pubkey) (en : WdEnv E.pid dexKey mktKey c d m)
    (nd : (dexKey :: mktKey :: j.key :: trailing).Nodup)
    (hj : c.accts j.key = some j.acct)
    (lo : LosingOk E.pid dexKey mktKey c (Dex.readBytes d.data) (Market.readBytes m.data) j trailing) :
    ∃ c' d' m', (StpOp E IxOp.clearDeadLeg c c' ∧
      ExactTx E (trailMetas dexKey mktKey j.key trailing) clearDeadIx c c') ∧ WdEnv E.pid dexKey mktKey c' d' m' ∧
      Dex.readBytes d'.data = losingClearedD (Dex.readBytes d.data) (Market.readBytes m.data) j.leg j.hdr ∧
      Market.readBytes m'.data = losingClearedM (Market.readBytes m.data) j.leg j.hdr ∧
      (∃ f', c'.accts j.key = some f' ∧ f'.owner = E.pid ∧ f'.data.size = j.acct.data.size ∧
        PortfolioHeader.readBytes f'.data = losingClearedH j.hdr j.leg ∧
        portfolioLayout.readSlotBytes f'.data j.idx.toNat = Core.Kernels.Specs.zeroLeg ∧
        ∀ i, i < 8 → i ≠ j.idx.toNat →
          portfolioLayout.readSlotBytes f'.data i = portfolioLayout.readSlotBytes j.acct.data i) ∧
      c'.slot = c.slot ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ j.key → c'.accts k = c.accts k := by
  let metas := trailMetas dexKey mktKey j.key trailing
  have bd : AgaveTxBounds c metas [] clearDeadIx :=
    bounds_of_cdb _ _ _ en.cdb (by
      simp [metas, trailMetas_length]
      have := lo.trLen
      omega) (by decide)
  obtain ⟨t, -, ok, ⟨d', m', f', hd', hm', hf', od', om', of', sd', sm', sf', rd', rm', rh', rl', rsib⟩, fr⟩ :=
    op13_clearDeadLeg_losing_constructive c E.pid dexKey mktKey j.key trailing d m j.acct bd nd lo.trLen
      en.hd en.hm hj ⟨en.od, en.om, lo.own⟩ ⟨en.sd, en.sm, lo.size⟩ ⟨en.dmagic, en.mmagic, lo.magic⟩
      ⟨en.mdex, lo.linked⟩ en.winddown j.idx lo.idxLt lo.first lo.target lo.hTr lo.hSib lo.hLt lo.hSf
      lo.rawFits lo.legsLeft lo.hPbLe lo.hLock lo.hCap lo.hCapDebLe lo.hTBuf lo.hIns lo.hTIns lo.hPool lo.hRes
      lo.marginFits
  have lc := losingClearedM_unchanged_fields (Market.readBytes m.data) j.leg j.hdr
  refine ⟨commitTx c metas [] t, d', m',
    ⟨⟨agaveStep_of_dispatch_ok bd ok (by simp), metas, clearDeadIx, t, bd, by decide, by decide, ok, rfl⟩,
      ⟨t, bd, ok, rfl⟩⟩,
    ⟨cdb_update3 en.cdb en.hd en.hm hj hd' hm' hf' sd' sm' sf' fr, hd', hm', od', om',
      sd'.trans en.sd, sm'.trans en.sm, rd' ▸ en.dmagic,
      (congrArg Market.magic rm').trans (lc.1.trans en.mmagic),
      (congrArg Market.dex rm').trans (lc.2.1.trans en.mdex),
      (congrArg Market.status rm').trans (lc.2.2.trans en.winddown)⟩,
    rd', rm', ⟨f', hf', of', sf', rh', rl', rsib⟩, rfl, fr⟩

private theorem sib_sol_refresh_kind {L0 L1 : Leg} {M0 M1 : Market} {slot0 slot1 dp : UInt64}
    (hM : M1 = { M0 with totalPosPnl := dp }) (hSlot : slot1 = slot0)
    (hSide : L1.side = L0.side) (hRaw : L1.rawBasis = L0.rawBasis) (hBk : L1.bankruptMark = 0)
    (hEk : L1.entryK = kSideOf L0 M0) (hPo : L1.postOracle = (if (M0.lastOracleSlot == slot0) = true then 1 else 0))
    (hCm : L1.cachedMm.toNat = newMarginNat L0 M0 M0.mmBps)
    (hE1 : (effNat L0 M0 * M0.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hDm : marginReqNat (effNat L0 M0) M0.markPrice.toNat M0.mmBps.toNat +
      adlDustNat (effNat L0 M0) (if L0.side = SIDE_LONG then M0.oiLong else M0.oiShort).toNat
        (if L0.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat < 2 ^ 64) :
    L1.bankruptMark = 0 ∧ L1.entryK = kSideOf L1 M1 ∧ (M1.lastOracleSlot ≠ slot1 ∨ L1.postOracle = 1) ∧
    L1.cachedMm.toNat = newMarginNat L1 M1 M1.mmBps ∧
    (effNat L1 M1 * M1.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
    marginReqNat (effNat L1 M1) M1.markPrice.toNat M1.mmBps.toNat +
      adlDustNat (effNat L1 M1) (if L1.side = SIDE_LONG then M1.oiLong else M1.oiShort).toNat
        (if L1.side = SIDE_LONG then M1.rawBasisLong else M1.rawBasisShort).toNat < 2 ^ 64 := by
  subst hM hSlot
  have heff : effNat L1 { M0 with totalPosPnl := dp } = effNat L0 M0 := by
    unfold effNat
    rw [hRaw, hSide]
  refine ⟨hBk, by
      rw [hEk]
      unfold TypedGeneralLiveness.kSideOf
      rw [hSide],
    ?_, by
      rw [hCm]
      unfold newMarginNat marginAdlFloorNat adlDustNat marginReqNat
      rw [heff, hRaw, hSide],
    heff.symm ▸ hE1, by
      rw [heff, hSide]
      exact hDm⟩
  by_cases hOr : M0.lastOracleSlot = slot1
  · exact Or.inr (by simp [hPo, hOr])
  · exact Or.inl hOr

/-- Combined permissionless step sequence for a portfolio with a losing leg (`sf > 0`) and mixed siblings:
    `bs.length + sols.length` steps of `IxOp.refreshLeg` (`probeBankrupt` + solvent refresh) followed by
    one `IxOp.clearDeadLeg` step with trailing markets, leaving the market drained by `losingClearedM`. -/
theorem probe_and_clear_losing_step (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct}
    (j : Jb) (bs : List Pb) (sols : List RefreshSol) (trailing : List Pubkey)
    (en : WdEnv E.pid dexKey mktKey c d m)
    (ndTrail : (dexKey :: mktKey :: j.key :: trailing).Nodup)
    (ndRef : (bs.map Pb.mkt ++ sols.map RefreshSol.mkt).Nodup)
    (hj : c.accts j.key = some j.acct)
    (hidx : (j.idx.toNat :: (bs.map (·.idx.toNat) ++ sols.map (·.idx.toNat))).Nodup)
    (hb : ∀ b ∈ bs, c.accts b.mkt = some b.macct ∧ MAcc E.pid dexKey b.macct ∧
      Pk b.mkt (Market.readBytes b.macct.data) j.hdr (VW j.acct) b.idx ∧ b.mkt ∈ trailing)
    (hsol : SolAllFit E.pid dexKey c j.acct sols j.hdr ∧ ∀ s ∈ sols, s.mkt ∈ trailing)
    (own : j.acct.owner = E.pid) (size : j.acct.data.size = portfolioLayout.totalSize.toNat)
    (magic : j.hdr.magic = MAGIC_PORTFOLIO) (linked : j.hdr.dex = dexKey)
    (idxLt : j.idx.toNat < 8)
    (first : ∀ i < j.idx.toNat,
      (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
      (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ (Market.readBytes m.data).marketId)
    (target : j.leg.active ≠ 0 ∧ j.leg.marketId = (Market.readBytes m.data).marketId ∧
      j.leg.market = mktKey ∧ j.leg.side ≠ SIDE_FLAT ∧ 0 < j.leg.rawBasis.toNat)
    (trLen : trailing.length ≤ 8)
    (hTr : ∀ k ∈ trailing, TrailMktInfo E.pid c k)
    (hSibPre : ∀ i : Nat, i < 8 → i ≠ j.idx.toNat →
      let li := portfolioLayout.readSlotBytes j.acct.data i
      li.active ≠ 0 → li.side ≠ SIDE_FLAT →
      0 < li.rawBasis.toNat ∧
      ((∃ b ∈ bs, b.idx.toNat = i) ∨
        (∃ s ∈ sols, s.idx.toNat = i) ∨
        SiblingFresh c mktKey trailing (foldSolH j.acct j.hdr sols) li))
    (hBsCap : ∀ b ∈ bs,
      let Lb := portfolioLayout.readSlotBytes j.acct.data b.idx.toNat
      let Mb := Market.readBytes b.macct.data
      kSideOf Lb Mb < Lb.entryK ∧
      Lb.posPnl.toNat + (foldSolH j.acct j.hdr sols).capital.toNat + Lb.lockedMm.toNat < (lossOf Lb Mb).toNat)
    (hSolFits : ∀ s ∈ sols,
      let Ls := portfolioLayout.readSlotBytes j.acct.data s.idx.toNat
      let Ms := Market.readBytes s.macct.data
      (effNat Ls Ms * Ms.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat Ls Ms) Ms.markPrice.toNat Ms.mmBps.toNat +
        adlDustNat (effNat Ls Ms) (if Ls.side = SIDE_LONG then Ms.oiLong else Ms.oiShort).toNat
          (if Ls.side = SIDE_LONG then Ms.rawBasisLong else Ms.rawBasisShort).toNat < 2 ^ 64)
    (hPostBounds :
      let D0 := Dex.readBytes d.data
      let M0 := Market.readBytes m.data
      let H1 := foldSolH j.acct j.hdr sols
      kSideOf j.leg M0 < j.leg.entryK ∧
      0 < (shortfallOf j.leg M0 H1).toNat ∧
      j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat ∧
      0 < M0.activeLegs.toNat ∧
      j.leg.posPnl.toNat ≤ M0.totalPosPnl.toNat ∧
      j.leg.lockedMm.toNat ≤ H1.totalLockedMm.toNat ∧
      H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 ∧
      (j.leg.posPnl.toNat ≤ (lossOf j.leg M0).toNat ∧ (H1.capital + j.leg.lockedMm).toNat ≤ D0.totalCapital.toNat) ∧
      (bufChargeOf j.leg M0 H1).toNat ≤ D0.totalBuffer.toNat ∧
      M0.insurance.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      D0.totalInsurance.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      M0.realizedPool.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      D0.totalResidual.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      (effNat j.leg M0 * M0.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.mmBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.mmBps.toNat +
        adlDustNat (effNat j.leg M0) (if j.leg.side = SIDE_LONG then M0.oiLong else M0.oiShort).toNat
          (if j.leg.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.imBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.imBps.toNat +
        adlDustNat (effNat j.leg M0) (if j.leg.side = SIDE_LONG then M0.oiLong else M0.oiShort).toNat
          (if j.leg.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat < 2 ^ 64 ∧
      (if H1.totalMm ≥ j.leg.cachedMm then H1.totalMm - j.leg.cachedMm else 0).toNat +
        newMarginNat j.leg M0 M0.mmBps < 2 ^ 64 ∧
      (if H1.totalIm ≥ j.leg.cachedIm then H1.totalIm - j.leg.cachedIm else 0).toNat +
        newMarginNat j.leg M0 M0.imBps < 2 ^ 64) :
    let D0 := Dex.readBytes d.data
    let M0 := Market.readBytes m.data
    let H1 := foldSolH j.acct j.hdr sols
    ∃ c₁ c₂ d₂ m₂,
      (StepsNOp E IxOp.refreshLeg (bs.length + sols.length) c c₁ ∧
        ExactTxs E ((bs.map fun b => (probeMetas dexKey b.mkt j.key, probeIx)) ++
          (sols.map fun s => (op17Metas dexKey s.mkt j.key, refreshSolIx))) c c₁) ∧
      (StpOp E IxOp.clearDeadLeg c₁ c₂ ∧
        ExactTx E (trailMetas dexKey mktKey j.key trailing) clearDeadIx c₁ c₂) ∧
      WdEnv E.pid dexKey mktKey c₂ d₂ m₂ ∧
      Dex.readBytes d₂.data = losingClearedD D0 M0 j.leg H1 ∧
      Market.readBytes m₂.data = losingClearedM M0 j.leg H1 ∧
      (∃ f', c₂.accts j.key = some f' ∧ f'.owner = E.pid ∧ f'.data.size = j.acct.data.size ∧
        PortfolioHeader.readBytes f'.data = losingClearedH H1 j.leg ∧
        portfolioLayout.readSlotBytes f'.data j.idx.toNat = Core.Kernels.Specs.zeroLeg) ∧
      c₂.slot = c.slot ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ j.key → k ∉ bs.map Pb.mkt → k ∉ sols.map RefreshSol.mkt →
        c₂.accts k = c.accts k := by
  have hMemDiff (k : Pubkey) (hk : k ∈ trailing) := nodup_cons3_mem_ne ndTrail hk
  have hInTr : ∀ k ∈ bs.map Pb.mkt ++ sols.map RefreshSol.mkt, k ∈ trailing := fun k hk =>
    (List.mem_append.mp hk).elim
      (fun h => let ⟨b, hbM, hbEq⟩ := List.mem_map.mp h
        hbEq ▸ (hb b hbM).2.2.2)
      (fun h => let ⟨s, hsM, hsEq⟩ := List.mem_map.mp h
        hsEq ▸ hsol.2 s hsM)
  have hndBsSols : (dexKey :: j.key :: (bs.map Pb.mkt ++ sols.map RefreshSol.mkt)).Nodup :=
    List.nodup_cons.mpr ⟨fun e => (List.mem_cons.mp e).elim
      (fun h => (List.nodup_cons.mp ndTrail).1 (by simp [h])) (fun h => (hMemDiff dexKey (hInTr _ h)).1 rfl),
      List.nodup_cons.mpr ⟨fun h => (hMemDiff j.key (hInTr _ h)).2.2 rfl, ndRef⟩⟩
  have hidxN := List.nodup_cons.mp hidx
  obtain ⟨c1, d1, f1, st1, cdb1, hd1, hf1, da1, rd1, rh1, hbs1, rmk1, hSols1, rsib1, hSlot1, rfr1⟩ :=
    probe_and_refresh_full E bs sols en.cdb hndBsSols en.hd hj
      ⟨en.od, own, en.sd, size, en.dmagic, magic, linked⟩ hidxN.2
      (fun b hbM => let ⟨h1, h2, h3, _⟩ := hb b hbM
        ⟨h1, h2, h3⟩) hsol.1
  have hm1 : c1.accts mktKey = some m :=
    (rfr1 mktKey (fun e => (List.nodup_cons.mp ndTrail).1 (e ▸ List.mem_cons_self ..))
      (fun e => (List.nodup_cons.mp (List.nodup_cons.mp ndTrail).2).1 (e ▸ List.mem_cons_self ..))
      (fun h => (hMemDiff mktKey (hInTr _ (List.mem_append_left _ h))).2.1 rfl)
      (fun h => (hMemDiff mktKey (hInTr _ (List.mem_append_right _ h))).2.1 rfl)).trans en.hm
  have hjSlot1 : portfolioLayout.readSlotBytes f1.data j.idx.toNat = j.leg :=
    rsib1 j.idx.toNat idxLt
      (fun b hbM e => hidxN.1 (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbM, e⟩)))
      (fun s hsM e => hidxN.1 (List.mem_append_right _ (List.mem_map.mpr ⟨s, hsM, e⟩)))
  have hTr1 : ∀ k ∈ trailing, TrailMktInfo E.pid c1 k := fun k hk => by
    by_cases hInBs : k ∈ bs.map Pb.mkt
    · obtain ⟨b, hbM, rfl⟩ := List.mem_map.mp hInBs
      obtain ⟨m', hm1', hma', -⟩ := rmk1 b hbM
      exact ⟨⟨m', hm1', hma'.own, hma'.size, hma'.magic⟩⟩
    · by_cases hInSols : k ∈ sols.map RefreshSol.mkt
      · obtain ⟨s, hsM, rfl⟩ := List.mem_map.mp hInSols
        obtain ⟨m', hm1', hma', -⟩ := hSols1 s hsM
        exact ⟨⟨m', hm1', hma'.own, hma'.size, hma'.magic⟩⟩
      · obtain ⟨a, ha, haOwn, haSz, haMag⟩ := (hTr k hk).acct
        exact ⟨⟨a, (rfr1 k (hMemDiff k hk).1 (hMemDiff k hk).2.2 hInBs hInSols).trans ha, haOwn, haSz, haMag⟩⟩
  have hSib1 : ∀ i : Nat, i < 8 → i ≠ j.idx.toNat →
      let li := portfolioLayout.readSlotBytes f1.data i
      li.active ≠ 0 → li.side ≠ SIDE_FLAT →
      0 < li.rawBasis.toNat ∧ SiblingFresh c1 mktKey trailing (PortfolioHeader.readBytes f1.data) li := by
    intro i hi hne
    dsimp only
    intro ha1 hs1
    by_cases hexB : ∃ b ∈ bs, b.idx.toNat = i
    · obtain ⟨b, hbM, rfl⟩ := hexB
      obtain ⟨_, _, hpk, hMemTr⟩ := hb b hbM
      obtain ⟨rIdx, hRlt, hrIdxEq⟩ := List.mem_iff_getElem.mp hMemTr
      obtain ⟨m', hm1', _, hmRead⟩ := rmk1 b hbM
      simp only [hbs1 b hbM] at ha1 hs1 ⊢
      refine ⟨(hSibPre b.idx.toNat hi hne ha1 hs1).1,
        ⟨⟨⟨rIdx, hRlt⟩, hpk.target.2.2.1.trans hrIdxEq.symm⟩,
          hpk.target.2.2.1.symm ▸ (hMemDiff b.mkt hMemTr).2.1, hSlot1.symm, fun m'' hm'' => ?_⟩⟩
      have hmktB : (portfolioLayout.readSlotBytes j.acct.data b.idx.toNat).market = b.mkt := hpk.target.2.2.1
      dsimp only at hm''
      rw [hmktB, hm1'] at hm''
      cases hm''
      have ⟨hB1, hB2⟩ := hBsCap b hbM
      generalize portfolioLayout.readSlotBytes j.acct.data b.idx.toNat = Lb at hB1 hB2 ⊢
      exact Or.inr ⟨by
        dsimp only
        decide, hmRead.symm ▸ hB1, rh1.symm ▸ hmRead.symm ▸ hB2⟩
    · by_cases hexS : ∃ s ∈ sols, s.idx.toNat = i
      · obtain ⟨s, hsM, rfl⟩ := hexS
        obtain ⟨m', hm1', -, hmRead', hActS, -, hMktS, hSideS, hRawS, hBkS, hSlotS, hEkS, hPoS, hCmS⟩ := hSols1 s hsM
        obtain ⟨rIdx, hRlt, hrIdxEq⟩ := List.mem_iff_getElem.mp (hsol.2 s hsM)
        have hmMkt0 := (SolAllFit.hm_mkt_of_mem hsol.1 s hsM).2
        refine ⟨hRawS.symm ▸ (hSibPre s.idx.toNat hi hne (hActS ▸ ha1) (hSideS ▸ hs1)).1,
          ⟨⟨⟨rIdx, hRlt⟩, by rw [hMktS, hmMkt0, hrIdxEq]⟩,
            by rw [hMktS, hmMkt0]
               exact (hMemDiff s.mkt (hsol.2 s hsM)).2.1,
            hSlotS.trans hSlot1.symm, fun m'' hm'' => ?_⟩⟩
        rw [hMktS, hmMkt0, hm1'] at hm''
        cases hm''
        exact Or.inl (sib_sol_refresh_kind hmRead' hSlot1 hSideS hRawS hBkS hEkS hPoS hCmS
          (hSolFits s hsM).1 (hSolFits s hsM).2)
      · rw [rsib1 i hi (fun b hbM e => hexB ⟨b, hbM, e⟩) (fun s hsM e => hexS ⟨s, hsM, e⟩)] at ha1 hs1 ⊢
        obtain ⟨hRp, hSf0Or⟩ := hSibPre i hi hne ha1 hs1
        have hSf0 := hSf0Or.elim (fun h => absurd h hexB) (fun h => h.elim (fun h => absurd h hexS) id)
        refine ⟨hRp, ⟨hSf0.idxTr, hSf0.neMkt, hSf0.stamped.trans hSlot1.symm, fun m'' hm'' => ?_⟩⟩
        obtain ⟨rIdx, hRlt⟩ := hSf0.idxTr
        rw [rh1]
        by_cases hInBsM : (portfolioLayout.readSlotBytes j.acct.data i).market ∈ bs.map Pb.mkt
        · obtain ⟨b, hbM, hbMk⟩ := List.mem_map.mp hInBsM
          obtain ⟨m', hm1', _, hmRead⟩ := rmk1 b hbM
          rw [← hbMk, hm1'] at hm''
          cases hm''
          rw [hmRead, hSlot1]
          exact hSf0.kind b.macct (hbMk.symm ▸ (hb b hbM).1)
        · by_cases hInSolsM : (portfolioLayout.readSlotBytes j.acct.data i).market ∈ sols.map RefreshSol.mkt
          · obtain ⟨s, hsM, hsMk⟩ := List.mem_map.mp hInSolsM
            obtain ⟨m', hm1', -, hmRead', _⟩ := hSols1 s hsM
            rw [← hsMk, hm1'] at hm''
            cases hm''
            rw [hmRead', hSlot1]
            simpa only [TypedGeneralLiveness.kSideOf, newMarginNat, marginAdlFloorNat, adlDustNat,
              marginReqNat, effNat, lossOf] using
              hSf0.kind s.macct (hsMk.symm ▸ (SolAllFit.hm_mkt_of_mem hsol.1 s hsM).1)
          · have hdiff := hMemDiff _ (hRlt.symm ▸ List.getElem_mem rIdx.isLt)
            rw [rfr1 _ hdiff.1 hdiff.2.2 hInBsM hInSolsM] at hm''
            rw [hSlot1]
            exact hSf0.kind m'' hm''
  have hFirst1 : ∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes f1.data i).active = 0 ∨
      (portfolioLayout.readSlotBytes f1.data i).marketId ≠ (Market.readBytes m.data).marketId := fun i hi => by
    by_cases hexB : ∃ b ∈ bs, b.idx.toNat = i
    · obtain ⟨b, hbM, rfl⟩ := hexB
      simpa only [hbs1 b hbM] using first b.idx.toNat hi
    · by_cases hexS : ∃ s ∈ sols, s.idx.toNat = i
      · obtain ⟨s, hsM, rfl⟩ := hexS
        obtain ⟨-, -, -, -, hActS, hMidS, -⟩ := hSols1 s hsM
        rw [hActS, hMidS]
        exact first s.idx.toNat hi
      · rw [rsib1 i (Nat.lt_trans hi idxLt) (fun b hbM e => hexB ⟨b, hbM, e⟩) (fun s hsM e => hexS ⟨s, hsM, e⟩)]
        exact first i hi
  have hL : ({ key := j.key, acct := f1, idx := j.idx : Jb }).leg = j.leg := hjSlot1
  have hH : ({ key := j.key, acct := f1, idx := j.idx : Jb }).hdr = foldSolH j.acct j.hdr sols := rh1
  have hj1 : LosingOk E.pid dexKey mktKey c1 (Dex.readBytes d1.data) (Market.readBytes m.data)
      ⟨j.key, f1, j.idx⟩ trailing := by
    rcases hPostBounds with
      ⟨p1, p2, p3, p4, p5, p6, p7, ⟨p8a, p8b⟩, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20⟩
    exact ⟨da1.fOwn, da1.fSize, da1.fMagic, da1.fDex, idxLt, hFirst1, hL.symm ▸ target, trLen, hTr1, hSib1,
      hL.symm ▸ p1, hL.symm ▸ hH.symm ▸ p2, hL.symm ▸ p3, p4, hL.symm ▸ p5, hL.symm ▸ hH.symm ▸ p6,
      hH.symm ▸ p7, ⟨hL.symm ▸ p8a, rd1.symm ▸ hL.symm ▸ hH.symm ▸ p8b⟩,
      rd1.symm ▸ hL.symm ▸ hH.symm ▸ p9, hL.symm ▸ hH.symm ▸ p10, rd1.symm ▸ hL.symm ▸ hH.symm ▸ p11,
      hL.symm ▸ hH.symm ▸ p12, rd1.symm ▸ hL.symm ▸ hH.symm ▸ p13,
      ⟨hL.symm ▸ p14, hL.symm ▸ p15, hL.symm ▸ p16, hL.symm ▸ p17, hL.symm ▸ p18,
       hL.symm ▸ hH.symm ▸ p19, hL.symm ▸ hH.symm ▸ p20⟩⟩
  obtain ⟨c2, d2, m2, st2, en2, rd2, rm2, ⟨f2, hf2, of2, sf2, rh2, rl2, _⟩, rslot2, fr2⟩ :=
    clear_losing_step E ⟨j.key, f1, j.idx⟩ trailing
      ⟨cdb1, hd1, hm1, da1.dOwn, en.om, da1.dSize, en.sm, da1.dMagic, en.mmagic, en.mdex, en.winddown⟩
      ndTrail hf1 hj1
  exact ⟨c1, c2, d2, m2, st1, st2, en2, by rw [rd2, rd1, hL, hH], by rw [rm2, hL, hH],
    ⟨f2, hf2, of2, sf2.trans (da1.fSize.trans size.symm), by rw [rh2, hL, hH], rl2⟩,
    rslot2.trans hSlot1, fun k h1 h2 h3 h4 h5 => (fr2 k h1 h2 h3).trans (rfr1 k h1 h3 h4 h5)⟩

end Percolator.Verify.TypedWindDownLosingLeg

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownLosingLeg."
