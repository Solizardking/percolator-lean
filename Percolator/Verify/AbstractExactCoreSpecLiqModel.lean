import Percolator.Verify.AbstractKernelSpecs
import LeanSVM.Verify.Hygiene
/-!
# Exact functional model of the Liquidate / ClearDeadLeg / Resolve sub-kernels (Issue #171, keystone)

Pure record-level post-state functions over `Dex`, `Market`, `PortfolioHeader`, and `Leg` for the
compiled Core kernels `closeSingleLegSide`, the active ADL waterfall, `debitLegRaw`, `creditLegRaw`,
`syncLegMargins`, `freeLegIfEmpty`, the liquidation fee block, `sweepResolvedDust`, market resolution,
and the resolved claim tail. This leaf holds definitions only. The refinement leaves prove each
function exact against the compiled kernel, and the algebra leaves derive invariant deltas from them.
-/
namespace Percolator.Verify.AbstractExactCoreSpecLiqModel
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs

/-- Value of `deriveAdlU64 oi r`: the derived side ADL index. -/
def adlOf (oi r : UInt64) : UInt64 :=
  if r = 0 ∨ r ≤ oi then ADL_ONE else UInt64.ofNat (ADL_ONE.toNat * oi.toNat / r.toNat)

/-- Value of `legCloseCap rawB oi r`: the floor closeable quantity of a leg. -/
def capOf (rawB oi r : UInt64) : UInt64 :=
  if r = 0 then 0 else if r ≤ oi then rawB else UInt64.ofNat (rawB.toNat * oi.toNat / r.toNat)

/-- Wind-down open-interest reduction of `closeSingleLegSide` (snaps to `oi` on a full side close). -/
def wdRed (rawB oi r : UInt64) : UInt64 :=
  if oi = 0 ∨ r = 0 then 0 else if rawB = r then oi else UInt64.ofNat (rawB.toNat * oi.toNat / r.toNat)

/-- Open interest of the chosen side. -/
def oiOf (long : Bool) (M : Market) : UInt64 := if long then M.oiLong else M.oiShort

/-- Raw basis of the chosen side. -/
def rawOf (long : Bool) (M : Market) : UInt64 := if long then M.rawBasisLong else M.rawBasisShort

/-- Write `oi`, `r`, and the derived ADL index of the chosen side. -/
def setSide (long : Bool) (M : Market) (oi r : UInt64) : Market :=
  if long then { M with oiLong := oi, rawBasisLong := r, adlLong := adlOf oi r }
  else { M with oiShort := oi, rawBasisShort := r, adlShort := adlOf oi r }

/-- Post-close open interest: unchanged on an active side, proportionally reduced in wind-down. -/
def closeOi (wd : Bool) (rawB oi r : UInt64) : UInt64 := if wd then oi - wdRed rawB oi r else oi

/-- Exact market after `closeSingleLegSide` removes `rawB` from the chosen side. -/
def closeM (long wd : Bool) (M : Market) (rawB : UInt64) : Market :=
  setSide long M (closeOi wd rawB (oiOf long M) (rawOf long M)) (rawOf long M - rawB)

/-- Value of `proportionalOiForRawU64 rawClose oi r`. -/
def propOi (rawClose oi r : UInt64) : UInt64 :=
  UInt64.ofNat (if oi = 0 ∨ r = 0 then 0 else if oi = r then min rawClose.toNat oi.toNat
    else propClampNat rawClose.toNat oi.toNat r.toNat oi.toNat)

/-- Bilateral open-interest reduction of an active bankruptcy ADL. -/
def adlEff (side : UInt8) (M : Market) (rawClose : UInt64) : UInt64 :=
  minU (propOi rawClose (oiOf (side == SIDE_LONG) M) (rawOf (side == SIDE_LONG) M)) (minU M.oiLong M.oiShort)

/-- Long raw basis after an active bankruptcy ADL. -/
def adlRawL (side : UInt8) (M : Market) (rawClose : UInt64) : UInt64 :=
  M.rawBasisLong - (if side == SIDE_LONG then rawClose else 0)

/-- Short raw basis after an active bankruptcy ADL. -/
def adlRawS (side : UInt8) (M : Market) (rawClose : UInt64) : UInt64 :=
  M.rawBasisShort - (if side == SIDE_SHORT then rawClose else 0)

/-- The `ADL_MIN` floor test: the ADL would wipe a side below the floor, so the market winds down. -/
def adlBelow (side : UInt8) (M : Market) (rawClose : UInt64) : Bool :=
  let minOi := minU M.oiLong M.oiShort
  let eff := adlEff side M rawClose
  (eff == minOi && (if side == SIDE_LONG then adlRawL side M rawClose else adlRawS side M rawClose) > 0) ||
  (eff < minOi &&
    ((adlRawL side M rawClose > 0 && adlOf (minOi - eff) (adlRawL side M rawClose) < ADL_MIN) ||
     (adlRawS side M rawClose > 0 && adlOf (minOi - eff) (adlRawS side M rawClose) < ADL_MIN)))

/-- Exact market after the active-market bankruptcy ADL block of `handleLiquidate`. -/
def adlM (side : UInt8) (M : Market) (rawClose : UInt64) : Market :=
  if adlBelow side M rawClose then closeM (side == SIDE_LONG) true { M with status := STATUS_WINDDOWN } rawClose
  else { M with oiLong := M.oiLong - adlEff side M rawClose, oiShort := M.oiShort - adlEff side M rawClose,
                rawBasisLong := adlRawL side M rawClose, rawBasisShort := adlRawS side M rawClose,
                adlLong := adlOf (M.oiLong - adlEff side M rawClose) (adlRawL side M rawClose),
                adlShort := adlOf (M.oiShort - adlEff side M rawClose) (adlRawS side M rawClose) }

/-- Exact market after the `mode = 0` close of `handleLiquidate` (wind-down close or active ADL). -/
def mode0M (side : UInt8) (M : Market) (rawClose : UInt64) : Market :=
  if M.status = STATUS_WINDDOWN then closeM (side == SIDE_LONG) true M rawClose else adlM side M rawClose

/-- Guards the compiled `closeSingleLegSide` enforces (the wrapping model is exact under them). -/
def CloseOk (long wd : Bool) (M : Market) (rawB : UInt64) : Prop :=
  rawB.toNat ≤ (rawOf long M).toNat ∧
  (wd = false → oiOf long M = 0 ∨ capOf rawB (oiOf long M) (rawOf long M) = 0) ∧
  (wd = true → (wdRed rawB (oiOf long M) (rawOf long M)).toNat ≤ (oiOf long M).toNat)

/-- Guards the compiled active ADL block enforces. -/
def AdlOk (side : UInt8) (M : Market) (rawClose : UInt64) : Prop :=
  (if side == SIDE_LONG then rawClose else 0).toNat ≤ M.rawBasisLong.toNat ∧
  (if side == SIDE_SHORT then rawClose else 0).toNat ≤ M.rawBasisShort.toNat ∧
  (adlBelow side M rawClose = false →
    (M.oiLong - adlEff side M rawClose).toNat ≤ (adlRawL side M rawClose).toNat ∧
    (M.oiShort - adlEff side M rawClose).toNat ≤ (adlRawS side M rawClose).toNat) ∧
  (adlBelow side M rawClose = true → CloseOk (side == SIDE_LONG) true M rawClose)

/-- Maintenance or initial margin recomputed by `syncLegMargins` for `bps`. -/
def marginOf (L : Leg) (M : Market) (bps : UInt64) : UInt64 := UInt64.ofNat (newMarginNat L M bps)

/-- Exact portfolio header after `syncLegMargins`. -/
def syncH (M : Market) (H : PortfolioHeader) (L : Leg) : PortfolioHeader :=
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + marginOf L M M.mmBps,
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + marginOf L M M.imBps,
           capital := (lockRebal L.lockedMm (marginOf L M M.mmBps) H.capital H.totalLockedMm).2.1,
           totalLockedMm := (lockRebal L.lockedMm (marginOf L M M.mmBps) H.capital H.totalLockedMm).2.2 }

/-- Exact leg after `syncLegMargins` at `curSlot`. -/
def syncL (curSlot : UInt64) (M : Market) (H : PortfolioHeader) (L : Leg) : Leg :=
  { L with cachedMm := marginOf L M M.mmBps, cachedIm := marginOf L M M.imBps, lastRefreshSlot := curSlot,
           bankruptMark := 0, postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
           lockedMm := (lockRebal L.lockedMm (marginOf L M M.mmBps) H.capital H.totalLockedMm).1 }

/-- Exact leg after `freeLegIfEmpty`: a releasable slot is zeroed, any other slot is untouched. -/
def freeL (L : Leg) : Leg :=
  if L.active ≠ 0 ∧ L.side = SIDE_FLAT ∧ L.rawBasis = 0 ∧ L.posPnl = 0 ∧ L.lockedMm = 0 then zeroLeg else L

/-- Leg raw-basis debit of `debitLegRaw` (flattening the side when the basis reaches zero). -/
def debitL (L : Leg) (rawSub : UInt64) : Leg :=
  if L.rawBasis - rawSub = 0 then { L with rawBasis := L.rawBasis - rawSub, side := SIDE_FLAT }
  else { L with rawBasis := L.rawBasis - rawSub }

/-- Market after `debitLegRaw`: one fewer active leg when the basis reaches zero. -/
def debitM (M : Market) (L : Leg) (rawSub : UInt64) : Market :=
  if L.rawBasis - rawSub = 0 then { M with activeLegs := M.activeLegs - 1 } else M

/-- Leg raw-basis credit of `creditLegRaw` (opening the side and entry `K` on a flat slot). -/
def creditL (M : Market) (L : Leg) (side : UInt8) (rawAdd : UInt64) : Leg :=
  if L.side = SIDE_FLAT then { L with side := side, entryK := kSideOf M side, rawBasis := L.rawBasis + rawAdd }
  else { L with rawBasis := L.rawBasis + rawAdd }

/-- Market after `creditLegRaw`: one more active leg when a flat slot is opened. -/
def creditM (M : Market) (L : Leg) : Market :=
  if L.side = SIDE_FLAT then { M with activeLegs := M.activeLegs + 1 } else M

/-- Leg flattened by `handleClearDeadLeg`. -/
def clearL (L : Leg) : Leg := { L with side := SIDE_FLAT, rawBasis := 0 }

/-- Exact market after the `handleClearDeadLeg` close: side update, then one fewer active leg. -/
def clearM (long wd : Bool) (M : Market) (rawB : UInt64) : Market :=
  { closeM long wd M rawB with activeLegs := M.activeLegs - 1 }

/-- Free-capital share of the liquidation fee. -/
def feeFree (fee cap : UInt64) : UInt64 := minU fee cap

/-- Exact dex after the liquidation fee leaves the vault. -/
def feeD (D : Dex) (fee : UInt64) : Dex :=
  { D with totalCapital := D.totalCapital - fee, vaultBalance := D.vaultBalance - fee }

/-- Exact victim header after the liquidation fee (free capital first, then the leg's `lockedMm`). -/
def feeH (H : PortfolioHeader) (fee : UInt64) : PortfolioHeader :=
  { H with capital := H.capital - feeFree fee H.capital,
           totalLockedMm := H.totalLockedMm - (fee - feeFree fee H.capital) }

/-- Exact victim leg after the liquidation fee. -/
def feeL (H : PortfolioHeader) (L : Leg) (fee : UInt64) : Leg :=
  { L with lockedMm := L.lockedMm - (fee - feeFree fee H.capital) }

/-- Dust stage of `sweepResolvedDust`: leftover `realizedPool` moves to insurance or rewards. -/
def sweepDust (q : Dex × Market) : Dex × Market :=
  if q.2.realizedPool > 0 then
    if q.2.insuranceAuth = Pubkey.zero ∧ q.2.rewardRecipient ≠ Pubkey.zero then
      ({ q.1 with totalResidual := q.1.totalResidual - q.2.realizedPool,
                  totalRewards := q.1.totalRewards + q.2.realizedPool },
       { q.2 with realizedPool := 0, rewardAccrued := q.2.rewardAccrued + q.2.realizedPool })
    else
      ({ q.1 with totalResidual := q.1.totalResidual - q.2.realizedPool,
                  totalInsurance := q.1.totalInsurance + q.2.realizedPool },
       { q.2 with realizedPool := 0, insurance := q.2.insurance + q.2.realizedPool })
  else q

/-- Orphan-insurance stage of `sweepResolvedDust` on a resolved market (always zeroes `insFronted`). -/
def sweepIns (q : Dex × Market) : Dex × Market :=
  if (q.2.insuranceAuth = Pubkey.zero ∧ q.2.rewardRecipient ≠ Pubkey.zero) ∧ q.2.insurance > 0 then
    ({ q.1 with totalInsurance := q.1.totalInsurance - q.2.insurance,
                totalRewards := q.1.totalRewards + q.2.insurance },
     { q.2 with insFronted := 0, insurance := 0, rewardAccrued := q.2.rewardAccrued + q.2.insurance })
  else (q.1, { q.2 with insFronted := 0 })

/-- Orphan-buffer stage of `sweepResolvedDust` on a resolved market. -/
def sweepBuf (q : Dex × Market) : Dex × Market :=
  if q.2.bufferAuth = Pubkey.zero ∧ q.2.buffer > 0 then
    if q.2.rewardRecipient ≠ Pubkey.zero then
      ({ q.1 with totalBuffer := q.1.totalBuffer - q.2.buffer, totalRewards := q.1.totalRewards + q.2.buffer },
       { q.2 with buffer := 0, rewardAccrued := q.2.rewardAccrued + q.2.buffer })
    else if q.2.insuranceAuth ≠ Pubkey.zero then
      ({ q.1 with totalBuffer := q.1.totalBuffer - q.2.buffer,
                  totalInsurance := q.1.totalInsurance + q.2.buffer },
       { q.2 with buffer := 0, insurance := q.2.insurance + q.2.buffer })
    else q
  else q

/-- Exact `(Dex, Market)` after `sweepResolvedDust`. -/
def sweepQ (q : Dex × Market) : Dex × Market :=
  if q.2.totalPosPnl = 0 then
    if (sweepDust q).2.status = STATUS_RESOLVED then sweepBuf (sweepIns (sweepDust q)) else sweepDust q
  else q

/-- Exact market written by `handleResolveMarket` before its dust sweep. -/
def resolveM (M : Market) : Market :=
  { M with resolvedNum := minU M.realizedPool M.totalPosPnl, resolvedDen := M.totalPosPnl,
           status := STATUS_RESOLVED, insFronted := 0 }

/-- Resolved payout of a flat leg: `⌊posPnl * resolvedNum / resolvedDen⌋`. -/
def claimPay (M : Market) (L : Leg) : UInt64 :=
  if M.resolvedDen = 0 ∨ L.posPnl = 0 then 0
  else UInt64.ofNat (L.posPnl.toNat * M.resolvedNum.toNat / M.resolvedDen.toNat)

/-- Exact market after the `handleClaimResolved` payout, before its dust sweep. -/
def claimM (M : Market) (L : Leg) : Market :=
  { M with realizedPool := M.realizedPool - claimPay M L, totalPosPnl := M.totalPosPnl - L.posPnl }

/-- Exact dex after the `handleClaimResolved` payout, before its dust sweep. -/
def claimD (D : Dex) (M : Market) (L : Leg) : Dex :=
  { D with totalResidual := D.totalResidual - claimPay M L, totalCapital := D.totalCapital + claimPay M L }

/-- Exact header after the `handleClaimResolved` payout. -/
def claimH (H : PortfolioHeader) (M : Market) (L : Leg) : PortfolioHeader :=
  { H with capital := H.capital + claimPay M L }

/-- Exact leg after `handleClaimResolved`: `posPnl` cleared, then the slot released when empty. -/
def claimL (L : Leg) : Leg := freeL { L with posPnl := 0 }

/-- Record reads of a leg-slot kernel's post-state, with every other leg slot framed. -/
structure SlotPost (d m p i : Ptr) (s s' : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader)
    (L : Leg) : Prop where
  rd : Dex.read s' d = D
  rm : Market.read s' m = M
  rh : PortfolioHeader.read s' p = H
  rl : Leg.read s' (legPtrAt p i) = L
  others : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)

/-- A typed-record context is a `SlotPost`. -/
theorem SlotPost.ofCtx {d m p i : Ptr} {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (pf : PFrame d m p) (hi : i.toNat < 8) (c : Ctx s s' d m p (legPtrAt p i) D M H L) :
    SlotPost d m p i s s' D M H L :=
  ⟨c.rd, c.rm, c.rh, c.rl, fun _ hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c⟩

/-- A `UInt64` is pinned by its `toNat` value. -/
theorem u64_eq_ofNat {x : UInt64} {n : Nat} (h : x.toNat = n) : x = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (h ▸ x.toNat_lt)]
  exact h

end Percolator.Verify.AbstractExactCoreSpecLiqModel

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLiqModel."
