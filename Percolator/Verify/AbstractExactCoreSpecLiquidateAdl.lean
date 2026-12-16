import Percolator.Verify.TypedLiqPhases
import LeanSVM.Verify.Hygiene
/-!
# Exact spec of the liquidation ADL block `adlActive` (Op 12, mode 0) (Issue #171, keystone)

`adlActive_exact` steps the active-market branch of a mode-0 liquidation ONCE. It returns the
`proportionalOiForRawU64` output with its closed-form value, the two no-wrap raw-basis guards, and
then one of two outcomes. Either the market was switched to `STATUS_WINDDOWN` (exact record) and
what remains is the single `closeSingleLegSide ... true` call, or the six market writes happened
and the market record is exactly `adlM` with the two `deriveAdlU64` outputs given in closed form.
Which of the two outcomes is taken (the `belowFloor` test) is NOT exported.
-/
namespace Percolator.Verify.AbstractExactCoreSpecLiquidateAdl
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedLiqPhases

/-- The smaller of the two open interests. -/
def minOiOf (M : Market) : UInt64 := if M.oiLong < M.oiShort then M.oiLong else M.oiShort

/-- The open interest actually removed from both sides: the proportional amount capped at `minOiOf`. -/
def effOf (M : Market) (effProp : UInt64) : UInt64 := if effProp < minOiOf M then effProp else minOiOf M

/-- Closed form of `proportionalOiForRawU64 raw oiSide rawSide`. -/
def propNat (raw oiSide rawSide : UInt64) : Nat :=
  if oiSide = 0 ∨ rawSide = 0 then 0 else if oiSide = rawSide then min raw.toNat oiSide.toNat
    else propClampNat raw.toNat oiSide.toNat rawSide.toNat oiSide.toNat

/-- Closed form of `deriveAdlU64 oi raw`. -/
def adlNat (oi raw : UInt64) : Nat :=
  if raw = 0 ∨ raw ≤ oi then 1000000000 else 1000000000 * oi.toNat / raw.toNat

/-- Market record after the six proportional-ADL writes, with every written payload a parameter. -/
def adlM (M : Market) (subL subS eff aL aS : UInt64) : Market :=
  { M with oiLong := M.oiLong - eff, oiShort := M.oiShort - eff, rawBasisLong := M.rawBasisLong - subL,
           rawBasisShort := M.rawBasisShort - subS, adlLong := aL, adlShort := aS }

/-- Outcome of `adlActive` from `s` to `t` on market record `M`, given the proportional output. -/
def AdlOutcome (d m p lp : Ptr) (side : UInt8) (raw : UInt64) (s t : SvmState) (M : Market) (eff : UInt64) : Prop :=
  (∃ sW, Ctx s sW d m p lp (Dex.read s d) { M with status := STATUS_WINDDOWN } (PortfolioHeader.read s p)
      (Leg.read s lp) ∧ StackStep s sW 24 ∧
    (if (side == SIDE_LONG) = true then
        closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw true
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw true) sW =
      .ok () t) ∨
  (∃ aL aS : UInt64,
    Ctx s t d m p lp (Dex.read s d)
      (adlM M (if side == SIDE_LONG then raw else 0) (if side == SIDE_SHORT then raw else 0) eff aL aS)
      (PortfolioHeader.read s p) (Leg.read s lp) ∧
    M.oiLong - eff ≤ M.rawBasisLong - (if side == SIDE_LONG then raw else 0) ∧
    M.oiShort - eff ≤ M.rawBasisShort - (if side == SIDE_SHORT then raw else 0) ∧
    aL.toNat = adlNat (M.oiLong - eff) (M.rawBasisLong - if side == SIDE_LONG then raw else 0) ∧
    aS.toNat = adlNat (M.oiShort - eff) (M.rawBasisShort - if side == SIDE_SHORT then raw else 0) ∧
    StackStep s t 40)

/-- The proportional-ADL block of a mode-0 liquidation, stepped once. -/
theorem adlActive_exact {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (side : UInt8) (raw : UInt64) {s t : SvmState} (room : StackRoom s 48)
    (h : adlActive m side raw s = .ok () t) :
    ∃ effProp : UInt64,
      effProp.toNat = propNat raw
        (if side == SIDE_LONG then (Market.read s m).oiLong else (Market.read s m).oiShort)
        (if side == SIDE_LONG then (Market.read s m).rawBasisLong else (Market.read s m).rawBasisShort) ∧
      (if side == SIDE_LONG then raw else 0).toNat ≤ (Market.read s m).rawBasisLong.toNat ∧
      (if side == SIDE_SHORT then raw else 0).toNat ≤ (Market.read s m).rawBasisShort.toNat ∧
      AdlOutcome d m p (legPtrAt p slotIdx) side raw s t (Market.read s m) (effOf (Market.read s m) effProp) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) _ _ _ _ := Ctx.init
  unfold adlActive at h
  replace h := bind_loadU64_ok h
  replace h := bind_loadU64_ok h
  replace h := bind_loadU64_ok h
  replace h := bind_loadU64_ok h
  obtain ⟨effProp, s1, hProp, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hP, stP⟩ := proportionalOiForRawU64_spec (room.mono (by omega)) hProp
  obtain ⟨hsL, h⟩ := SvmPeel.bind_checkedSub64_ok h
  obtain ⟨hsS, h⟩ := SvmPeel.bind_checkedSub64_ok h
  obtain ⟨f1, s2, hD1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨f2, s3, hD2, h⟩ := (bind_ok_iff ..).mp h
  have st1 := (deriveAdlU64_spec (stP.1.room_after (need := 8) (room.mono (by omega))) hD1).2.2
  have st2 := (deriveAdlU64_spec ((stP.trans st1).1.room_after (need := 8) (room.mono (by omega))) hD2).2.2
  have st3 := (stP.trans st1).trans st2
  have c := c.stackOnly f st3.2.1
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  · setM Market.read_after_set_status
    exact ⟨effProp, hP, hsL, hsS, Or.inl ⟨_, c, StackStep.of_sp st3.1 (storeU8_sp hk), h⟩⟩
  · obtain ⟨hreq, h⟩ := SvmPeel.bind_require_ok h
    setM Market.read_after_set_oiLong
    have hstack := StackStep.of_sp st3.1 (storeU64_sp hk)
    setM Market.read_after_set_oiShort
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_rawBasisLong
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_rawBasisShort
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    bd
    obtain ⟨hAL, -, st⟩ := deriveAdlU64_spec (hstack.room_after (need := 8) (room.mono (by omega))) hk
    have c := c.stackOnly f st.2.1
    setM Market.read_after_set_adlLong
    have hstack := StackStep.of_sp (hstack.trans st.1) (storeU64_sp hk)
    bd
    obtain ⟨hAS, -, st⟩ := deriveAdlU64_spec (hstack.room_after (need := 8) (room.mono (by omega))) hk
    have c := c.stackOnly f st.2.1
    obtain ⟨read, writes⟩ := Market.read_after_set_adlShort _ _ _ _ f.vm h
    have c := c.wM f (by decide) (by decide) (c.rm ▸ read) writes
    have hstack := StackStep.of_sp (hstack.trans st.1) (storeU64_sp h)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hreq
    exact ⟨effProp, hP, hsL, hsS, Or.inr ⟨_, _, c, hreq.1, hreq.2, hAL, hAS, hstack⟩⟩

end Percolator.Verify.AbstractExactCoreSpecLiquidateAdl

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLiquidateAdl."
