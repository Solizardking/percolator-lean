import Percolator.Verify.AbstractExactCoreSpecLiqModel
import Percolator.Verify.TypedLiqPhases
import LeanSVM.Verify.Hygiene
/-!
# Exact refinement of `closeSingleLegSide` and the active ADL block (Issue #171, keystone)

`closeSingleLegSide_exact` pins the compiled single-leg side update (the `#192` active cap-0 dust
clear and the wind-down close) to `closeM`. `adlActive_exact` pins the active-market bankruptcy ADL
block of `handleLiquidate` to `adlM`. Both export the kernel guards the pure algebra needs.
-/
namespace Percolator.Verify.AbstractExactCoreSpecLiqClose
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecLiqModel Percolator.Verify.TypedLiqPhases

/-- `legCloseCap` returns `capOf`. -/
theorem capOf_of_toNat {v rawB oi r : UInt64} (h : v.toNat = (if r = 0 then 0 else if oi ≥ r then rawB.toNat
    else rawB.toNat * oi.toNat / r.toNat)) : v = capOf rawB oi r := by
  unfold capOf
  by_cases h0 : r = 0
  · simp only [h0, ↓reduceIte] at h ⊢
    exact UInt64.toNat_inj.mp h
  · by_cases h1 : r ≤ oi
    · simp only [h0, h1, ↓reduceIte] at h ⊢
      exact UInt64.toNat_inj.mp h
    · simp only [h0, h1, ↓reduceIte] at h ⊢
      exact u64_eq_ofNat h

/-- `deriveAdlU64` returns `adlOf` and only touches the stack. -/
theorem deriveAdl_exact {oi r a : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : deriveAdlU64 oi r s = .ok a s') : a = adlOf oi r ∧ StepOK s s' 8 := by
  obtain ⟨hv, -, st⟩ := deriveAdlU64_spec hSp h
  refine ⟨?_, st⟩
  unfold adlOf
  by_cases h0 : r = 0 ∨ r ≤ oi
  · simp only [h0, ↓reduceIte] at hv ⊢
    exact UInt64.toNat_inj.mp (hv.trans c_adl_one.symm)
  · simp only [h0, ↓reduceIte] at hv ⊢
    rw [c_adl_one]
    exact u64_eq_ofNat hv

/-- The wind-down reduction step of `closeSingleLegSide` feeds `wdRed` to its continuation. -/
theorem wdRed_bind {β : Type} {rawB oi r : UInt64} {jp : UInt64 → SolanaM β} {res : β} {s s' : SvmState}
    (hSp : StackRoom s 8)
    (h : (if (oi == 0 || r == 0) = true then (pure 0 >>= jp) else if (rawB == r) = true then (pure oi >>= jp)
      else (mulDiv64 rawB oi r >>= jp)) s = .ok res s') :
    ∃ s1, StepOK s s1 8 ∧ jp (wdRed rawB oi r) s1 = .ok res s' := by
  unfold wdRed
  by_cases hz : oi = 0 ∨ r = 0
  · rw [ite_eq_left (by simpa only [Bool.or_eq_true, beq_iff_eq] using hz)] at h
    exact ⟨s, StepOK.refl _ _, by simpa only [hz, ↓reduceIte, pure_bind] using h⟩
  · rw [ite_eq_right (by simpa only [Bool.or_eq_true, beq_iff_eq] using hz)] at h
    by_cases he : rawB = r
    · rw [ite_eq_left (by simpa only [beq_iff_eq] using he)] at h
      exact ⟨s, StepOK.refl _ _, by simpa only [hz, he, ↓reduceIte, pure_bind] using h⟩
    · rw [ite_eq_right (by simpa only [beq_iff_eq] using he)] at h
      obtain ⟨q, s1, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨-, hq, st⟩ := mulDiv64_step hSp hk
      exact ⟨s1, st, by simpa only [hz, he, ↓reduceIte, ← u64_eq_ofNat hq] using h⟩

set_option hygiene false in
/-- Active-mode tail of `closeSingleLegSide` for one side's setter lemmas. -/
local macro "close_active " setR:ident setA:ident : tactic => `(tactic| (
  simp only [Bool.not_false, ↓reduceIte] at h
  bd
  obtain ⟨hcap, st1⟩ := legCloseCap_spec (hSp.mono (by decide)) hk
  obtain rfl := capOf_of_toNat hcap
  have c := c.stackOnly f st1.2.1
  obtain ⟨hg, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨hsub, h⟩ := SvmPeel.bind_checkedSub64_ok h
  setM $setR
  have sp1 := storeU64_sp hk
  bd
  obtain ⟨rfl, st2⟩ := deriveAdl_exact
    ((MathSpecs.StackStep.room_after (need := 8) (k := 8) hSp st1.1).of_sp_eq sp1) hk
  have c := c.stackOnly f st2.2.1
  have sp2 := storeU64_sp h
  obtain ⟨r, w⟩ := $setA _ _ _ _ f.vm h
  rw [c.rm] at r
  have c := c.wM f (by decide) (by decide) r w
  exact ⟨c, hsub, fun _ => by simpa only [Bool.or_eq_true, beq_iff_eq] using hg, nofun,
    StackStep.of_sp ((StackStep.of_sp st1.1 sp1).trans st2.1) sp2⟩))

set_option hygiene false in
/-- Wind-down tail of `closeSingleLegSide` for one side's setter lemmas. -/
local macro "close_wd " setO:ident setR:ident setA:ident : tactic => `(tactic| (
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨hsub, h⟩ := SvmPeel.bind_checkedSub64_ok h
  obtain ⟨_, st1, h⟩ := wdRed_bind (hSp.mono (by decide)) h
  have c := c.stackOnly f st1.2.1
  obtain ⟨hred, h⟩ := SvmPeel.bind_checkedSub64_ok h
  setM $setO
  have sp0 := storeU64_sp hk
  setM $setR
  have sp1 := (storeU64_sp hk).trans sp0
  bd
  obtain ⟨rfl, st2⟩ := deriveAdl_exact
    ((MathSpecs.StackStep.room_after (need := 8) (k := 8) hSp st1.1).of_sp_eq sp1) hk
  have c := c.stackOnly f st2.2.1
  have sp2 := storeU64_sp h
  obtain ⟨r, w⟩ := $setA _ _ _ _ f.vm h
  rw [c.rm] at r
  have c := c.wM f (by decide) (by decide) r w
  exact ⟨c, hsub, nofun, fun _ => hred, StackStep.of_sp ((StackStep.of_sp st1.1 sp1).trans st2.1) sp2⟩))

/-- `closeSingleLegSide` refines `closeM` exactly on either side, in active and wind-down mode. -/
theorem closeSingleLegSide_exact {d m p lp : Ptr} (f : Frame d m p lp) (long wd : Bool) (rawB : UInt64)
    {s0 s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (hSp : StackRoom s 16)
    (h : (if long then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB wd
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB wd) s =
      .ok () s') :
    Ctx s0 s' d m p lp D (closeM long wd M rawB) H L ∧ rawB.toNat ≤ (rawOf long M).toNat ∧
    (wd = false → oiOf long M = 0 ∨ capOf rawB (oiOf long M) (rawOf long M) = 0) ∧
    (wd = true → (wdRed rawB (oiOf long M) (rawOf long M)).toNat ≤ (oiOf long M).toNat) ∧
    StackStep s s' 16 := by
  cases long
  · have eO : s.readU64 (m + Market.oiShortOff) = M.oiShort := congrArg Market.oiShort c.rm
    have eR : s.readU64 (m + Market.rawBasisShortOff) = M.rawBasisShort := congrArg Market.rawBasisShort c.rm
    simp only [Bool.false_eq_true, ↓reduceIte, closeM, setSide, closeOi, oiOf, rawOf] at h ⊢
    unfold closeSingleLegSide at h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    rw [eO, eR] at h
    cases wd
    · close_active Market.read_after_set_rawBasisShort Market.read_after_set_adlShort
    · close_wd Market.read_after_set_oiShort Market.read_after_set_rawBasisShort Market.read_after_set_adlShort
  · have eO : s.readU64 (m + Market.oiLongOff) = M.oiLong := congrArg Market.oiLong c.rm
    have eR : s.readU64 (m + Market.rawBasisLongOff) = M.rawBasisLong := congrArg Market.rawBasisLong c.rm
    simp only [↓reduceIte, closeM, setSide, closeOi, oiOf, rawOf] at h ⊢
    unfold closeSingleLegSide at h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    rw [eO, eR] at h
    cases wd
    · close_active Market.read_after_set_rawBasisLong Market.read_after_set_adlLong
    · close_wd Market.read_after_set_oiLong Market.read_after_set_rawBasisLong Market.read_after_set_adlLong

/-- The active bankruptcy ADL block of `handleLiquidate` refines `adlM` exactly. -/
theorem adlActive_exact {d m p lp : Ptr} (f : Frame d m p lp) (side : UInt8) (rawClose : UInt64)
    {s0 s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (hSp : StackRoom s 48) (h : adlActive m side rawClose s = .ok () s') :
    Ctx s0 s' d m p lp D (adlM side M rawClose) H L ∧
    (if side == SIDE_LONG then rawClose else 0).toNat ≤ M.rawBasisLong.toNat ∧
    (if side == SIDE_SHORT then rawClose else 0).toNat ≤ M.rawBasisShort.toNat ∧
    (adlBelow side M rawClose = false →
      (M.oiLong - adlEff side M rawClose).toNat ≤ (adlRawL side M rawClose).toNat ∧
      (M.oiShort - adlEff side M rawClose).toNat ≤ (adlRawS side M rawClose).toNat) ∧
    (adlBelow side M rawClose = true → rawClose.toNat ≤ (rawOf (side == SIDE_LONG) M).toNat ∧
      (wdRed rawClose (oiOf (side == SIDE_LONG) M) (rawOf (side == SIDE_LONG) M)).toNat ≤
        (oiOf (side == SIDE_LONG) M).toNat) ∧
    StackStep s s' 40 := by
  unfold adlActive at h
  ctx_peel h
  bd
  obtain ⟨hp, st1⟩ := proportionalOiForRawU64_spec (hSp.mono (by decide)) hk
  obtain rfl := u64_eq_ofNat hp
  have c := c.stackOnly f st1.2.1
  obtain ⟨hsL, h⟩ := SvmPeel.bind_checkedSub64_ok h
  obtain ⟨hsS, h⟩ := SvmPeel.bind_checkedSub64_ok h
  bd
  obtain ⟨rfl, st2⟩ := deriveAdl_exact (MathSpecs.StackStep.room_after (need := 8) (k := 8)
    (hSp.mono (by decide)) st1.1) hk
  have c := c.stackOnly f st2.2.1
  have st := st1.1.trans st2.1
  bd
  obtain ⟨rfl, st3⟩ := deriveAdl_exact (MathSpecs.StackStep.room_after (need := 8) (k := 8 + 8)
    (hSp.mono (by decide)) st) hk
  have c := c.stackOnly f st3.2.1
  have st := st.trans st3.1
  replace h : (if adlBelow side M rawClose = true then (_ : SolanaM Unit) else _) _ = _ := h
  by_cases hb : adlBelow side M rawClose = true
  · rw [ite_eq_left hb] at h
    setM Market.read_after_set_status
    have st := StackStep.of_sp st (storeU8_sp hk)
    obtain ⟨c, hsub, -, hred, st4⟩ := closeSingleLegSide_exact f (side == SIDE_LONG) true rawClose c
      (MathSpecs.StackStep.room_after (need := 16) (k := 8 + 8 + 8) (hSp.mono (by decide)) st) h
    refine ⟨?_, hsL, hsS, fun hn => ?_, fun _ => ⟨hsub, hred rfl⟩, (st.trans st4).mono (by decide)⟩
    · rw [adlM, ite_eq_left hb]
      exact c
    · rw [hb] at hn
      exact absurd hn (by decide)
  · rw [ite_eq_right hb] at h
    obtain ⟨hg, h⟩ := SvmPeel.bind_require_ok h
    setM Market.read_after_set_oiLong
    have st := StackStep.of_sp st (storeU64_sp hk)
    setM Market.read_after_set_oiShort
    have st := StackStep.of_sp st (storeU64_sp hk)
    setM Market.read_after_set_rawBasisLong
    have st := StackStep.of_sp st (storeU64_sp hk)
    setM Market.read_after_set_rawBasisShort
    have st := StackStep.of_sp st (storeU64_sp hk)
    bd
    obtain ⟨rfl, st4⟩ := deriveAdl_exact (MathSpecs.StackStep.room_after (need := 8) (k := 8 + 8 + 8)
      (hSp.mono (by decide)) st) hk
    have c := c.stackOnly f st4.2.1
    have st := st.trans st4.1
    setM Market.read_after_set_adlLong
    have st := StackStep.of_sp st (storeU64_sp hk)
    bd
    obtain ⟨rfl, st5⟩ := deriveAdl_exact (MathSpecs.StackStep.room_after (need := 8) (k := 8 + 8 + 8 + 8)
      (hSp.mono (by decide)) st) hk
    have c := c.stackOnly f st5.2.1
    have st := st.trans st5.1
    obtain ⟨r, w⟩ := Market.read_after_set_adlShort _ _ _ _ f.vm h
    rw [c.rm] at r
    have c := c.wM f (by decide) (by decide) r w
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hg
    refine ⟨?_, hsL, hsS, fun _ => hg, fun hy => absurd hy hb,
      (StackStep.of_sp st (storeU64_sp h)).mono (by decide)⟩
    rw [adlM, ite_eq_right hb]
    exact c

end Percolator.Verify.AbstractExactCoreSpecLiqClose

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLiqClose."
