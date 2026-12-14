/-
  Issue #161 (Same-Market Same-Slot No-Loop — Arithmetic & `mode0Phase` Market Effect):
  Proves exact monotonicity of `effQtyCeilNat`, `marginReqNat`, `adlDustNat`, and `newMarginNat`,
  the exact `+⌈rawB / 2_000_000⌉` slack bound across the `oi ≥ raw -> oi' < raw'` discontinuity,
  the compiled `mode0Phase` market-transition classification (`WdSideEffect` vs `ActAdlEffect`),
  and the sharp arithmetic boundary witness for the #161 `adlDustMargin` jump.
-/
import Percolator.Verify.TypedLiqPartialBase
import Percolator.Verify.TypedCoreExactRules
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedKernelInvPfl

namespace Percolator.Verify.TypedLiqSameMktMath

/-- Market fields invariant across every `handleLiquidate` step (both mode 0 and mode 1). -/
structure MarginCoreEq (M1 M2 : Market) : Prop where
  marketId  : M2.marketId = M1.marketId
  markPrice : M2.markPrice = M1.markPrice
  mmBps     : M2.mmBps = M1.mmBps
  minMm     : M2.minMm = M1.minMm
  kLong     : M2.kLong = M1.kLong
  kShort    : M2.kShort = M1.kShort

theorem MarginCoreEq.refl (M : Market) : MarginCoreEq M M :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem MarginCoreEq.trans {M1 M2 M3 : Market}
    (h1 : MarginCoreEq M1 M2) (h2 : MarginCoreEq M2 M3) : MarginCoreEq M1 M3 :=
  ⟨h2.marketId.trans h1.marketId, h2.markPrice.trans h1.markPrice, h2.mmBps.trans h1.mmBps,
   h2.minMm.trans h1.minMm, h2.kLong.trans h1.kLong, h2.kShort.trans h1.kShort⟩

theorem MarginFieldsEq.toCore {M1 M2 : Market} (h : MarginFieldsEq M1 M2) : MarginCoreEq M1 M2 :=
  ⟨h.marketId, h.markPrice, h.mmBps, h.minMm, h.kLong, h.kShort⟩

theorem MarginCoreEq.sideK_eq {M1 M2 : Market} (h : MarginCoreEq M1 M2) (side : UInt8) :
    sideK side M2 = sideK side M1 := by
  unfold sideK
  rw [h.kLong, h.kShort]

private theorem ceilDiv_le_of_mul_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a + b - 1) / b ≤ (c + d - 1) / d := by
  have h1 : a * d ≤ ((c + d - 1) / d * d) * b :=
    Nat.le_trans h (Nat.mul_le_mul_right b (MathAuto.le_ceilDiv_mul c d hd))
  have h2 : a ≤ ((c + d - 1) / d) * b :=
    Nat.le_of_mul_le_mul_right (by rwa [Nat.mul_right_comm] at h1) hd
  exact (MathAuto.ceilDiv_le_iff a b ((c + d - 1) / d) hb).mpr h2

theorem effQtyCeilNat_mono_oi {rawB oi1 oi2 raw : Nat} (hle : oi2 ≤ oi1) :
    effQtyCeilNat rawB oi2 raw ≤ effQtyCeilNat rawB oi1 raw := by
  unfold effQtyCeilNat
  by_cases hr : raw = 0
  · simp [hr]
  · have hpos : 0 < raw := Nat.pos_of_ne_zero hr
    by_cases h1 : raw ≤ oi1
    · by_cases h2 : raw ≤ oi2
      · simp [hr, h1, h2]
      · simp only [hr, h1, h2, ↓reduceIte]
        have hlt : oi2 ≤ raw := by omega
        exact (MathAuto.ceilDiv_le_iff (rawB * oi2) raw rawB hpos).mpr (Nat.mul_le_mul_left rawB hlt)
    · have h2 : ¬ raw ≤ oi2 := by omega
      simp only [hr, h1, h2, ↓reduceIte]
      exact MathAuto.ceilDiv_mono raw (Nat.mul_le_mul_left rawB hle)

theorem effQtyCeilNat_mono_ratio {rawB oi1 raw1 oi2 raw2 : Nat}
    (hr1 : 0 < raw1) (hr2 : 0 < raw2) (h2 : oi2 ≤ raw2)
    (hratio : oi2 * raw1 ≤ oi1 * raw2) :
    effQtyCeilNat rawB oi2 raw2 ≤ effQtyCeilNat rawB oi1 raw1 := by
  unfold effQtyCeilNat
  have hne1 : raw1 ≠ 0 := Nat.ne_of_gt hr1
  have hne2 : raw2 ≠ 0 := Nat.ne_of_gt hr2
  simp only [hne1, hne2, ↓reduceIte]
  by_cases hge1 : raw1 ≤ oi1
  · by_cases hge2 : raw2 ≤ oi2
    · simp [hge1, hge2]
    · simp only [hge1, hge2, ↓reduceIte]
      exact (MathAuto.ceilDiv_le_iff (rawB * oi2) raw2 rawB hr2).mpr (Nat.mul_le_mul_left rawB h2)
  · have hlt1 : oi1 < raw1 := Nat.lt_of_not_ge hge1
    have hlt2 : ¬ raw2 ≤ oi2 := fun hge2 => by
      have hEq : oi2 = raw2 := Nat.le_antisymm h2 hge2
      rw [hEq] at hratio
      have hge := Nat.le_of_mul_le_mul_right (by rwa [Nat.mul_comm] at hratio) hr2
      omega
    simp only [hge1, hlt2, ↓reduceIte]
    refine ceilDiv_le_of_mul_le hr2 hr1 ?_
    calc rawB * oi2 * raw1 = rawB * (oi2 * raw1) := Nat.mul_assoc ..
      _ ≤ rawB * (oi1 * raw2) := Nat.mul_le_mul_left rawB hratio
      _ = rawB * oi1 * raw2 := (Nat.mul_assoc ..).symm

theorem effNat_eq_ceilNat {L : Leg} {M : Market} (hSide : L.side ≠ SIDE_FLAT) (hRaw : 0 < L.rawBasis.toNat) :
    effNat L M = effQtyCeilNat L.rawBasis.toNat (sideOi L.side M).toNat (sideRaw L.side M).toNat := by
  unfold effNat effQtyCeilNat sideOi sideRaw
  have hRawNe : L.rawBasis ≠ 0 := fun h => by
    rw [h, UInt64.toNat_zero] at hRaw
    exact Nat.lt_irrefl 0 hRaw
  simp only [hSide, hRawNe, or_self, ↓reduceIte, ← UInt64.toNat_inj, UInt64.toNat_zero,
    ge_iff_le, UInt64.le_iff_toNat_le]

theorem effNat_le_rawBasis {L : Leg} {M : Market} : effNat L M ≤ L.rawBasis.toNat := by
  unfold effNat
  by_cases hOff : L.side = SIDE_FLAT ∨ L.rawBasis = 0
  · simp only [hOff, ↓reduceIte]
    exact Nat.zero_le _
  · simp only [hOff, ↓reduceIte]
    by_cases hRaw0 : (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) = 0
    · simp only [hRaw0, ↓reduceIte]
      exact Nat.zero_le _
    · simp only [hRaw0, ↓reduceIte]
      by_cases hGe : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) ≥
          (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort)
      · simp only [hGe, ↓reduceIte]
        exact Nat.le_refl _
      · simp only [hGe, ↓reduceIte]
        have hpos : 0 < (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat :=
          Nat.pos_of_ne_zero fun h => hRaw0 (UInt64.toNat_inj.mp h)
        have hle : (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat ≤
            (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat := by
          have : ¬ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat ≤
              (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat :=
            fun h => hGe (UInt64.le_iff_toNat_le.mpr h)
          omega
        exact (MathAuto.ceilDiv_le_iff _ _ _ hpos).mpr (Nat.mul_le_mul_left _ hle)

private theorem ceilDiv_mono_nat {a b d : Nat} (h : a ≤ b) : (a + d - 1) / d ≤ (b + d - 1) / d :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h d) 1)

theorem marginReqNat_mono {e1 e2 mark bps : Nat} (hle : e2 ≤ e1) :
    marginReqNat e2 mark bps ≤ marginReqNat e1 mark bps := by
  unfold marginReqNat
  by_cases h2 : e2 = 0
  · simp only [h2, ↓reduceIte]
    exact Nat.zero_le _
  · have h1 : e1 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h2) hle)
    simp only [h2, h1, ↓reduceIte]
    exact ceilDiv_mono_nat (Nat.mul_le_mul_right bps (ceilDiv_mono_nat (Nat.mul_le_mul_right mark hle)))

theorem adlDustNat_mono_same_regime {e1 oi1 raw1 e2 oi2 raw2 : Nat} (hle : e2 ≤ e1)
    (hReg : raw2 = 0 ∨ raw2 ≤ oi2 ∨ (0 < raw1 ∧ oi1 < raw1)) :
    adlDustNat e2 oi2 raw2 ≤ adlDustNat e1 oi1 raw1 := by
  unfold adlDustNat
  by_cases h0 : raw2 = 0 ∨ raw2 ≤ oi2 ∨ e2 = 0
  · simp only [h0, ↓reduceIte]
    exact Nat.zero_le _
  · simp only [h0, ↓reduceIte]
    have h1 : ¬ (raw1 = 0 ∨ raw1 ≤ oi1 ∨ e1 = 0) := by omega
    simp only [h1, ↓reduceIte]
    exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1

theorem adlDustNat_le_rawB {e oi raw rawB : Nat} (hle : e ≤ rawB) (hpos : 0 < rawB) :
    adlDustNat e oi raw ≤ (rawB - 1) / 2_000_000 + 1 := by
  unfold adlDustNat
  split
  · exact Nat.zero_le _
  · exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1

theorem minMm_le_newMarginNat {L : Leg} {M : Market} {bps : UInt64}
    (hSide : L.side ≠ SIDE_FLAT) (hRaw : 0 < L.rawBasis.toNat) :
    M.minMm.toNat ≤ newMarginNat L M bps := by
  unfold newMarginNat
  simp only [hSide, hRaw, ne_eq, not_false_eq_true, and_self, true_and]
  by_cases hlt : marginAdlFloorNat (effNat L M)
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat
      M.markPrice.toNat bps.toNat M.minMm.toNat < M.minMm.toNat
  · simp only [hlt, ↓reduceIte]
    exact Nat.le_refl _
  · simp only [hlt, ↓reduceIte]
    exact Nat.le_of_not_lt hlt

theorem newMarginNat_of_eff_zero {L : Leg} {M : Market} {bps : UInt64}
    (hSide : L.side ≠ SIDE_FLAT) (hRaw : 0 < L.rawBasis.toNat) (he0 : effNat L M = 0) :
    newMarginNat L M bps = M.minMm.toNat := by
  unfold newMarginNat marginAdlFloorNat
  simp only [hSide, hRaw, ne_eq, not_false_eq_true, and_self, true_and, he0, ↓reduceIte]
  by_cases hlt : 0 < M.minMm.toNat
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    omega

/-- Exact `newMarginNat` monotonicity whenever `eff` is non-increasing and the transition does not
    jump from unreduced (`oi ≥ raw`) to reduced (`oi' < raw'`). -/
theorem newMarginNat_mono_of_eff_le {L : Leg} {M1 M2 : Market} (hCore : MarginCoreEq M1 M2)
    (hSide : L.side ≠ SIDE_FLAT) (hRaw : 0 < L.rawBasis.toNat)
    (hEff : effNat L M2 ≤ effNat L M1)
    (hReg : (sideRaw L.side M2).toNat = 0 ∨
      (sideRaw L.side M2).toNat ≤ (sideOi L.side M2).toNat ∨
      (0 < (sideRaw L.side M1).toNat ∧ (sideOi L.side M1).toNat < (sideRaw L.side M1).toNat)) :
    newMarginNat L M2 M2.mmBps ≤ newMarginNat L M1 M1.mmBps := by
  by_cases he2 : effNat L M2 = 0
  · rw [newMarginNat_of_eff_zero hSide hRaw he2, hCore.minMm]
    exact minMm_le_newMarginNat (M := M1) (bps := M1.mmBps) hSide hRaw
  · unfold newMarginNat
    simp only [hSide, hRaw, ne_eq, not_false_eq_true, and_self, true_and,
      hCore.markPrice, hCore.mmBps, hCore.minMm]
    have hDust := adlDustNat_mono_same_regime hEff hReg
    have hReq := marginReqNat_mono (mark := M1.markPrice.toNat) (bps := M1.mmBps.toNat) hEff
    have he1 : effNat L M1 ≠ 0 := by omega
    unfold marginAdlFloorNat
    simp only [he2, he1, ↓reduceIte]
    have hGe1 : ¬ max M1.minMm.toNat (marginReqNat (effNat L M1) M1.markPrice.toNat M1.mmBps.toNat +
        adlDustNat (effNat L M1) (if L.side = SIDE_LONG then M1.oiLong else M1.oiShort).toNat
          (if L.side = SIDE_LONG then M1.rawBasisLong else M1.rawBasisShort).toNat) < M1.minMm.toNat :=
      Nat.not_lt_of_ge (Nat.le_max_left _ _)
    have hGe2 : ¬ max M1.minMm.toNat (marginReqNat (effNat L M2) M1.markPrice.toNat M1.mmBps.toNat +
        adlDustNat (effNat L M2) (if L.side = SIDE_LONG then M2.oiLong else M2.oiShort).toNat
          (if L.side = SIDE_LONG then M2.rawBasisLong else M2.rawBasisShort).toNat) < M1.minMm.toNat :=
      Nat.not_lt_of_ge (Nat.le_max_left _ _)
    simp only [hGe1, hGe2, ↓reduceIte]
    unfold sideOi sideRaw at hDust
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.add_le_add hReq hDust) (Nat.le_max_right _ _)⟩

/-- Even across the `oi ≥ raw -> oi' < raw'` jump, `newMarginNat` rises by at most
    `⌈L.rawBasis / 2_000_000⌉` whenever `eff` is non-increasing. -/
theorem newMarginNat_slack_of_eff_le {L : Leg} {M1 M2 : Market} (hCore : MarginCoreEq M1 M2)
    (hSide : L.side ≠ SIDE_FLAT) (hRaw : 0 < L.rawBasis.toNat)
    (hEff : effNat L M2 ≤ effNat L M1) :
    newMarginNat L M2 M2.mmBps ≤
      newMarginNat L M1 M1.mmBps + ((L.rawBasis.toNat - 1) / 2_000_000 + 1) := by
  by_cases he2 : effNat L M2 = 0
  · rw [newMarginNat_of_eff_zero hSide hRaw he2, hCore.minMm]
    have hMin1 := minMm_le_newMarginNat (M := M1) (bps := M1.mmBps) hSide hRaw
    omega
  · unfold newMarginNat
    simp only [hSide, hRaw, ne_eq, not_false_eq_true, and_self, true_and,
      hCore.markPrice, hCore.mmBps, hCore.minMm]
    have hReq := marginReqNat_mono (mark := M1.markPrice.toNat) (bps := M1.mmBps.toNat) hEff
    have hDust := adlDustNat_le_rawB (oi := (sideOi L.side M2).toNat) (raw := (sideRaw L.side M2).toNat)
      (effNat_le_rawBasis (L := L) (M := M2)) hRaw
    unfold sideOi sideRaw at hDust
    have he1 : effNat L M1 ≠ 0 := by omega
    unfold marginAdlFloorNat
    simp only [he2, he1, ↓reduceIte]
    have hGe1 : ¬ max M1.minMm.toNat (marginReqNat (effNat L M1) M1.markPrice.toNat M1.mmBps.toNat +
        adlDustNat (effNat L M1) (if L.side = SIDE_LONG then M1.oiLong else M1.oiShort).toNat
          (if L.side = SIDE_LONG then M1.rawBasisLong else M1.rawBasisShort).toNat) < M1.minMm.toNat :=
      Nat.not_lt_of_ge (Nat.le_max_left _ _)
    have hGe2 : ¬ max M1.minMm.toNat (marginReqNat (effNat L M2) M1.markPrice.toNat M1.mmBps.toNat +
        adlDustNat (effNat L M2) (if L.side = SIDE_LONG then M2.oiLong else M2.oiShort).toNat
          (if L.side = SIDE_LONG then M2.rawBasisLong else M2.rawBasisShort).toNat) < M1.minMm.toNat :=
      Nat.not_lt_of_ge (Nat.le_max_left _ _)
    simp only [hGe1, hGe2, ↓reduceIte]
    have hMax1 := Nat.le_max_left M1.minMm.toNat (marginReqNat (effNat L M1) M1.markPrice.toNat M1.mmBps.toNat +
      adlDustNat (effNat L M1) (if L.side = SIDE_LONG then M1.oiLong else M1.oiShort).toNat
        (if L.side = SIDE_LONG then M1.rawBasisLong else M1.rawBasisShort).toNat)
    have hMax2 := Nat.le_max_right M1.minMm.toNat (marginReqNat (effNat L M1) M1.markPrice.toNat M1.mmBps.toNat +
      adlDustNat (effNat L M1) (if L.side = SIDE_LONG then M1.oiLong else M1.oiShort).toNat
        (if L.side = SIDE_LONG then M1.rawBasisLong else M1.rawBasisShort).toNat)
    exact Nat.max_le.mpr ⟨by omega, by omega⟩

private def boundaryL : Leg :=
  { active := 1, side := SIDE_LONG, bankruptMark := 0, postOracle := 1,
    marketId := 1, market := ⟨0, 0, 0, 0⟩, rawBasis := 1_000_000, entryK := K_SCALE,
    posPnl := 0, cachedMm := 100, cachedIm := 200, lastRefreshSlot := 10, lockedMm := 100 }

private def boundaryM0 : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0,
    marketId := 1, dex := ⟨0, 0, 0, 0⟩, oracleAuth := ⟨0, 0, 0, 0⟩, markPrice := 1_000,
    lastOracleSlot := 10, windDownSlot := 0, exitWindow := 0, maxStaleness := 100,
    imBps := 2_000, mmBps := 1_000, liqFeeBps := 0, tradeFeeBps := 0, maxMoveBps := 0,
    maxOi := 0, realizedPool := 0, insurance := 0, totalPosPnl := 0, totalInsShares := 0,
    oiLong := 1_000_000, oiShort := 1_000_000, rawBasisLong := 1_000_000,
    rawBasisShort := 1_000_000, adlLong := ADL_ONE, adlShort := ADL_ONE, kLong := K_SCALE,
    kShort := K_SCALE, resolvedNum := 0, resolvedDen := 0, activeLegs := 2, minMm := 10,
    rewardAccrued := 0, rewardRecipient := ⟨0, 0, 0, 0⟩, fundingCfg := 0, premiumEwma := 0,
    insFronted := 0, insuranceAuth := ⟨0, 0, 0, 0⟩, buffer := 100, bufferAuth := ⟨0, 0, 0, 0⟩,
    cumFronted := 0, cumRepaid := 0, cumBadDebtPaid := 0 }

private def boundaryM1 : Market := { boundaryM0 with oiLong := 999_999, oiShort := 999_999 }

/-- Concrete #161 boundary proof: dropping `oiLong` by 1 from unreduced (`oiLong = rawBasisLong`)
    to reduced (`oiLong' = rawBasisLong - 1`) strictly increases `newMarginNat` by `+1` via the
    `adlDustMargin` discontinuity (`0 -> 1`). -/
theorem adlDust_jump_boundary :
    newMarginNat boundaryL boundaryM0 boundaryM0.mmBps = 100 ∧
    newMarginNat boundaryL boundaryM1 boundaryM1.mmBps = 101 ∧
    newMarginNat boundaryL boundaryM0 boundaryM0.mmBps <
      newMarginNat boundaryL boundaryM1 boundaryM1.mmBps := by
  decide +kernel

end Percolator.Verify.TypedLiqSameMktMath

#print axioms Percolator.Verify.TypedLiqSameMktMath.newMarginNat_mono_of_eff_le
#print axioms Percolator.Verify.TypedLiqSameMktMath.newMarginNat_slack_of_eff_le
#print axioms Percolator.Verify.TypedLiqSameMktMath.adlDust_jump_boundary
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktMath."
