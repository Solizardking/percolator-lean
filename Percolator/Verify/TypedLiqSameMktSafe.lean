/-
  Issue #161 (Same-Market Mode-0 Safety & Mode-1 Margin-Field Invariance):
  Defines `Mode0LegSafe` and proves:
  1. `mode0Delta_preserves_firewall`: `Mode0MktDelta` + `Mode0LegSafe` preserves `MarginCoreEq`
     and `newMarginNat L0 M' M'.mmBps ≤ L0.lockedMm + L0.posPnl` (covering opposite-side wind-down,
     opposite-side already-reduced `oi < raw`, opposite-side cushion-slack, same-side active ADL,
     and same-side unreduced/zero wind-down).
  2. `mode1Rest_mfe`: unconditional `MarginFieldsEq` preservation across any `mode1Rest`
     (partial OR full takeover).
-/
import Percolator.Verify.TypedLiqSameMktMode0
import Percolator.Verify.TypedLiqTailPost
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify Percolator.Verify.TypedCoreExactRules Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqSettleSpec
open Percolator.Verify.TypedLiqTailPost
open Percolator.Verify.TypedLiqSameMktMath Percolator.Verify.TypedLiqSameMktWd
open Percolator.Verify.TypedLiqSameMktMode0

namespace Percolator.Verify.TypedLiqSameMktSafe

/-- Exact mode-0 safety condition under which a same-market mode-0 liquidation on victim side
    `vSide` keeps target leg `L0`'s firewall self-sufficient (`newMarginNat L0 M' ≤ lockedMm + posPnl`). -/
def Mode0LegSafe (M0 M' : Market) (L0 : Leg) (vSide : UInt8) : Prop :=
  ((vSide == SIDE_LONG) ≠ (L0.side == SIDE_LONG) ∧
    (M'.status = STATUS_WINDDOWN ∨
     (sideOi L0.side M0).toNat < (sideRaw L0.side M0).toNat ∨
     newMarginNat L0 M0 M0.mmBps + ((L0.rawBasis.toNat - 1) / 2_000_000 + 1) ≤
       L0.lockedMm.toNat + L0.posPnl.toNat)) ∨
  ((vSide == SIDE_LONG) = (L0.side == SIDE_LONG) ∧
    ((M'.status ≠ STATUS_WINDDOWN ∧ (vSide = SIDE_LONG ∨ vSide = SIDE_SHORT) ∧
      0 < (sideRaw L0.side M').toNat ∧ (sideOi L0.side M0).toNat ≤ (sideRaw L0.side M0).toNat) ∨
     (M'.status = STATUS_WINDDOWN ∧
      (sideOi L0.side M0 = sideRaw L0.side M0 ∨ sideOi L0.side M0 = 0))))

private theorem newMarginNat_eq_of_side_eq {L : Leg} {M1 M2 : Market} (hC : MarginCoreEq M1 M2)
    (hOi : sideOi L.side M2 = sideOi L.side M1) (hRaw : sideRaw L.side M2 = sideRaw L.side M1) :
    newMarginNat L M2 M2.mmBps = newMarginNat L M1 M1.mmBps := by
  unfold sideOi at hOi
  unfold sideRaw at hRaw
  have hEff : effNat L M2 = effNat L M1 := by
    unfold effNat
    simp only [hOi, hRaw]
  unfold newMarginNat
  simp only [hEff, hOi, hRaw, hC.markPrice, hC.mmBps, hC.minMm]

private theorem mode0Delta_of_mfe {M0 Ms M' : Market} {side : UInt8} {rawClose : UInt64}
    (hMfe : MarginFieldsEq M0 Ms) (hD : Mode0MktDelta side rawClose Ms M') :
    MarginCoreEq M0 M' ∧
    ((M'.status = STATUS_WINDDOWN ∧
        (if side = SIDE_LONG then M'.oiShort = M0.oiShort ∧ M'.rawBasisShort = M0.rawBasisShort
         else M'.oiLong = M0.oiLong ∧ M'.rawBasisLong = M0.rawBasisLong) ∧
        sideRaw side M' = sideRaw side M0 - rawClose ∧
        rawClose.toNat ≤ (sideRaw side M0).toNat ∧
        (sideOi side M0 = sideRaw side M0 → sideOi side M' = sideRaw side M') ∧
        (sideOi side M0 = 0 → sideOi side M' = 0)) ∨
     (M'.status ≠ STATUS_WINDDOWN ∧ ∃ eff : UInt64,
        eff.toNat ≤ min M0.oiLong.toNat M0.oiShort.toNat ∧
        M'.oiLong = M0.oiLong - eff ∧ M'.oiShort = M0.oiShort - eff ∧
        M'.rawBasisLong = M0.rawBasisLong - (if side = SIDE_LONG then rawClose else 0) ∧
        M'.rawBasisShort = M0.rawBasisShort - (if side = SIDE_SHORT then rawClose else 0) ∧
        (side = SIDE_LONG → rawClose.toNat ≤ M0.rawBasisLong.toNat) ∧
        (side = SIDE_SHORT → rawClose.toNat ≤ M0.rawBasisShort.toNat) ∧
        M'.oiLong ≤ M'.rawBasisLong ∧ M'.oiShort ≤ M'.rawBasisShort ∧
        ((side = SIDE_LONG ∨ side = SIDE_SHORT) → 0 < (sideRaw side M').toNat →
          (sideOi side M0).toNat ≤ (sideRaw side M0).toNat →
          (sideOi side M').toNat * (sideRaw side M0).toNat ≤
            (sideOi side M0).toNat * (sideRaw side M').toNat ∧
          (sideOi side M0 = sideRaw side M0 → sideOi side M' = sideRaw side M')))) := by
  have hOiS : sideOi side Ms = sideOi side M0 := by
    unfold sideOi
    rw [hMfe.oiLong, hMfe.oiShort]
  have hRawS : sideRaw side Ms = sideRaw side M0 := by
    unfold sideRaw
    rw [hMfe.rawBasisLong, hMfe.rawBasisShort]
  refine ⟨(MarginFieldsEq.toCore hMfe).trans hD.1, ?_⟩
  rcases hD.2 with hWd | hAct
  · left
    rw [hMfe.oiLong, hMfe.oiShort, hMfe.rawBasisLong, hMfe.rawBasisShort, hOiS, hRawS] at hWd
    exact hWd
  · right
    rcases hAct with ⟨hNW, hSt, eff, hE⟩
    rw [hMfe.oiLong, hMfe.oiShort, hMfe.rawBasisLong, hMfe.rawBasisShort, hOiS, hRawS] at hE
    exact ⟨hSt.symm ▸ hNW, eff, hE⟩

private theorem side_bool_eq {s1 s2 : UInt8} (h : (s1 == SIDE_LONG) = (s2 == SIDE_LONG)) :
    (s1 = SIDE_LONG ↔ s2 = SIDE_LONG) := by
  constructor
  · intro h1
    exact beq_iff_eq.mp (h.symm.trans (beq_iff_eq.mpr h1))
  · intro h2
    exact beq_iff_eq.mp (h.trans (beq_iff_eq.mpr h2))

private theorem side_bool_ne {s1 s2 : UInt8} (h : (s1 == SIDE_LONG) ≠ (s2 == SIDE_LONG)) :
    (s1 = SIDE_LONG ↔ s2 ≠ SIDE_LONG) := by
  constructor
  · intro h1 h2
    exact h (by rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2])
  · intro h2
    have hf : (s2 == SIDE_LONG) = false := beq_false_of_ne h2
    cases hb : (s1 == SIDE_LONG)
    · exact absurd (hb.trans hf.symm) h
    · exact beq_iff_eq.mp hb

private theorem sideOi_congr {s1 s2 : UInt8} {M : Market} (h : s1 = SIDE_LONG ↔ s2 = SIDE_LONG) :
    sideOi s1 M = sideOi s2 M := by
  unfold sideOi
  by_cases h1 : s1 = SIDE_LONG
  · simp [h1, h.mp h1]
  · simp [h1, mt h.mpr h1]

private theorem sideRaw_congr {s1 s2 : UInt8} {M : Market} (h : s1 = SIDE_LONG ↔ s2 = SIDE_LONG) :
    sideRaw s1 M = sideRaw s2 M := by
  unfold sideRaw
  by_cases h1 : s1 = SIDE_LONG
  · simp [h1, h.mp h1]
  · simp [h1, mt h.mpr h1]

/-- Translates `Mode0MktDelta` + `Mode0LegSafe` into firewall preservation
    `newMarginNat L0 M' M'.mmBps ≤ L0.lockedMm + L0.posPnl`. -/
theorem mode0Delta_preserves_firewall {M0 Ms M' : Market} {L0 : Leg} {vSide : UInt8} {rawClose : UInt64}
    (hMfe : MarginFieldsEq M0 Ms) (hD : Mode0MktDelta vSide rawClose Ms M')
    (hSide : L0.side ≠ SIDE_FLAT) (hRaw : 0 < L0.rawBasis.toNat)
    (hFire : newMarginNat L0 M0 M0.mmBps ≤ L0.lockedMm.toNat + L0.posPnl.toNat)
    (hSafe : Mode0LegSafe M0 M' L0 vSide) :
    MarginCoreEq M0 M' ∧ newMarginNat L0 M' M'.mmBps ≤ L0.lockedMm.toNat + L0.posPnl.toNat := by
  obtain ⟨hCore, hArm⟩ := mode0Delta_of_mfe hMfe hD
  refine ⟨hCore, ?_⟩
  rcases hSafe with ⟨hOpp, hOppSafe⟩ | ⟨hSame, hSameSafe⟩
  · have hIff := side_bool_ne hOpp
    rcases hArm with ⟨_, hOppEq, _, _, _, _⟩ | ⟨hNW, eff, hEffMin, hOiL, hOiS, hRL, hRS, _, _, _, _, _⟩
    · have hPair : sideOi L0.side M' = sideOi L0.side M0 ∧ sideRaw L0.side M' = sideRaw L0.side M0 := by
        unfold sideOi sideRaw
        by_cases hL : L0.side = SIDE_LONG
        · have hV : vSide ≠ SIDE_LONG := fun hv => hIff.mp hv hL
          simp only [hL, ↓reduceIte]
          simpa only [hV, ↓reduceIte] using hOppEq
        · have hV : vSide = SIDE_LONG := hIff.mpr hL
          simp only [hL, ↓reduceIte]
          simpa only [hV, ↓reduceIte] using hOppEq
      rw [newMarginNat_eq_of_side_eq hCore hPair.1 hPair.2]
      exact hFire
    · have hRawEq : sideRaw L0.side M' = sideRaw L0.side M0 := by
        unfold sideRaw
        by_cases hL : L0.side = SIDE_LONG
        · have hV : vSide ≠ SIDE_LONG := fun hv => hIff.mp hv hL
          simp only [hL, ↓reduceIte, hRL, hV, UInt64.sub_zero]
        · have hV : vSide = SIDE_LONG := hIff.mpr hL
          have hVS : vSide ≠ SIDE_SHORT := by
            rw [hV]
            decide
          simp only [hL, ↓reduceIte, hRS, hVS, UInt64.sub_zero]
      have hOiLe : (sideOi L0.side M').toNat ≤ (sideOi L0.side M0).toNat := by
        unfold sideOi
        by_cases hL : L0.side = SIDE_LONG
        · simp only [hL, ↓reduceIte, hOiL]
          rw [MathAuto.toNat_sub_eq (by omega)]
          omega
        · simp only [hL, ↓reduceIte, hOiS]
          rw [MathAuto.toNat_sub_eq (by omega)]
          omega
      have hEffLe : effNat L0 M' ≤ effNat L0 M0 := by
        rw [effNat_eq_ceilNat hSide hRaw, effNat_eq_ceilNat hSide hRaw, hRawEq]
        exact effQtyCeilNat_mono_oi hOiLe
      rcases hOppSafe with hWd | hRed | hSlack
      · exact absurd hWd hNW
      · exact Nat.le_trans
          (newMarginNat_mono_of_eff_le hCore hSide hRaw hEffLe (Or.inr (Or.inr ⟨by omega, hRed⟩))) hFire
      · exact Nat.le_trans (newMarginNat_slack_of_eff_le hCore hSide hRaw hEffLe) hSlack
  · have hIff := side_bool_eq hSame
    have hOiV0 : sideOi vSide M0 = sideOi L0.side M0 := sideOi_congr hIff
    have hRawV0 : sideRaw vSide M0 = sideRaw L0.side M0 := sideRaw_congr hIff
    have hOiV' : sideOi vSide M' = sideOi L0.side M' := sideOi_congr hIff
    have hRawV' : sideRaw vSide M' = sideRaw L0.side M' := sideRaw_congr hIff
    rcases hArm with ⟨hWd, _, hRawSub, hRawLe, hEq1, hZ1⟩ | ⟨hNW, _, _, _, _, hRL, hRS, hSubL, hSubS, hLeL, hLeS, hAct⟩
    · rcases hSameSafe with ⟨hNW, _, _, _⟩ | ⟨_, hEq0 | hZ0⟩
      · exact absurd hWd hNW
      · have hEq' : sideOi L0.side M' = sideRaw L0.side M' := by
          rw [← hOiV', ← hRawV']
          exact hEq1 (by rw [hOiV0, hRawV0, hEq0])
        have hEffLe : effNat L0 M' ≤ effNat L0 M0 := by
          rw [effNat_eq_ceilNat hSide hRaw, effNat_eq_ceilNat hSide hRaw, hEq0, hEq']
          unfold effQtyCeilNat
          by_cases h0 : (sideRaw L0.side M0).toNat = 0
          · have hRawV0Z : (sideRaw vSide M0).toNat = 0 := by rw [hRawV0, h0]
            have hRc0 : rawClose = 0 := UInt64.toNat_inj.mp (Nat.le_zero.mp (hRawV0Z ▸ hRawLe))
            have h0' : (sideRaw L0.side M').toNat = 0 := by
              rw [← hRawV', hRawSub, hRc0, UInt64.sub_zero, hRawV0, h0]
            simp [h0, h0']
          · by_cases h0' : (sideRaw L0.side M').toNat = 0
            · simp [h0, h0']
            · simp [h0, h0']
        exact Nat.le_trans (newMarginNat_mono_of_eff_le hCore hSide hRaw hEffLe
          (Or.inr (Or.inl (Nat.le_of_eq (congrArg UInt64.toNat hEq'.symm))))) hFire
      · have hZ' : sideOi L0.side M' = 0 := by
          rw [← hOiV']
          exact hZ1 (by rw [hOiV0, hZ0])
        have hEff0 : effNat L0 M' = 0 := by
          rw [effNat_eq_ceilNat hSide hRaw, hZ', UInt64.toNat_zero]
          unfold effQtyCeilNat
          by_cases h0 : (sideRaw L0.side M').toNat = 0
          · simp [h0]
          · have hpos : ¬ (sideRaw L0.side M').toNat ≤ 0 := by omega
            simp only [h0, hpos, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
            exact Nat.div_eq_of_lt (by omega)
        rw [newMarginNat_of_eff_zero hSide hRaw hEff0, hCore.minMm]
        exact Nat.le_trans (minMm_le_newMarginNat (M := M0) (bps := M0.mmBps) hSide hRaw) hFire
    · rcases hSameSafe with ⟨_, hVls, hRaw'Pos, hOiLe0⟩ | ⟨hWd, _⟩
      · have hOiLe' : (sideOi L0.side M').toNat ≤ (sideRaw L0.side M').toNat := by
          unfold sideOi sideRaw
          by_cases hL : L0.side = SIDE_LONG
          · simpa only [hL, ↓reduceIte] using UInt64.le_iff_toNat_le.mp hLeL
          · simpa only [hL, ↓reduceIte] using UInt64.le_iff_toNat_le.mp hLeS
        have hRaw0Pos : 0 < (sideRaw L0.side M0).toNat := by
          by_cases hL : L0.side = SIDE_LONG
          · have hV : vSide = SIDE_LONG := hIff.mpr hL
            unfold sideRaw at hRaw'Pos ⊢
            simp only [hL, ↓reduceIte, hRL, hV] at hRaw'Pos ⊢
            rw [MathAuto.toNat_sub_eq (hSubL hV)] at hRaw'Pos
            omega
          · have hV : vSide ≠ SIDE_LONG := fun hv => hL (hIff.mp hv)
            rcases hVls with hVL | hVS
            · exact absurd hVL hV
            · unfold sideRaw at hRaw'Pos ⊢
              simp only [hL, ↓reduceIte, hRS, hVS] at hRaw'Pos ⊢
              rw [MathAuto.toNat_sub_eq (hSubS hVS)] at hRaw'Pos
              omega
        obtain ⟨hRat, hEqPres⟩ := hAct hVls (hRawV'.symm ▸ hRaw'Pos) (hOiV0.symm ▸ hRawV0.symm ▸ hOiLe0)
        rw [hOiV', hRawV', hOiV0, hRawV0] at hRat hEqPres
        have hEffLe : effNat L0 M' ≤ effNat L0 M0 := by
          rw [effNat_eq_ceilNat hSide hRaw, effNat_eq_ceilNat hSide hRaw]
          exact effQtyCeilNat_mono_ratio hRaw0Pos hRaw'Pos hOiLe' hRat
        by_cases hEq0 : sideOi L0.side M0 = sideRaw L0.side M0
        · have hEq' := hEqPres hEq0
          exact Nat.le_trans (newMarginNat_mono_of_eff_le hCore hSide hRaw hEffLe
            (Or.inr (Or.inl (Nat.le_of_eq (congrArg UInt64.toNat hEq'.symm))))) hFire
        · have hLt0 : (sideOi L0.side M0).toNat < (sideRaw L0.side M0).toNat :=
            Nat.lt_of_le_of_ne hOiLe0 (fun h => hEq0 (UInt64.toNat_inj.mp h))
          exact Nat.le_trans
            (newMarginNat_mono_of_eff_le hCore hSide hRaw hEffLe (Or.inr (Or.inr ⟨hRaw0Pos, hLt0⟩))) hFire
      · exact absurd hWd hNW

/-- Unconditional `MarginFieldsEq` preservation across ANY `mode1Rest` (partial or full). -/
theorem mode1Rest_mfe {dex mkt pfl lq : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr pfl.dataPtr lq.dataPtr mkt.keyPtr)
    {side : UInt8} {rawClose curSlot mid freshCtx oi : UInt64}
    {sFee sPost : SvmState} (room : StackRoom sFee (56 + 40 + 320 + 40))
    (h : mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oi sFee = .ok () sPost) :
    MarginFieldsEq (Market.read sFee mkt.dataPtr) (Market.read sPost mkt.dataPtr) := by
  unfold mode1Rest at h
  obtain ⟨_, h⟩ := bind_require_ok h
  obtain ⟨liqSlot, s4, hfind, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hs8, _, _, hMk4, _⟩ :=
    findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW sFee s4 hfind
  obtain ⟨_, hA4, _, _, _, _, hsp4, _⟩ := TypedTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ hfind
  have hR4 : StackRoom s4 (56 + 40 + 320 + 40) := room.of_sp_eq hsp4
  obtain ⟨_, h⟩ := bind_require_ok (bind_loadU8_ok h)
  obtain ⟨_, s6, hset, h⟩ := (bind_ok_iff ..).mp h
  have hMfe6 := (settleAndRefreshLeg_margin_and_settled tf.pf hs8 (hR4.mono (by omega)) hset).1
  obtain ⟨_, _, _, _, _, _, st6, _⟩ :=
    TypedTradeWire3.settleAndRefreshLeg_pres tf.pf hs8 curSlot hA4 (hR4.mono (by omega)) hset
  have hR6 : StackRoom s6 (40 + 320 + 40) := st6.room_after (need := 40 + 320 + 40) hR4
  obtain ⟨_, s7, hcr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, c7, _⟩ := rawLeg_effect (side := some side) tf.pf hs8 (hR6.mono (by omega)) hcr
  have hMfe7 : MarginFieldsEq (Market.read s6 mkt.dataPtr) (Market.read s7 mkt.dataPtr) := by
    rw [c7.rm]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have st7 : StackStep s6 s7 40 := creditLegRaw_stack tf.pf hs8 s6 s7 (hR6.mono (by omega)) hcr
  have hR7 : StackRoom s7 (320 + 40) := st7.room_after (need := 320 + 40) hR6
  obtain ⟨_, s8, hIm, hDF⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hm8, st8⟩ := requirePortfolioIm_stack _ _ _ (hR7.mono (by omega)) hIm
  have hMk8 : Market.read s8 mkt.dataPtr = Market.read s7 mkt.dataPtr :=
    Market.read_eq_of_memStackOr pf.vm hm8 (fun _ _ hx => hx)
  obtain ⟨_, sDeb, hDeb, hFree⟩ := (bind_ok_iff ..).mp hDF
  obtain ⟨_, _, ⟨a, hMDeb⟩, _⟩ := debitLegRaw_preserves_inv pf hi s8 sDeb (st8.room_after (need := 40) hR7) hDeb
  have hMPost : Market.read sPost mkt.dataPtr = {Market.read s8 mkt.dataPtr with activeLegs := a} :=
    ((freeLegIfEmpty_preserves_lockedMm pf hi sDeb sPost hFree).2.2.2.1).trans hMDeb
  have hMfe4 : MarginFieldsEq (Market.read sFee mkt.dataPtr) (Market.read s4 mkt.dataPtr) := by
    rw [hMk4]
    exact MarginFieldsEq.refl _
  have hMfe8 : MarginFieldsEq (Market.read s7 mkt.dataPtr) (Market.read s8 mkt.dataPtr) := by
    rw [hMk8]
    exact MarginFieldsEq.refl _
  have hMfeP : MarginFieldsEq (Market.read s8 mkt.dataPtr) (Market.read sPost mkt.dataPtr) := by
    rw [hMPost]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ((hMfe4.trans hMfe6).trans (hMfe7.trans hMfe8)).trans hMfeP

end Percolator.Verify.TypedLiqSameMktSafe

#print axioms Percolator.Verify.TypedLiqSameMktSafe.mode0Delta_preserves_firewall
#print axioms Percolator.Verify.TypedLiqSameMktSafe.mode1Rest_mfe
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktSafe."
