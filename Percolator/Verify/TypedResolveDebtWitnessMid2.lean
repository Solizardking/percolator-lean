import Percolator.Verify.TypedResolveDebtWitnessMid1
import Percolator.Verify.TypedOracleChain

/-!
Single upward oracle step (`tick +2` + Op 4 `UpdateOracle`) preserving `OpenAt` and zero debt.
-/

namespace Percolator.Verify.TypedResolveDebtWitnessMid2

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.Verify.ChainLiveness
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedGenesisReachable
open Percolator.Verify.TypedResolveFrontedDebt
open Percolator.Verify.TypedResolveDebtBase Percolator.Verify.TypedResolveDebtSteps
open Percolator.Verify.TypedResolveDebtTrace
open Percolator.Verify.TypedResolveDebtWitnessFixture
open Percolator.Verify.TypedResolveDebtWitnessMidA Percolator.Verify.TypedResolveDebtWitnessMid1
open Percolator.Verify.TypedOracleChain

theorem oracleUpStep {px px' sl : UInt64} {c : Chain}
    (hPxLo : 1000 ≤ px.toNat) (hPxHi : px.toNat ≤ 1771) (hStepLt : px < px') (hPx'Hi : px'.toNat ≤ 1771)
    (hClamp : (px' - px).toNat ≤ px.toNat * 1000 / 10000) (hSlFit : sl.toNat + 2 < 2 ^ 64)
    (hO : OpenAt px sl c) :
    ∃ c' log',
      DebtChainTrace wW log' c c' ∧
      (∀ r ∈ log', AllActiveNoSatLoss wPid r.pre) ∧
      traceUncoveredDebt log' wMkt = 0 ∧
      OpenAt px' (sl + 2) c' := by
  let cT : Chain := { c with slot := sl + 2 }
  have hTick := wStep_append (.refl c) rfl rfl (DebtChainStep.tick (c := c) (c' := cT) rfl)
    (fun _ h => by cases h) (openAt_noSat hPxLo hPxHi hO) rfl rfl
  obtain ⟨m, hm, hmO, hmS, hmR⟩ := hO.mkt
  have hB : AgaveTxBounds cT (updateOracleMetas wMkt wOracle) [wOracle] (updateOracleIx px') :=
    wBounds hO.db (by decide) (by decide) (by rw [updateOracleIx_size]
                                              decide)
  have hM : Market.readBytes m.data = wMktAt px sl := hmR
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have hSlGt : sl < sl + 2 := UInt64.lt_iff_toNat_lt.mpr (by
    rw [u64_add_toNat_noWrap hSlFit, h2]
    omega)
  have hNotConsec : ((sl + 2) == sl + 1) = false := beq_false_of_ne (fun h => by
    have hEq := congrArg UInt64.toNat h
    rw [u64_add_toNat_noWrap hSlFit, u64_add_toNat_noWrap (by omega), h1, h2] at hEq
    omega)
  have hPxLePx' : px.toNat < px'.toNat := UInt64.lt_iff_toNat_lt.mp hStepLt
  have hDiffEq : (px' - px).toNat = px'.toNat - px.toNat :=
    UInt64.toNat_sub_of_le px' px (UInt64.le_of_lt hStepLt)
  have h1000 : (1000 : UInt64).toNat = 1000 := rfl
  have hPxDiff : (px - 1000).toNat = px.toNat - 1000 :=
    UInt64.toNat_sub_of_le px 1000 (UInt64.le_iff_toNat_le.mpr hPxLo)
  have hPx'Diff : (px' - 1000).toNat = px'.toNat - 1000 :=
    UInt64.toNat_sub_of_le px' 1000 (UInt64.le_iff_toNat_le.mpr (by omega))
  have hKSc : K_SCALE.toNat = 10_000 := rfl
  have hKZ : K_ZERO.toNat = 0x4000000000000000 := rfl
  have hPS : POS_SCALE.toNat = 1_000_000 := rfl
  have hMMN : MAX_MKT_NOTIONAL.toNat = 100_000_000_000_000_000 := rfl
  have hBP : BPS_DEN.toNat = 10000 := rfl
  have hKAdd : ((px - 1000) * K_SCALE).toNat = (px.toNat - 1000) * 10_000 := by
    rw [UInt64.toNat_mul, hPxDiff, hKSc, Nat.mod_eq_of_lt (by omega)]
  have hKStep : ((px' - px) * K_SCALE).toNat = (px'.toNat - px.toNat) * 10_000 := by
    rw [UInt64.toNat_mul, hDiffEq, hKSc, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t, hDisp, _, ⟨m', hm', hm'O, hm'S, hm'R⟩, hCl⟩ :=
    op4_updateOracle_up_constructive cT wPid wMkt wOracle m px' hB (by decide) hm hmO hmS
      (hM ▸ rfl) (hM ▸ rfl) (hM ▸ rfl) (hM ▸ hSlGt) (hM ▸ hStepLt)
      (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hPx'Hi (by decide)))
      ⟨by rw [hM]
          exact show 0 < POS_SCALE.toNat from by decide, by rw [hM]
                                                            rfl⟩
      ⟨by rw [hM]
          exact show 0 < POS_SCALE.toNat from by decide, by rw [hM]
                                                            rfl⟩ (hM ▸ rfl)
      (by
        dsimp only
        rw [hM]
        simp only [wMktAt, wMktInit, cT, hNotConsec, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h1000, hBP]
        exact ⟨by omega, hClamp⟩)
      (by
        dsimp only
        rw [hM]
        change (POS_SCALE.toNat * px'.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat
        rw [hPS, hMMN]
        omega)
      (by
        dsimp only
        rw [hM]
        refine ⟨by change (px' - px).toNat * K_SCALE.toNat < 2 ^ 64
                   rw [hDiffEq, hKSc]
                   omega, ?_, ?_, ?_⟩
        · change (K_ZERO + (px - 1000) * K_SCALE).toNat + (px' - px).toNat * K_SCALE.toNat < 2 ^ 64
          rw [u64_add_toNat_noWrap (by rw [hKAdd]
                                       omega), hKAdd, hDiffEq, hKSc]
          omega
        · change (px' - px).toNat * K_SCALE.toNat ≤ (K_ZERO - (px - 1000) * K_SCALE).toNat
          have hLeK : ((px - 1000) * K_SCALE).toNat ≤ K_ZERO.toNat := by
            rw [hKAdd]
            omega
          have hSubK : (K_ZERO - (px - 1000) * K_SCALE).toNat = K_ZERO.toNat - ((px - 1000) * K_SCALE).toNat :=
            UInt64.toNat_sub_of_le K_ZERO ((px - 1000) * K_SCALE) (UInt64.le_iff_toNat_le.mpr hLeK)
          rw [hSubK, hKAdd, hDiffEq, hKSc]
          omega
        · change POS_SCALE.toNat * ((px' - px).toNat * K_SCALE.toNat) / POS_SCALE.toNat < 2 ^ 64
          rw [Nat.mul_div_cancel_left _ (by omega), hDiffEq, hKSc]
          omega)
  let c' := commitTx cT (updateOracleMetas wMkt wOracle) [wOracle] t
  have hUO_sz : 0 < (updateOracleIx px').size := by
    rw [updateOracleIx_size]
    decide
  have hNoT : AllActiveNoSatLoss wPid cT := fun mk mA pk pA j => openAt_noSat hPxLo hPxHi hO mk mA pk pA j
  have hStep := wStep_append hTick.1 rfl rfl
    (wLiveStep (o := .updateOracle) hB hUO_sz (updateOracleIx_op px') (by decide) (fun h => by cases h) hDisp)
    hTick.2.1 hNoT hTick.2.2 rfl
  have hm'Eq : Market.readBytes m'.data = wMktAt px' (sl + 2) := by
    rw [hm'R, hM]
    unfold wMktAt
    have hKL' : K_ZERO + (px - 1000) * K_SCALE + (px' - px) * K_SCALE = K_ZERO + (px' - 1000) * K_SCALE := by
      apply UInt64.toNat_inj.mp
      have hK' : ((px' - 1000) * K_SCALE).toNat = (px'.toNat - 1000) * 10_000 := by
        rw [UInt64.toNat_mul, hPx'Diff, hKSc, Nat.mod_eq_of_lt (by omega)]
      have hL1 : (K_ZERO + (px - 1000) * K_SCALE).toNat = K_ZERO.toNat + (px.toNat - 1000) * 10_000 := by
        rw [u64_add_toNat_noWrap (by rw [hKAdd]
                                     omega), hKAdd]
      rw [u64_add_toNat_noWrap (by rw [hL1, hKStep]
                                   omega), hL1, hKStep,
        u64_add_toNat_noWrap (by rw [hK']
                                 omega), hK']
      omega
    have hKS' : K_ZERO - (px - 1000) * K_SCALE - (px' - px) * K_SCALE = K_ZERO - (px' - 1000) * K_SCALE := by
      apply UInt64.toNat_inj.mp
      have hK' : ((px' - 1000) * K_SCALE).toNat = (px'.toNat - 1000) * 10_000 := by
        rw [UInt64.toNat_mul, hPx'Diff, hKSc, Nat.mod_eq_of_lt (by omega)]
      have hSub1 : (K_ZERO - (px - 1000) * K_SCALE).toNat = K_ZERO.toNat - (px.toNat - 1000) * 10_000 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hKAdd]
                                                                       omega)), hKAdd]
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hSub1, hKStep]
                                                                     omega)), hSub1, hKStep,
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hK']
                                                                   omega)), hK']
      omega
    dsimp only
    rw [hKL', hKS']
  have hDb' : NonPayerBounded c' := npb_step hO.db (ks := [wMkt])
    (fun k hk => hCl k (by simp_all)) (fun k a hk _ ha => by
      simp at hk
      subst hk
      rw [hm'] at ha
      cases ha
      exact (hm'S.trans hmS) ▸ (by decide))
  refine ⟨c', _, hStep.1, hStep.2.1, hStep.2.2, ⟨rfl, hDb', ?_, ⟨m', hm', hm'O, hm'S.trans hmS, hm'Eq⟩,
    ?_, ?_, ?_, ?_, ?_, fun k hD hV hP hM hW hL hI hTW hTL =>
      (hCl k hM).trans (hO.clean k hD hV hP hM hW hL hI hTW hTL)⟩⟩
  · obtain ⟨d, hd, rest⟩ := hO.dex
    exact ⟨d, (hCl wDex (by decide)).trans hd, rest⟩
  · obtain ⟨fW, hfW, rest⟩ := hO.pflW
    exact ⟨fW, (hCl wPflW (by decide)).trans hfW, rest⟩
  · obtain ⟨fL, hfL, rest⟩ := hO.pflL
    exact ⟨fL, (hCl wPflL (by decide)).trans hfL, rest⟩
  · obtain ⟨v, hv, rest⟩ := hO.vlt
    exact ⟨v, (hCl wVlt (by decide)).trans hv, rest⟩
  · intro pk pA ha hp
    by_cases hMk : pk = wMkt
    · subst hMk
      rw [hm'] at ha
      cases ha
      exact absurd ((congrArg Market.magic hm'Eq).symm.trans hp.2.2) (by decide : MAGIC_MARKET ≠ MAGIC_PORTFOLIO)
    · exact hO.onlyPfl pk pA ((hCl pk hMk).symm.trans ha) hp
  · intro mk mA ha hm2
    exact if hMk : mk = wMkt then hMk else hO.onlyMkt mk mA ((hCl mk hMk).symm.trans ha) hm2

#print axioms oracleUpStep

end Percolator.Verify.TypedResolveDebtWitnessMid2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtWitnessMid2."
