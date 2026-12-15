/-
  Percolator.Verify.AbstractCore21Slices
  Per-slice pure Layer-2 Tier-A preservation proofs (`core9Step_tierA`, `core14Step_tierA`)
  for `AbstractCore21TierA` with both multi-DEX scoping and `PortfolioCapConserved`.
-/
import Percolator.Verify.AbstractCore21MultiDex
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCore21Slices

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractCorePoolOps Percolator.Verify.AbstractCorePoolInv AbstractCorePoolDemo
open Percolator.Verify.AbstractCoreAdminOps Percolator.Verify.AbstractCore14Demo
open Percolator.Verify.AbstractCore21CapHelpers Percolator.Verify.AbstractCore21Helpers
open Percolator.Verify.AbstractCore21MultiDex

private theorem core9Step_tierA (dexKey qMint vPda : Pubkey) {w w' : AbstractWorld}
    (hI : TierAInv dexKey qMint vPda w) (h9 : AbstractCore9Step w w')
    (hIso : ForeignVaultIsolated dexKey w w') : TierAStepPost dexKey qMint vPda w w' := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, _, _, _, hCap0⟩ := hI.dexBacked
  cases h9 with
  | core hC =>
    obtain ⟨op, hOp⟩ := hC
    cases op with
    | depositCollateral kD kP kS kV amt =>
      have hOp0 := hOp
      obtain ⟨d, p, _, _, hD, hP, hV, _, hPD, hDV, _, _, _, hNW, hVNW, hConS, rfl⟩ := hOp
      by_cases hEq : kD = dexKey
      · subst hEq
        obtain rfl := Option.some.inj (hD.symm.trans hD0)
        obtain rfl := Option.some.inj ((hDV ▸ hV0).symm.trans hV)
        have hC := hCon0
        unfold DexBucketsConserved at hC
        have h1 := u64_add_nat hNW
        have h2 := u64_add_nat (a := d.totalCapital) (b := amt) (by omega)
        exact stepPost_dep hI hD hV hDV hVNW rfl rfl rfl rfl rfl hConS
          (pflCap_upd1 hCap0 hP hPD rfl rfl (by
            dsimp only
            omega))
          hI.mktGlobal (mktFrz_refl kD w)
      · exact stepPost_foreignDep hI hEq hD0 hV0 hV
          ((hIso d0 vBal0 hD0 hV0).1 kD kP kS kV amt hEq hOp0) rfl rfl
          (pflCap_foreign_upd1 hCap0 hP (fun h => hEq (hPD.symm.trans h)) rfl rfl)
          hI.mktGlobal (mktFrz_refl dexKey w)
    | withdrawCollateral kD kP kT kV amt =>
      have hOp0 := hOp
      obtain ⟨d, p, _, dBal, hD, hP, hV, hDest, hPD, hDV, hNe, _, hLe, hVLe, _, _, hConS, rfl⟩ := hOp
      by_cases hEq : kD = dexKey
      · subst hEq
        obtain rfl := Option.some.inj (hD.symm.trans hD0)
        have hLeT := pflCap_credit_le hCap0 hP hPD
        have hAmtTot : amt.toNat ≤ d.totalCapital.toNat := by omega
        have h1 := u64_sub_nat hLe
        have h2 := u64_sub_nat hAmtTot
        have hOut : IsOutflowStep kD w _ := Or.inl ⟨kP, kT, kV, amt, hOp0⟩
        exact stepPost_wd hI hD hV hDV hNe hVLe rfl rfl rfl rfl rfl hConS
          (pflCap_upd1 hCap0 hP hPD rfl rfl (by
            dsimp only
            rw [h1, h2]
            omega))
          hI.mktGlobal (mktFrz_refl kD w) hOut
      · exact stepPost_foreignWd hI hEq hD0 hV0
          ((hIso d0 vBal0 hD0 hV0).2.1 kD kP kT kV amt hEq hOp0)
          (fun h => (hDest vBal0 h).symm ▸ Nat.le_add_right vBal0 amt.toNat) rfl rfl
          (pflCap_foreign_upd1 hCap0 hP (fun h => hEq (hPD.symm.trans h)) rfl rfl)
          hI.mktGlobal (mktFrz_refl dexKey w)
    | resolveMarket kD kM =>
      obtain ⟨d, m, _, m', hD, hM, hMD, _, _, _, _, _, _, hDust, rfl⟩ := hOp
      obtain ⟨_, hQ, hVP, hVB, hTC, hConD, _, hMD', _, _, _, _, _, _, _, _, _, hFrz, hMInv, _⟩ := hDust
      by_cases hEq : kD = dexKey
      · subst hEq
        obtain rfl := Option.some.inj (hD.symm.trans hD0)
        have hG0 := hI.mktGlobal kM m hM hMD
        exact stepPost_dexMkt hI hD hM (hConD hCon0) hQ hVP hVB (pflCap_of_eq hCap0 rfl hTC)
          (fun _ => hMInv ⟨hG0.1, hG0.2.1, hG0.2.2.1, Or.inr rfl, fun _ => rfl, fun _ => by
            rw [UInt64ArithAuto.toNat_min]
            exact Nat.min_le_right _ _⟩) (fun _ => hFrz) rfl rfl rfl
      · exact stepPost_foreignMkt hI hEq hD0 hV0 hM hMD (hMD'.trans hMD) rfl rfl rfl
          (pflCap_of_eq hCap0 rfl rfl)
    | claimResolved kD kM kP idx pay =>
      obtain ⟨d, m, p, _, _, _, hD, hM, hP, hMD, hPD, _, _, _, _, hLeR, hLeRes, hCapNW, hTotNW, _, hDust, hH', _, _,
        rfl⟩ := hOp
      obtain ⟨_, hQ, hVP, hVB, hTC, hConD, _, hMD', _, _, _, _, _, _, _, _, _, hFrz, hMInv, _⟩ := hDust
      by_cases hEq : kD = dexKey
      · subst hEq
        obtain rfl := Option.some.inj (hD.symm.trans hD0)
        have hG0 := hI.mktGlobal kM m hM hMD
        have h1 := u64_add_nat hCapNW
        have h2 := u64_add_nat hTotNW
        exact stepPost_dexMkt hI hD hM (hConD (by
            unfold DexBucketsConserved at hCon0 ⊢
            dsimp only
            have := u64_sub_nat hLeRes
            omega)) hQ hVP hVB
          (pflCap_upd1 hCap0 hP hPD rfl (by rw [hH']) (by
            rw [hTC, hH']
            dsimp only
            omega))
          (fun _ => hMInv ⟨hG0.1, hG0.2.1, hG0.2.2.1, hG0.2.2.2.1.elim (fun hZ => Or.inl (by
            have hP0 : pay = 0 := UInt64.toNat_inj.mp (by
              rw [hZ] at hLeR
              exact Nat.eq_zero_of_le_zero hLeR)
            rw [hZ, hP0]
            rfl)) Or.inr, hG0.2.2.2.2.1, hG0.2.2.2.2.2⟩) (fun _ => hFrz) rfl rfl rfl
      · exact stepPost_foreignMkt hI hEq hD0 hV0 hM hMD (hMD'.trans hMD) rfl rfl rfl
          (pflCap_foreign_upd1 hCap0 hP (fun h => hEq (hPD.symm.trans h)) rfl (by rw [hH']))
  | pool hP =>
    cases hP with
    | mk hOp =>
      cases ‹AbstractPoolOp› with
      | depositInsurance kD kM kS kV amt =>
        have hOp0 := hOp
        obtain ⟨d, m, _, _, hD, hM, hV, hMD, hDV, _, _, _, _, hVNW, _, hConS, rfl⟩ := hOp
        by_cases hEq : kD = dexKey
        · subst hEq
          obtain rfl := Option.some.inj (hD.symm.trans hD0)
          exact stepPost_dep hI hD hV hDV hVNW rfl rfl rfl rfl rfl hConS (pflCap_of_eq hCap0 rfl rfl)
            (mktGlobal_upd hI.mktGlobal fun _ => hI.mktGlobal kM m hM hMD) (mktFrz_upd hM fun _ => rfl)
        · exact stepPost_foreignDep hI hEq hD0 hV0 hV
            ((hIso d0 vBal0 hD0 hV0).2.2.1 kD kM kS kV amt hEq hOp0) rfl rfl (pflCap_of_eq hCap0 rfl rfl)
            (mktGlobal_upd hI.mktGlobal fun h => absurd (hMD.symm.trans h) hEq)
            (mktFrz_upd hM fun h => absurd (hMD.symm.trans h) hEq)
      | withdrawInsurance kD kM kT kV amt =>
        have hOp0 := hOp
        obtain ⟨d, m, _, _, hD, hM, hV, hMD, hDV, hNe, _, _, hVLe, _, hDest, hConS, rfl⟩ := hOp
        by_cases hEq : kD = dexKey
        · subst hEq
          obtain rfl := Option.some.inj (hD.symm.trans hD0)
          have hOut : IsOutflowStep kD w _ := Or.inr (Or.inl ⟨kM, kT, kV, amt, hOp0⟩)
          exact stepPost_wd hI hD hV hDV hNe hVLe rfl rfl rfl rfl rfl hConS (pflCap_of_eq hCap0 rfl rfl)
            (mktGlobal_upd hI.mktGlobal fun _ => hI.mktGlobal kM m hM hMD) (mktFrz_upd hM fun _ => rfl) hOut
        · exact stepPost_foreignWd hI hEq hD0 hV0
            ((hIso d0 vBal0 hD0 hV0).2.2.2.2.1 kD kM kT kV amt hEq hOp0)
            (fun h => Nat.le.intro (hDest vBal0 h).2.symm) rfl rfl (pflCap_of_eq hCap0 rfl rfl)
            (mktGlobal_upd hI.mktGlobal fun h => absurd (hMD.symm.trans h) hEq)
            (mktFrz_upd hM fun h => absurd (hMD.symm.trans h) hEq)
      | depositBuffer kD kM kS kV amt =>
        have hOp0 := hOp
        obtain ⟨d, m, _, _, hD, hM, hV, hMD, hDV, _, _, _, _, hVNW, _, hConS, rfl⟩ := hOp
        by_cases hEq : kD = dexKey
        · subst hEq
          obtain rfl := Option.some.inj (hD.symm.trans hD0)
          exact stepPost_dep hI hD hV hDV hVNW rfl rfl rfl rfl rfl hConS (pflCap_of_eq hCap0 rfl rfl)
            (mktGlobal_upd hI.mktGlobal fun _ => hI.mktGlobal kM m hM hMD) (mktFrz_upd hM fun _ => rfl)
        · exact stepPost_foreignDep hI hEq hD0 hV0 hV
            ((hIso d0 vBal0 hD0 hV0).2.2.2.1 kD kM kS kV amt hEq hOp0) rfl rfl (pflCap_of_eq hCap0 rfl rfl)
            (mktGlobal_upd hI.mktGlobal fun h => absurd (hMD.symm.trans h) hEq)
            (mktFrz_upd hM fun h => absurd (hMD.symm.trans h) hEq)
      | withdrawBuffer kD kM kT kV amt =>
        have hOp0 := hOp
        obtain ⟨d, m, _, _, hD, hM, hV, hMD, hDV, hNe, _, _, hVLe, _, hDest, hConS, rfl⟩ := hOp
        by_cases hEq : kD = dexKey
        · subst hEq
          obtain rfl := Option.some.inj (hD.symm.trans hD0)
          have hOut : IsOutflowStep kD w _ := Or.inr (Or.inr (Or.inl ⟨kM, kT, kV, amt, hOp0⟩))
          exact stepPost_wd hI hD hV hDV hNe hVLe rfl rfl rfl rfl rfl hConS (pflCap_of_eq hCap0 rfl rfl)
            (mktGlobal_upd hI.mktGlobal fun _ => hI.mktGlobal kM m hM hMD) (mktFrz_upd hM fun _ => rfl) hOut
        · exact stepPost_foreignWd hI hEq hD0 hV0
            ((hIso d0 vBal0 hD0 hV0).2.2.2.2.2.1 kD kM kT kV amt hEq hOp0)
            (fun h => Nat.le.intro (hDest vBal0 h).2.symm) rfl rfl (pflCap_of_eq hCap0 rfl rfl)
            (mktGlobal_upd hI.mktGlobal fun h => absurd (hMD.symm.trans h) hEq)
            (mktFrz_upd hM fun h => absurd (hMD.symm.trans h) hEq)
      | startWindDown kM =>
        obtain ⟨m, hM, _, _, rfl⟩ := hOp
        exact stepPost_nonOut hD0 hV0 hD0 hV0 (Nat.le_refl _)
          ⟨hI.dexBacked, mktGlobal_upd hI.mktGlobal fun hMD =>
            let hG0 := hI.mktGlobal kM m hM hMD
            ⟨hG0.1, hG0.2.1, hG0.2.2.1, hG0.2.2.2.1, hG0.2.2.2.2.1,
              fun h => nomatch (show STATUS_WINDDOWN = STATUS_RESOLVED from h)⟩⟩
          ⟨dexFrz_refl dexKey w, mktFrz_upd hM fun _ => rfl⟩

theorem core14Step_tierA (dexKey qMint vPda : Pubkey) {w w' : AbstractWorld}
    (hI : TierAInv dexKey qMint vPda w) (h14 : AbstractCore14Step dexKey w w')
    (hIso : ForeignVaultIsolated dexKey w w') : TierAStepPost dexKey qMint vPda w w' := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hQ0, hVP0, hCap0⟩ := hI.dexBacked
  cases h14 with
  | core9 h9 => exact core9Step_tierA dexKey qMint vPda hI h9 hIso
  | admin hAdm =>
    cases hAdm with
    | mk hOp =>
      cases ‹AbstractAdminOp› with
      | initDex kD kV _ _ _ _ =>
        obtain ⟨hNoD, hNoV, _, rfl⟩ := hOp
        have hNeD : kD ≠ dexKey := fun h => nomatch ((h ▸ hNoD).symm.trans hD0)
        have hNeV : kV ≠ d0.vaultPda := fun h => nomatch ((h ▸ hNoV).symm.trans hV0)
        exact stepPost_foreign hI hNeD hD0 hV0 rfl
          (by dsimp only
              rw [mapUpdate_ne _ _ (Ne.symm hNeV), hV0]) (Nat.le_refl _)
          (pflCap_of_eq hCap0 rfl rfl) hI.mktGlobal (mktFrz_refl dexKey w)
      | createMarket kD _ _ =>
        obtain ⟨d, hD, hNoM, _, _, _, _, _, hMInv, rfl⟩ := hOp
        by_cases hEq : kD = dexKey
        · subst hEq
          obtain rfl := Option.some.inj (hD.symm.trans hD0)
          exact stepPost_nonOut hD0 hV0 (mapUpdate_self ..) hV0 (Nat.le_refl _)
            ⟨⟨_, vBal0, mapUpdate_self .., hCon0, hV0, hVLe0, hQ0, hVP0, pflCap_of_eq hCap0 rfl rfl⟩,
              mktGlobal_upd hI.mktGlobal fun _ => hMInv⟩ ⟨dexFrz_upd hD rfl rfl, mktFrz_insert hNoM⟩
        · exact stepPost_foreign hI hEq hD0 hV0 rfl hV0 (Nat.le_refl _) (pflCap_of_eq hCap0 rfl rfl)
            (mktGlobal_upd hI.mktGlobal fun _ => hMInv) (mktFrz_insert hNoM)
      | createPortfolio _ _ _ =>
        obtain ⟨_, _, hNoP, rfl⟩ := hOp
        exact stepPost_pflOnly hI fun _ _ hC0 => pflCap_init_any hC0 hNoP rfl rfl rfl
      | updateOracle kM _ =>
        obtain ⟨m, hM, _, _, _, hDexEq, _, _, _, _, _, hFrz, hMInv, _, rfl⟩ := hOp
        exact stepPost_nonOut hD0 hV0 hD0 hV0 (Nat.le_refl _)
          ⟨hI.dexBacked, mktGlobal_upd hI.mktGlobal fun h => hMInv (hI.mktGlobal kM m hM (hDexEq ▸ h))⟩
          ⟨dexFrz_refl dexKey w, mktFrz_upd hM fun _ => hFrz⟩
      | claimReward kD kM kT kV amt =>
        have hOp0 := hOp
        obtain ⟨d, m, _, _, hD, hM, hV, hMD, hDV, hNe, _, _, hVLe, _, hDest, hConS, rfl⟩ := hOp
        by_cases hEq : kD = dexKey
        · subst hEq
          obtain rfl := Option.some.inj (hD.symm.trans hD0)
          have hOut : IsOutflowStep kD w _ := Or.inr (Or.inr (Or.inr (Or.inl ⟨kM, kT, kV, amt, hOp0⟩)))
          exact stepPost_wd hI hD hV hDV hNe hVLe rfl rfl rfl rfl rfl hConS (pflCap_of_eq hCap0 rfl rfl)
            (mktGlobal_upd hI.mktGlobal fun _ => hI.mktGlobal kM m hM hMD) (mktFrz_upd hM fun _ => rfl) hOut
        · exact stepPost_foreignWd hI hEq hD0 hV0
            ((hIso d0 vBal0 hD0 hV0).2.2.2.2.2.2.1 kD kM kT kV amt hEq hOp0)
            (fun h => Nat.le.intro (hDest vBal0 h).2.symm) rfl rfl (pflCap_of_eq hCap0 rfl rfl)
            (mktGlobal_upd hI.mktGlobal fun h => absurd (hMD.symm.trans h) hEq)
            (mktFrz_upd hM fun h => absurd (hMD.symm.trans h) hEq)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCore21Slices."

end Percolator.Verify.AbstractCore21Slices
