/-
  Percolator.Verify.AbstractCore21TierASlices
  Per-slice pure Layer-2 Tier-A preservation proofs (`maintStep_tierA`, `tradeStep_tierA`)
  for `AbstractCore21TierA` with both multi-DEX scoping and `PortfolioCapConserved`.
-/
import Percolator.Verify.AbstractCore21Slices
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCore21TierASlices

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractCoreMaintOps Percolator.Verify.AbstractCoreTradeOps
open Percolator.Verify.AbstractCore21CapHelpers Percolator.Verify.AbstractCore21Helpers
open Percolator.Verify.AbstractCore21MultiDex

theorem maintStep_tierA (dexKey qMint vPda : Pubkey) {w w' : AbstractWorld}
    (hI : TierAInv dexKey qMint vPda w) (hM : AbstractMaintStep w w') :
    TierAStepPost dexKey qMint vPda w w' := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, _, _, _, hCap0⟩ := hI.dexBacked
  obtain ⟨op, hOp⟩ := hM
  cases op with
  | setPortfolioMatcher _ _ _ =>
    obtain ⟨p, hP, _, rfl⟩ := hOp
    exact stepPost_pflOnly hI fun _ _ hC0 => pflCap_matcher hC0 hP rfl rfl rfl
  | closePortfolio _ _ =>
    obtain ⟨p, hP, _, hCZ, hLZ, _, _, rfl⟩ := hOp
    exact stepPost_pflOnly hI fun _ _ hC0 => pflCap_close hC0 hP (by
        rw [hCZ, hLZ]
        rfl)
      (AbstractCoreMaintBridge.mapRemove_self ..) (fun _ hne => AbstractCoreMaintBridge.mapRemove_ne _ hne)
  | closeMarket _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hOp
    exact stepPost_nonOut hD0 hV0 hD0 hV0 (Nat.le_refl _)
      ⟨hI.dexBacked, mktGlobal_remove hI.mktGlobal⟩ ⟨dexFrz_refl dexKey w, mktFrz_remove⟩
  | clearDeadLeg kD kM _ =>
    obtain ⟨d, m, p, _, m', p', hD, hM, hP, hMD, hPD, hMD', hPD', _, _, hKeep, _, hCred, rfl⟩ := hOp
    by_cases hEq : kD = dexKey
    · subst hEq
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      obtain ⟨hMI', hFrz, hQ, hVP, hVB, hCon'⟩ := hKeep (hI.mktGlobal kM m hM hMD) hCon0
      exact stepPost_dexMkt hI hD hM hCon' hQ hVP hVB (pflCap_upd1 hCap0 hP hPD rfl (hPD'.trans hPD.symm) hCred)
        (fun _ => hMI') (fun _ => hFrz) rfl rfl rfl
    · exact stepPost_foreignMkt hI hEq hD0 hV0 hM hMD hMD' rfl rfl rfl
        (pflCap_foreign_upd1 hCap0 hP (fun h => hEq (hPD.symm.trans h)) rfl (hPD'.trans hPD.symm))

theorem tradeStep_tierA (dexKey qMint vPda : Pubkey) {w w' : AbstractWorld}
    (hI : TierAInv dexKey qMint vPda w) (hT : AbstractTradeStep w w')
    (hIso : ForeignVaultIsolated dexKey w w') : TierAStepPost dexKey qMint vPda w w' := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hQ0, hVP0, hCap0⟩ := hI.dexBacked
  obtain ⟨op, hOp⟩ := hT
  cases op with
  | refreshLeg kD kM _ =>
    obtain ⟨d, _, m, m', p, p', hD, hM, hP, hMD, hPD, hK, hMD', hPD', _, _, hCred, rfl⟩ := hOp
    by_cases hEq : kD = dexKey
    · subst hEq
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      obtain ⟨hMI', hFrz, hQ, hVP, hVB, hCon'⟩ := hK (hI.mktGlobal kM m hM hMD) hCon0
      exact stepPost_dexMkt hI hD hM hCon' hQ hVP hVB (pflCap_upd1 hCap0 hP hPD rfl hPD' hCred)
        (fun _ => hMI') (fun _ => hFrz) rfl rfl rfl
    · exact stepPost_foreignMkt hI hEq hD0 hV0 hM hMD (hMD'.trans hMD) rfl rfl rfl
        (pflCap_foreign_upd1 hCap0 hP (fun h => hEq (hPD.symm.trans h)) rfl hPD')
  | trade kD kM _ _ =>
    obtain ⟨d, _, m, _, pL, pL', pS, pS', hD, hM, hPL, hPS, hNe, hPLD, hPSD, hDP, hMP,
      hPL'D, hPS'D, _, _, hCred, rfl⟩ := hOp
    by_cases hEq : kD = dexKey
    · subst hEq
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      exact stepPost_dexMkt hI hD hM (hDP.2.2.2.2 hCon0) hDP.2.1 hDP.2.2.1 hDP.2.2.2.1
        (pflCap_upd2 hCap0 hNe hPL hPLD hPL'D hPS hPSD hPS'D rfl hCred)
        (fun h => hMP.2.2.2.2.2.2.2 (hI.mktGlobal kM m hM (hMP.2.1 ▸ h))) (fun _ => hMP.2.2.2.2.2.2.1) rfl rfl rfl
    · exact stepPost_foreign hI hEq hD0 hV0 rfl hV0 (Nat.le_refl _)
        (pflCap_foreign_upd2 hCap0 hNe hPL (fun h => hEq (hPLD.symm.trans h)) hPL'D
          hPS (fun h => hEq (hPSD.symm.trans h)) hPS'D rfl)
        (mktGlobal_upd hI.mktGlobal fun h => hMP.2.2.2.2.2.2.2 (hI.mktGlobal kM m hM (hMP.2.1 ▸ h)))
        (mktFrz_upd hM fun _ => hMP.2.2.2.2.2.2.1)
  | liquidate kD kM kV kVa isTk fee =>
    have hOp0 := hOp
    obtain ⟨d, d', m, m', pV, pV', pfls', spl', hD, hM, hV, hMD, hVD, hDV, hK,
      hMD', hVD', hP2, hSpl, _, rfl⟩ := hOp
    by_cases hEq : kD = dexKey
    · subst hEq
      have hOut : IsOutflowStep kD w _ := Or.inr (Or.inr (Or.inr (Or.inr ⟨kM, kV, kVa, isTk, fee, hOp0⟩)))
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      obtain ⟨hMI', hCon', hFrz, hQ, hVP, hVB⟩ := hK (hI.mktGlobal kM m hM hMD) hCon0
      have hPCap' : PortfolioCapConserved kD d' { w with
          dex := mapUpdate w.dex kD d', markets := mapUpdate w.markets kM m',
          portfolios := pfls', splBalances := spl' } := by
        rcases hP2 with ⟨rfl, hCred⟩ | ⟨kQ, pQ, pQ', hNeQ, hPQ, hPQD, hPQ'D, rfl, hCred⟩
        · exact pflCap_upd1 hCap0 hV hVD rfl hVD' hCred
        · exact pflCap_upd2 hCap0 hNeQ.symm hV hVD hVD' hPQ hPQD hPQ'D rfl hCred
      refine ⟨⟨?_, mktGlobal_upd hI.mktGlobal fun _ => hMI'⟩,
        ⟨dexFrz_upd hD hQ hVP, mktFrz_upd hM fun _ => hFrz⟩, fun hNot => absurd hOut hNot⟩
      rcases hSpl with ⟨hZ, hSEq⟩ | ⟨_, _, vB, _, hNe, hV, _, _, _, hSEq⟩
      · refine ⟨d', vBal0, mapUpdate_self .., hCon', ?_, ?_, hQ.trans hQ0, hVP.trans hVP0, hPCap'⟩
        · dsimp only
          rw [hSEq, hVP]
          exact hV0
        · rw [hZ] at hVB
          have hZero : (0 : UInt64).toNat = 0 := rfl
          omega
      · obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
        refine ⟨d', vB - fee.toNat, mapUpdate_self .., hCon', ?_, by omega, hQ.trans hQ0, hVP.trans hVP0, hPCap'⟩
        dsimp only
        rw [hSEq, hVP, hDV, mapUpdate_ne _ _ (Ne.symm hNe), mapUpdate_self]
    · have hPCap' : PortfolioCapConserved dexKey d0 { w with
          dex := mapUpdate w.dex kD d', markets := mapUpdate w.markets kM m',
          portfolios := pfls', splBalances := spl' } := by
        rcases hP2 with ⟨rfl, _⟩ | ⟨kQ, pQ, pQ', hNeQ, hPQ, hPQD, hPQ'D, rfl, _⟩
        · exact pflCap_foreign_upd1 hCap0 hV (fun h => hEq (hVD.symm.trans h)) rfl hVD'
        · exact pflCap_foreign_upd2 hCap0 hNeQ.symm hV (fun h => hEq (hVD.symm.trans h)) hVD'
            hPQ (fun h => hEq (hPQD.symm.trans h)) hPQ'D rfl
      rcases hSpl with ⟨_, hSEq⟩ | ⟨hPos, kT, _, lB, hNe, _, hL, _, _, hSEq⟩
      · exact stepPost_foreignMkt hI hEq hD0 hV0 hM hMD (hMD'.trans hMD) rfl rfl hSEq hPCap'
      · exact stepPost_foreignWd hI hEq hD0 hV0
          ((hIso d0 vBal0 hD0 hV0).2.2.2.2.2.2.2 kD kM kV kVa isTk fee hEq hPos hOp0)
          (fun h => (hL vBal0 h).symm ▸ Nat.le_add_right vBal0 fee.toNat) rfl hSEq hPCap'
          (mktGlobal_upd hI.mktGlobal fun h => absurd ((hMD'.trans hMD).symm.trans h) hEq)
          (mktFrz_upd hM fun h => absurd (hMD.symm.trans h) hEq)
  | tradeWithMatcher kD _ _ kC _ =>
    obtain ⟨d, d', pT, pT', pL, pL', mktUpds, spl', hD, hPT, hPL, hNe, hPTD, hPLD, hCNone, hSplNe, hDP,
      hPT'D, hPL'D, hCred, rfl, hNd, hMkts, rfl⟩ := hOp
    have hV' : spl' d0.vaultPda = some vBal0 := by
      rw [hSplNe d0.vaultPda (fun eq => nomatch ((eq ▸ hV0).symm.trans hCNone))]
      exact hV0
    have hMkts' : ∀ kv ∈ mktUpds, ∃ m, w.markets kv.1 = some m ∧ AbstractTradeWire3.MktPres m kv.2 :=
      fun kv hkv =>
        let ⟨m, hm, hMP, _, _⟩ := hMkts kv hkv
        ⟨m, hm, hMP⟩
    by_cases hEq : kD = dexKey
    · subst hEq
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      exact stepPost_nonOut hD0 hV0 (mapUpdate_self ..) (hDP.2.2.1 ▸ hV') (Nat.le_refl _)
        ⟨⟨d', vBal0, mapUpdate_self .., hDP.2.2.2.2 hCon0,
          hDP.2.2.1 ▸ hV', hDP.2.2.2.1 ▸ hVLe0, hDP.2.1.trans hQ0, hDP.2.2.1.trans hVP0,
          pflCap_upd2 hCap0 hNe hPT hPTD hPT'D hPL hPLD hPL'D rfl hCred⟩,
          mktGlobal_updList hI.mktGlobal hNd hMkts'⟩
        ⟨dexFrz_upd hD hDP.2.1 hDP.2.2.1, mktFrz_updList hNd hMkts'⟩
    · exact stepPost_foreign hI hEq hD0 hV0 rfl hV' (Nat.le_refl _)
        (pflCap_foreign_upd2 hCap0 hNe hPT (fun h => hEq (hPTD.symm.trans h)) hPT'D
          hPL (fun h => hEq (hPLD.symm.trans h)) hPL'D rfl)
        (mktGlobal_updList hI.mktGlobal hNd hMkts') (mktFrz_updList hNd hMkts')

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCore21TierASlices."

end Percolator.Verify.AbstractCore21TierASlices
