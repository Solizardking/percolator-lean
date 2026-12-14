import Percolator.Verify.TypedWindDownDynStep

/-!
# Full Open-Book Wind-Down Drain from `GenesisBookInv` (Issue #146 P1 #1)

Drains every open leg of a `STATUS_WINDDOWN` market one leg at a time directly from live
`AccountDb` state under `GenesisBookInv`, with ZERO static `BankruptSupply` and ZERO
sibling-disjointness (`StepDisjoint`/`trailDisjoint`) side-assumptions:
- `clear_notLosing_of_gb`: clears any open leg with `entryK ≤ kSideOf L M`.
- `clear_solvent_of_gb`: refreshes any solvent losing open leg (`legShortfallNat = 0`) and clears it.
- `clear_one_open_leg_dyn`: clears one open leg and decrements `activeLegs` by 1.
- `drain_all_open_legs_dyn`: induction on `activeLegs.toNat` draining the market to
  `activeLegs = 0`, `rawBasisLong = 0`, `rawBasisShort = 0`, `oiLong = 0`, `oiShort = 0`.
-/

namespace Percolator.Verify.TypedWindDownDynDrain

open LeanSVM.Verify
open Percolator TypedChainComposition TypedChainSums TypedWindDownAndLiveness TypedWindDownTrace
open TypedWindDownComplete TypedWindDownMulti TypedGeneralLiveness TypedOiLeRawBase
open TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim TypedWindDownPlan
open TypedWindDownReachableAux TypedMarketBookBase TypedMarketBookTrace TypedMarketBookExtract
open TypedLiqMultiLegExists TypedLiqMultiLegFinal TypedWindDownDynActive TypedWindDownDynMarked
open TypedWindDownDynRefresh TypedWindDownDynProbe TypedWindDownDynPrep TypedWindDownDynStep

theorem clear_notLosing_of_gb {w : TypedWorld} {c : AccountDb} {d m : ChainAcct} {mk : Pubkey}
    {j : Jb} (gb : GenesisBookInv w c) (hcdb : ChainDataBounded c)
    (hd : c.accts w.dexKey = some d) (hm : MarketAt w.progId w.dexKey c mk m)
    (hWd : (mktOf m).status = STATUS_WINDDOWN) (hp : PortfolioAt w.progId w.dexKey c j.key j.acct)
    (hilt : j.idx.toNat < 8) (hAct : j.leg.active ≠ 0) (hMkt : j.leg.market = mk)
    (hSide : j.leg.side ≠ SIDE_FLAT)
    (hGe : j.leg.entryK ≤ TypedGeneralLiveness.kSideOf j.leg (mktOf m))
    (hMF : MarginFits j.leg (mktOf m) j.hdr) :
    ∃ (c1 : AccountDb) (d1 m1 : ChainAcct) (tr : w.AgaveTrace c c1),
      VaultScopedTrace w tr ∧ GenesisBookInv w c1 ∧ ChainDataBounded c1 ∧
      c1.accts w.dexKey = some d1 ∧ MarketAt w.progId w.dexKey c1 mk m1 ∧
      (mktOf m1).status = STATUS_WINDDOWN ∧ (mktOf m1).activeLegs.toNat = (mktOf m).activeLegs.toNat - 1 := by
  obtain ⟨hDist, hfirst, hMid, hRawPos, hRaw, hLegs, _⟩ :=
    book_mem_facts gb hd hm hp hilt hAct hMkt hSide
  have hPre : FullPre (worldPr w) w.dexKey mk c d m (.notLosing j) :=
    ⟨wdEnv_of_gb gb hcdb hd hm hWd, hDist, hp.1, hp.2.1.1, hp.2.1.2.1, hp.2.1.2.2, hp.2.2,
      hilt, hfirst, ⟨hAct, hMid, hMkt, hSide, hRawPos⟩, hGe, hRaw, hLegs, hMF,
      lockFits_of_genesisInv gb.gi hp hilt hAct, capFits_of_genesisInv gb.gi hd hp⟩
  obtain ⟨c1, d1, m1, step⟩ := full_step_run (worldPr w) (.notLosing j) hPre
  obtain ⟨tr, sc⟩ := fullStep_extend_vaultScopedTrace w (VaultScopedTrace.refl c) step
  have gb1 := genesisBookInv_step gb step
  cases step with
  | notLosing _ _ _ _ _ post _ =>
    have hm1 : MarketAt w.progId w.dexKey c1 mk m1 :=
      ⟨post.1.hm, ⟨post.1.om, post.1.sm, post.1.mmagic⟩, post.1.mdex⟩
    have hDec : (mktOf m1).activeLegs.toNat = (mktOf m).activeLegs.toNat - 1 := by
      rw [mktOf, post.2.2.1]
      unfold TypedWindDownLosingComplete.solventM closeWdM solventPre
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by exact hLegs : (1 : UInt64).toNat ≤ _))]
      rfl
    exact ⟨c1, d1, m1, tr, sc, gb1, post.1.cdb, post.1.hd, hm1, post.1.winddown, hDec⟩

theorem clear_solvent_of_gb {w : TypedWorld} {c : AccountDb} {d m : ChainAcct} {mk : Pubkey}
    {j : Jb} (gb : GenesisBookInv w c) (hcdb : ChainDataBounded c)
    (hd : c.accts w.dexKey = some d) (hm : MarketAt w.progId w.dexKey c mk m)
    (hWd : (mktOf m).status = STATUS_WINDDOWN) (hp : PortfolioAt w.progId w.dexKey c j.key j.acct)
    (hilt : j.idx.toNat < 8) (hAct : j.leg.active ≠ 0) (hMkt : j.leg.market = mk)
    (hSide : j.leg.side ≠ SIDE_FLAT) (hSol : legShortfallNat j.hdr j.leg (mktOf m) = 0)
    (hMF : ∀ c', (∃ tr : w.AgaveTrace c c', VaultScopedTrace w tr) → DynMarginFits w c') :
    ∃ (c2 : AccountDb) (d2 m2 : ChainAcct) (tr : w.AgaveTrace c c2),
      VaultScopedTrace w tr ∧ GenesisBookInv w c2 ∧ ChainDataBounded c2 ∧
      c2.accts w.dexKey = some d2 ∧ MarketAt w.progId w.dexKey c2 mk m2 ∧
      (mktOf m2).status = STATUS_WINDDOWN ∧ (mktOf m2).activeLegs.toNat = (mktOf m).activeLegs.toNat - 1 := by
  have hMF0 : MarginFits j.leg (mktOf m) j.hdr :=
    hMF c ⟨.refl c, .refl c⟩ mk m j.key j.acct j.idx.toNat hm hp hilt hAct hSide hMkt
  obtain ⟨c1, d1, m1, f1, hStp, gb1, hcdb1, _, hd1, hm1, hp1, hMSt1, hMLg1, hFrsh1, hA1, hS1, hM1, _, _, _⟩ :=
    op10_refreshLeg_dyn_of_gb gb hcdb hd hm (Or.inr hWd) hp hilt hAct hMkt hSide hSol hMF0
  obtain ⟨tr1, sc1⟩ := stpOp_extend_vaultScopedTrace w refreshLeg_nonOut' (VaultScopedTrace.refl c) hStp
  have hMF1 : MarginFits (legOf f1 j.idx.toNat) (mktOf m1) (pflOf f1) :=
    hMF c1 ⟨tr1, sc1⟩ mk m1 j.key f1 j.idx.toNat hm1 hp1 hilt hA1 hS1 hM1
  have hGe1 : (legOf f1 j.idx.toNat).entryK ≤ TypedGeneralLiveness.kSideOf (legOf f1 j.idx.toNat) (mktOf m1) :=
    hFrsh1.2.2.1 ▸ UInt64.le_refl _
  obtain ⟨c2, d2, m2, tr2, sc2, gb2, hcdb2, hd2, hm2, hWd2, hDec2⟩ :=
    clear_notLosing_of_gb (j := ⟨j.key, f1, j.idx⟩) gb1 hcdb1 hd1 hm1 (hMSt1.trans hWd) hp1 hilt hA1 hM1 hS1 hGe1 hMF1
  obtain ⟨tr, sc⟩ := trace_trans sc1 sc2
  exact ⟨c2, d2, m2, tr, sc, gb2, hcdb2, hd2, hm2, hWd2, by rw [hDec2, hMLg1]⟩

/-- Dynamically clears ONE open leg of a `STATUS_WINDDOWN` market from `GenesisBookInv`,
    decrementing `activeLegs` by 1 with ZERO `BankruptSupply` or sibling-disjointness premises. -/
theorem clear_one_open_leg_dyn {w : TypedWorld} {c : AccountDb} {d m : ChainAcct} {mk : Pubkey}
    (gb : GenesisBookInv w c) (hcdb : ChainDataBounded c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) (hWd : (mktOf m).status = STATUS_WINDDOWN)
    (hPos : 0 < (mktOf m).activeLegs.toNat)
    (hMF : ∀ c', (∃ tr : w.AgaveTrace c c', VaultScopedTrace w tr) → DynMarginFits w c') :
    ∃ (c1 : AccountDb) (d1 m1 : ChainAcct) (tr : w.AgaveTrace c c1),
      VaultScopedTrace w tr ∧ GenesisBookInv w c1 ∧ ChainDataBounded c1 ∧
      c1.accts w.dexKey = some d1 ∧ MarketAt w.progId w.dexKey c1 mk m1 ∧
      (mktOf m1).status = STATUS_WINDDOWN ∧ (mktOf m1).activeLegs.toNat = (mktOf m).activeLegs.toNat - 1 := by
  obtain ⟨openJb, flatJb, eb⟩ := extract_book_of_genesisBookInv gb hd hm
  cases openJb with
  | nil =>
    have hL := eb.legs
    simp only [List.length_nil] at hL
    omega
  | cons j js =>
    obtain ⟨hp, hilt, _, hAct, _, hMkt, hSide, _⟩ := eb.openOk j (List.mem_cons_self ..)
    have hMF0 : MarginFits j.leg (mktOf m) j.hdr :=
      hMF c ⟨.refl c, .refl c⟩ mk m j.key j.acct j.idx.toNat hm hp hilt hAct hSide hMkt
    by_cases hGe : j.leg.entryK ≤ TypedGeneralLiveness.kSideOf j.leg (mktOf m)
    · exact clear_notLosing_of_gb gb hcdb hd hm hWd hp hilt hAct hMkt hSide hGe hMF0
    · by_cases hSol0 : legShortfallNat j.hdr j.leg (mktOf m) = 0
      · exact clear_solvent_of_gb gb hcdb hd hm hWd hp hilt hAct hMkt hSide hSol0 hMF
      · obtain ⟨c1, d1, f1, tr1, sc1, gb1, hcdb1, hSl1, hd1, hm1, hp1, hLegT1, hPrep⟩ :=
          prep_siblings_for_bankrupt_clear gb hcdb hd hm hp hilt hAct hMkt hMF
        have hMF1 : ∀ c', (∃ tr : w.AgaveTrace c1 c', VaultScopedTrace w tr) → DynMarginFits w c' :=
          fun c' ⟨tr', sc'⟩ => let ⟨trc, scc⟩ := trace_trans sc1 sc'
            hMF c' ⟨trc, scc⟩
        have hA1 : ({ key := j.key, acct := f1, idx := j.idx } : Jb).leg.active ≠ 0 := by
          change (legOf f1 j.idx.toNat).active ≠ 0
          rw [hLegT1]
          exact hAct
        have hM1 : ({ key := j.key, acct := f1, idx := j.idx } : Jb).leg.market = mk := by
          change (legOf f1 j.idx.toNat).market = mk
          rw [hLegT1]
          exact hMkt
        have hS1 : ({ key := j.key, acct := f1, idx := j.idx } : Jb).leg.side ≠ SIDE_FLAT := by
          change (legOf f1 j.idx.toNat).side ≠ SIDE_FLAT
          rw [hLegT1]
          exact hSide
        rcases hPrep with hSol1 | ⟨hSf1, hSibs1⟩
        · obtain ⟨c2, d2, m2, tr2, sc2, gb2, hcdb2, hd2, hm2, hWd2, hDec2⟩ :=
            clear_solvent_of_gb (j := ⟨j.key, f1, j.idx⟩) gb1 hcdb1 hd1 hm1 hWd hp1 hilt
              hA1 hM1 hS1 hSol1 hMF1
          obtain ⟨tr, sc⟩ := trace_trans sc1 sc2
          exact ⟨c2, d2, m2, tr, sc, gb2, hcdb2, hd2, hm2, hWd2, hDec2⟩
        · have hMFB := hMF c1 ⟨tr1, sc1⟩ mk m j.key f1 j.idx.toNat hm1 hp1 hilt hA1 hS1 hM1
          rw [← hSl1] at hSibs1
          obtain ⟨c2, d2, m2, tr2, sc2, gb2, hcdb2, hd2, hm2, hWd2, hDec2⟩ :=
            clear_bankrupt_prepared_of_gb (j := ⟨j.key, f1, j.idx⟩) gb1 hcdb1 hd1 hm1 hWd hp1 hilt
              hA1 hM1 hS1 hSf1 hSibs1 hMFB
          obtain ⟨tr, sc⟩ := trace_trans sc1 sc2
          exact ⟨c2, d2, m2, tr, sc, gb2, hcdb2, hd2, hm2, hWd2, hDec2⟩

/-- Drains ALL open legs of a `STATUS_WINDDOWN` market to `activeLegs = 0`, `rawBasis = 0`, `oi = 0`. -/
theorem drain_all_open_legs_dyn {w : TypedWorld} {c : AccountDb} {d m : ChainAcct} {mk : Pubkey}
    (gb : GenesisBookInv w c) (hcdb : ChainDataBounded c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) (hWd : (mktOf m).status = STATUS_WINDDOWN)
    (hMF : ∀ c', (∃ tr : w.AgaveTrace c c', VaultScopedTrace w tr) → DynMarginFits w c') :
    ∃ (c2 : AccountDb) (d2 m2 : ChainAcct) (tr : w.AgaveTrace c c2),
      VaultScopedTrace w tr ∧ GenesisBookInv w c2 ∧ ChainDataBounded c2 ∧
      c2.accts w.dexKey = some d2 ∧ MarketAt w.progId w.dexKey c2 mk m2 ∧
      (mktOf m2).status = STATUS_WINDDOWN ∧ (mktOf m2).activeLegs = 0 ∧
      (mktOf m2).rawBasisLong = 0 ∧ (mktOf m2).rawBasisShort = 0 ∧
      (mktOf m2).oiLong = 0 ∧ (mktOf m2).oiShort = 0 := by
  suffices hInd : ∀ (n : Nat) (c : AccountDb) (d m : ChainAcct),
      (mktOf m).activeLegs.toNat = n → GenesisBookInv w c → ChainDataBounded c →
      c.accts w.dexKey = some d → MarketAt w.progId w.dexKey c mk m →
      (mktOf m).status = STATUS_WINDDOWN →
      (∀ c', (∃ tr : w.AgaveTrace c c', VaultScopedTrace w tr) → DynMarginFits w c') →
      ∃ (c2 : AccountDb) (d2 m2 : ChainAcct) (tr : w.AgaveTrace c c2),
        VaultScopedTrace w tr ∧ GenesisBookInv w c2 ∧ ChainDataBounded c2 ∧
        c2.accts w.dexKey = some d2 ∧ MarketAt w.progId w.dexKey c2 mk m2 ∧
        (mktOf m2).status = STATUS_WINDDOWN ∧ (mktOf m2).activeLegs = 0 by
    obtain ⟨c2, d2, m2, tr, sc, gb2, hcdb2, hd2, hm2, hWd2, hZ⟩ :=
      hInd (mktOf m).activeLegs.toNat c d m rfl gb hcdb hd hm hWd hMF
    obtain ⟨openJb, _, eb⟩ := extract_book_of_genesisBookInv gb2 hd2 hm2
    have hNil : openJb = [] := List.eq_nil_of_length_eq_zero (by
      have := eb.legs
      rw [hZ] at this
      exact this.symm)
    have hRL : (mktOf m2).rawBasisLong = 0 := UInt64.toNat_inj.mp (by
      have := eb.rawL
      rw [hNil] at this
      exact this)
    have hRS : (mktOf m2).rawBasisShort = 0 := UInt64.toNat_inj.mp (by
      have := eb.rawS
      rw [hNil] at this
      exact this)
    have hOi := oiLeRaw_of_genesisInv gb2.gi hm2
    have hOL : (mktOf m2).oiLong = 0 := UInt64.toNat_inj.mp (by
      have := hOi.1
      rw [hRL] at this
      exact Nat.eq_zero_of_le_zero this)
    have hOS : (mktOf m2).oiShort = 0 := UInt64.toNat_inj.mp (by
      have := hOi.2
      rw [hRS] at this
      exact Nat.eq_zero_of_le_zero this)
    exact ⟨c2, d2, m2, tr, sc, gb2, hcdb2, hd2, hm2, hWd2, hZ, hRL, hRS, hOL, hOS⟩
  intro n
  induction n with
  | zero =>
    intro c d m hN gb hcdb hd hm hWd _
    exact ⟨c, d, m, .refl c, .refl c, gb, hcdb, hd, hm, hWd, UInt64.toNat_inj.mp hN⟩
  | succ k ih =>
    intro c d m hN gb hcdb hd hm hWd hMF
    obtain ⟨c1, d1, m1, tr1, sc1, gb1, hcdb1, hd1, hm1, hWd1, hDec1⟩ :=
      clear_one_open_leg_dyn gb hcdb hd hm hWd (by omega) hMF
    have hMF1 : ∀ c', (∃ tr : w.AgaveTrace c1 c', VaultScopedTrace w tr) → DynMarginFits w c' :=
      fun c' ⟨tr', sc'⟩ => let ⟨trc, scc⟩ := trace_trans sc1 sc'
        hMF c' ⟨trc, scc⟩
    obtain ⟨c2, d2, m2, tr2, sc2, gb2, hcdb2, hd2, hm2, hWd2, hZ⟩ :=
      ih c1 d1 m1 (by omega) gb1 hcdb1 hd1 hm1 hWd1 hMF1
    obtain ⟨tr, sc⟩ := trace_trans sc1 sc2
    exact ⟨c2, d2, m2, tr, sc, gb2, hcdb2, hd2, hm2, hWd2, hZ⟩

#print axioms clear_notLosing_of_gb
#print axioms clear_solvent_of_gb
#print axioms clear_one_open_leg_dyn
#print axioms drain_all_open_legs_dyn

end Percolator.Verify.TypedWindDownDynDrain

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownDynDrain."
