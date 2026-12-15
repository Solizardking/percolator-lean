/-
  Percolator.Verify.AbstractCore21CapHelpers
  Pure Layer-2 portfolio credit conservation predicate (`PortfolioCapConserved`) and
  reusable single/two-portfolio/init/close/matcher preservation helpers for `TierAInv`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCorePoolInv
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCore21CapHelpers

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCorePoolInv

/-- All live portfolios of `dexKey` are tracked in a duplicate-free key list whose total
    credit (`capital + totalLockedMm`) equals `d.totalCapital.toNat`. -/
def PortfolioCapConserved (dexKey : Pubkey) (d : Dex) (w : AbstractWorld) : Prop :=
  ∃ pflKeys : List Pubkey, pflKeys.Nodup ∧
    (∀ k p, w.portfolios k = some p → p.hdr.dex = dexKey → k ∈ pflKeys) ∧
    (∀ k ∈ pflKeys, ∀ p, w.portfolios k = some p → p.hdr.dex = dexKey) ∧
    portfolioCapitalSum w pflKeys = d.totalCapital.toNat

theorem pflCap_empty {dexKey : Pubkey} {d : Dex} {w : AbstractWorld}
    (hEmpty : ∀ k p, w.portfolios k = some p → p.hdr.dex = dexKey → False)
    (hZero : d.totalCapital = 0) :
    PortfolioCapConserved dexKey d w :=
  ⟨[], List.nodup_nil, fun k p hp hpd => (hEmpty k p hp hpd).elim,
    fun _ h => absurd h (List.not_mem_nil), by simp [portfolioCapitalSum, sumMap, hZero]⟩

theorem pflCap_of_eq {dexKey : Pubkey} {d d' : Dex} {w w' : AbstractWorld}
    (hCap : PortfolioCapConserved dexKey d w)
    (hPfl : w'.portfolios = w.portfolios) (hTC : d'.totalCapital = d.totalCapital) :
    PortfolioCapConserved dexKey d' w' := by
  obtain ⟨ks, hNd, hTr, hOwn, hSum⟩ := hCap
  exact ⟨ks, hNd, fun k p hp hpd => hTr k p (hPfl ▸ hp) hpd,
    fun k hk p hp => hOwn k hk p (hPfl ▸ hp), by
      unfold portfolioCapitalSum sumMap at hSum ⊢
      rw [hPfl, hTC]
      exact hSum⟩

theorem pflCap_init {dexKey kP : Pubkey} {d : Dex} {w w' : AbstractWorld} {pNew : PortfolioState}
    (hCap : PortfolioCapConserved dexKey d w) (hNoP : w.portfolios kP = none)
    (hPD : pNew.hdr.dex = dexKey) (hCapZ : pNew.hdr.capital = 0) (hLmmZ : pNew.hdr.totalLockedMm = 0)
    (hPfl : w'.portfolios = mapUpdate w.portfolios kP pNew) :
    PortfolioCapConserved dexKey d w' := by
  obtain ⟨ks, hNd, hTr, hOwn, hSum⟩ := hCap
  have hSumEq : portfolioCapitalSum w' ks = portfolioCapitalSum w ks := by
    unfold portfolioCapitalSum sumMap
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    by_cases hx : x = kP
    · subst hx
      rw [hPfl, mapUpdate_self, hNoP]
      dsimp only [Option.elim]
      rw [hCapZ, hLmmZ]
      rfl
    · rw [hPfl, mapUpdate_ne _ _ hx]
  have hOwn' : ∀ k, (k ∈ ks ∨ k = kP) → ∀ p, w'.portfolios k = some p → p.hdr.dex = dexKey := by
    intro k hk p hp
    rw [hPfl] at hp
    by_cases hx : k = kP
    · subst hx
      rw [mapUpdate_self] at hp
      cases hp
      exact hPD
    · rw [mapUpdate_ne _ _ hx] at hp
      exact hOwn k (hk.resolve_right hx) p hp
  by_cases hMem : kP ∈ ks
  · refine ⟨ks, hNd, fun k p hp hpd => ?_, fun k hk p hp => hOwn' k (Or.inl hk) p hp, hSumEq.trans hSum⟩
    rw [hPfl] at hp
    by_cases hx : k = kP
    · exact hx ▸ hMem
    · rw [mapUpdate_ne _ _ hx] at hp
      exact hTr k p hp hpd
  · refine ⟨kP :: ks, List.nodup_cons.mpr ⟨hMem, hNd⟩, fun k p hp hpd => ?_,
      fun k hk p hp => hOwn' k (List.mem_cons.mp hk).symm p hp, ?_⟩
    · rw [hPfl] at hp
      by_cases hx : k = kP
      · exact hx ▸ List.mem_cons_self
      · rw [mapUpdate_ne _ _ hx] at hp
        exact List.mem_cons_of_mem kP (hTr k p hp hpd)
    · have hRest : portfolioCapitalSum w' ks = portfolioCapitalSum w ks := hSumEq
      unfold portfolioCapitalSum sumMap Option.elim at hRest hSum ⊢
      simp only [List.map_cons, List.sum_cons, hPfl, mapUpdate_self, hCapZ, hLmmZ,
        UInt64.toNat_zero, Nat.zero_add]
      rw [hPfl] at hRest
      rw [hRest]
      exact hSum

theorem pflCap_init_any {dexKey kP : Pubkey} {d : Dex} {w w' : AbstractWorld} {pNew : PortfolioState}
    (hCap : PortfolioCapConserved dexKey d w) (hNoP : w.portfolios kP = none)
    (hCapZ : pNew.hdr.capital = 0) (hLmmZ : pNew.hdr.totalLockedMm = 0)
    (hPfl : w'.portfolios = mapUpdate w.portfolios kP pNew) :
    PortfolioCapConserved dexKey d w' := by
  by_cases hDex : pNew.hdr.dex = dexKey
  · exact pflCap_init hCap hNoP hDex hCapZ hLmmZ hPfl
  · obtain ⟨ks, hNd, hTr, hOwn, hSum⟩ := hCap
    refine ⟨ks.filter (· != kP), hNd.filter _, fun k p hp hpd => ?_, fun k hk p hp => ?_, ?_⟩
    · rw [hPfl] at hp
      by_cases hx : k = kP
      · subst hx
        rw [mapUpdate_self] at hp
        cases hp
        exact absurd hpd hDex
      · rw [mapUpdate_ne _ _ hx] at hp
        exact List.mem_filter.mpr ⟨hTr k p hp hpd, bne_iff_ne.mpr hx⟩
    · obtain ⟨hk', hNe⟩ := List.mem_filter.mp hk
      rw [hPfl, mapUpdate_ne _ _ (bne_iff_ne.mp hNe)] at hp
      exact hOwn k hk' p hp
    · rw [← hSum]
      unfold portfolioCapitalSum sumMap
      clear hTr hOwn hSum
      induction ks with
      | nil => rfl
      | cons hd tl ih =>
        have hNdTl := (List.nodup_cons.mp hNd).2
        by_cases he : hd = kP
        · subst he
          simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons, hNoP, Option.elim, Nat.zero_add]
          exact ih hNdTl
        · have hBne : (hd != kP) = true := bne_iff_ne.mpr he
          simp only [List.filter_cons, hBne, ↓reduceIte, List.map_cons, List.sum_cons]
          rw [hPfl, mapUpdate_ne _ _ he, ← hPfl, ih hNdTl]

theorem pflCap_close {dexKey kP : Pubkey} {d : Dex} {w w' : AbstractWorld} {p : PortfolioState}
    (hCap : PortfolioCapConserved dexKey d w) (hP : w.portfolios kP = some p)
    (hZero : p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat = 0)
    (hNone : w'.portfolios kP = none) (hOth : ∀ k, k ≠ kP → w'.portfolios k = w.portfolios k) :
    PortfolioCapConserved dexKey d w' := by
  obtain ⟨ks, hNd, hTr, hOwn, hSum⟩ := hCap
  refine ⟨ks, hNd, fun k q hq hqd => ?_, fun k hk q hq => ?_, ?_⟩
  · by_cases hx : k = kP
    · exact nomatch (hx ▸ hNone).symm.trans hq
    · exact hTr k q ((hOth k hx).symm.trans hq) hqd
  · by_cases hx : k = kP
    · exact nomatch (hx ▸ hNone).symm.trans hq
    · exact hOwn k hk q ((hOth k hx).symm.trans hq)
  · rw [← hSum]
    unfold portfolioCapitalSum sumMap
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    by_cases hx : x = kP
    · subst hx
      rw [hNone, hP]
      exact hZero.symm
    · rw [hOth x hx]

theorem pflCap_matcher {dexKey kP : Pubkey} {d : Dex} {w w' : AbstractWorld} {p p' : PortfolioState}
    (hCap : PortfolioCapConserved dexKey d w) (hP : w.portfolios kP = some p)
    (hPfl : w'.portfolios = mapUpdate w.portfolios kP p')
    (hPD : p'.hdr.dex = p.hdr.dex)
    (hEq : p'.hdr.capital.toNat + p'.hdr.totalLockedMm.toNat =
      p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat) :
    PortfolioCapConserved dexKey d w' := by
  obtain ⟨ks, hNd, hTr, hOwn, hSum⟩ := hCap
  refine ⟨ks, hNd, fun k q hq hqd => ?_, fun k hk q hq => ?_, ?_⟩
  · rw [hPfl] at hq
    by_cases hx : k = kP
    · subst hx
      rw [mapUpdate_self] at hq
      cases hq
      exact hTr k p hP (hPD ▸ hqd)
    · rw [mapUpdate_ne _ _ hx] at hq
      exact hTr k q hq hqd
  · rw [hPfl] at hq
    by_cases hx : k = kP
    · subst hx
      rw [mapUpdate_self] at hq
      cases hq
      exact hPD.trans (hOwn k hk p hP)
    · rw [mapUpdate_ne _ _ hx] at hq
      exact hOwn k hk q hq
  · rw [← hSum]
    unfold portfolioCapitalSum sumMap
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    by_cases hx : x = kP
    · subst hx
      rw [hPfl, mapUpdate_self, hP]
      exact hEq
    · rw [hPfl, mapUpdate_ne _ _ hx]

theorem pflCap_upd1 {dexKey kP : Pubkey} {w w' : AbstractWorld} {d d' : Dex} {p p' : PortfolioState}
    (hCap : PortfolioCapConserved dexKey d w)
    (hP : w.portfolios kP = some p) (hPD : p.hdr.dex = dexKey)
    (hPfl : w'.portfolios = mapUpdate w.portfolios kP p') (hPD' : p'.hdr.dex = p.hdr.dex)
    (hCredit : p'.hdr.capital.toNat + p'.hdr.totalLockedMm.toNat + d.totalCapital.toNat =
      p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat + d'.totalCapital.toNat) :
    PortfolioCapConserved dexKey d' w' := by
  obtain ⟨ks, hNd, hTr, hOwn, hSum⟩ := hCap
  have hSC := sumMap_upd (g := fun q : PortfolioState => q.hdr.capital.toNat + q.hdr.totalLockedMm.toNat)
    (v' := p') hNd (hTr kP p hP hPD) hP
  refine ⟨ks, hNd, ?_, ?_, ?_⟩
  · rw [hPfl]
    exact tracked_upd hTr hP hPD'
  · intro k hk q hq
    rw [hPfl] at hq
    by_cases hx : k = kP
    · subst hx
      rw [mapUpdate_self] at hq
      cases hq
      exact hPD'.trans hPD
    · rw [mapUpdate_ne _ _ hx] at hq
      exact hOwn k hk q hq
  · unfold portfolioCapitalSum at hSum ⊢
    rw [hPfl]
    omega

theorem pflCap_upd2 {dexKey k1 k2 : Pubkey} {w w' : AbstractWorld}
    {d d' : Dex} {p1 p1' p2 p2' : PortfolioState}
    (hCap : PortfolioCapConserved dexKey d w) (hNe : k1 ≠ k2)
    (hP1 : w.portfolios k1 = some p1) (hPD1 : p1.hdr.dex = dexKey) (hPD1' : p1'.hdr.dex = p1.hdr.dex)
    (hP2 : w.portfolios k2 = some p2) (hPD2 : p2.hdr.dex = dexKey) (hPD2' : p2'.hdr.dex = p2.hdr.dex)
    (hPfl : w'.portfolios = mapUpdate (mapUpdate w.portfolios k1 p1') k2 p2')
    (hCredit : p1'.hdr.capital.toNat + p1'.hdr.totalLockedMm.toNat +
        p2'.hdr.capital.toNat + p2'.hdr.totalLockedMm.toNat + d.totalCapital.toNat =
      p1.hdr.capital.toNat + p1.hdr.totalLockedMm.toNat +
        p2.hdr.capital.toNat + p2.hdr.totalLockedMm.toNat + d'.totalCapital.toNat) :
    PortfolioCapConserved dexKey d' w' := by
  obtain ⟨ks, hNd, hTr, hOwn, hSum⟩ := hCap
  let g : PortfolioState → Nat := fun q => q.hdr.capital.toNat + q.hdr.totalLockedMm.toNat
  have hS1 := sumMap_upd (g := g) (v' := p1') hNd (hTr k1 p1 hP1 hPD1) hP1
  have hMid2 : mapUpdate w.portfolios k1 p1' k2 = some p2 := by
    rw [mapUpdate_ne _ _ (Ne.symm hNe)]
    exact hP2
  have hS2 := sumMap_upd (f := mapUpdate w.portfolios k1 p1') (g := g) (v' := p2')
    hNd (hTr k2 p2 hP2 hPD2) hMid2
  refine ⟨ks, hNd, ?_, ?_, ?_⟩
  · rw [hPfl]
    exact tracked_upd (tracked_upd hTr hP1 hPD1') hMid2 hPD2'
  · intro k hk q hq
    rw [hPfl] at hq
    by_cases h2 : k = k2
    · subst h2
      rw [mapUpdate_self] at hq
      cases hq
      exact hPD2'.trans hPD2
    · rw [mapUpdate_ne _ _ h2] at hq
      by_cases h1 : k = k1
      · subst h1
        rw [mapUpdate_self] at hq
        cases hq
        exact hPD1'.trans hPD1
      · rw [mapUpdate_ne _ _ h1] at hq
        exact hOwn k hk q hq
  · unfold portfolioCapitalSum at hSum ⊢
    rw [hPfl]
    dsimp only [g] at hS1 hS2
    omega

theorem pflCap_foreign_upd1 {dexKey kP : Pubkey} {w w' : AbstractWorld} {d : Dex}
    {p p' : PortfolioState} (hCap : PortfolioCapConserved dexKey d w)
    (hP : w.portfolios kP = some p) (hNeD : p.hdr.dex ≠ dexKey)
    (hPfl : w'.portfolios = mapUpdate w.portfolios kP p') (hPD' : p'.hdr.dex = p.hdr.dex) :
    PortfolioCapConserved dexKey d w' := by
  obtain ⟨ks, hNd, hTr, hOwn, hSum⟩ := hCap
  have hNotMem : kP ∉ ks := fun hm => hNeD (hOwn kP hm p hP)
  refine ⟨ks, hNd, fun k q hq hqd => ?_, fun k hk q hq => ?_, ?_⟩
  · rw [hPfl] at hq
    by_cases hx : k = kP
    · subst hx
      rw [mapUpdate_self] at hq
      cases hq
      exact absurd (hPD'.symm.trans hqd) hNeD
    · rw [mapUpdate_ne _ _ hx] at hq
      exact hTr k q hq hqd
  · rw [hPfl, mapUpdate_ne _ _ (by
      rintro rfl
      exact hNotMem hk)] at hq
    exact hOwn k hk q hq
  · rw [← hSum]
    unfold portfolioCapitalSum sumMap
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    rw [hPfl, mapUpdate_ne _ _ (by
      rintro rfl
      exact hNotMem hx)]

theorem pflCap_foreign_upd2 {dexKey k1 k2 : Pubkey} {w w' : AbstractWorld} {d : Dex}
    {p1 p1' p2 p2' : PortfolioState} (hCap : PortfolioCapConserved dexKey d w) (hNe : k1 ≠ k2)
    (hP1 : w.portfolios k1 = some p1) (hNeD1 : p1.hdr.dex ≠ dexKey) (hPD1' : p1'.hdr.dex = p1.hdr.dex)
    (hP2 : w.portfolios k2 = some p2) (hNeD2 : p2.hdr.dex ≠ dexKey) (hPD2' : p2'.hdr.dex = p2.hdr.dex)
    (hPfl : w'.portfolios = mapUpdate (mapUpdate w.portfolios k1 p1') k2 p2') :
    PortfolioCapConserved dexKey d w' :=
  let wMid := { w with portfolios := mapUpdate w.portfolios k1 p1' }
  have h1 : PortfolioCapConserved dexKey d wMid := pflCap_foreign_upd1 hCap hP1 hNeD1 rfl hPD1'
  have hMid2 : wMid.portfolios k2 = some p2 := (mapUpdate_ne _ _ (Ne.symm hNe)).trans hP2
  pflCap_foreign_upd1 h1 hMid2 hNeD2 hPfl hPD2'

theorem pflCap_credit_le {dexKey kP : Pubkey} {d : Dex} {w : AbstractWorld} {p : PortfolioState}
    (hCap : PortfolioCapConserved dexKey d w) (hP : w.portfolios kP = some p) (hPD : p.hdr.dex = dexKey) :
    p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat ≤ d.totalCapital.toNat := by
  obtain ⟨ks, _, hTr, _, hSum⟩ := hCap
  have hLe := val_le_sumMap (g := fun q : PortfolioState => q.hdr.capital.toNat + q.hdr.totalLockedMm.toNat)
    (hTr kP p hP hPD) hP
  unfold portfolioCapitalSum at hSum
  omega

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCore21CapHelpers."

end Percolator.Verify.AbstractCore21CapHelpers
