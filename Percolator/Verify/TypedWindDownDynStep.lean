import Percolator.Verify.TypedWindDownDynPrep

/-!
# Dynamic Single-Leg Clearing Helpers & Bankrupt Step from `GenesisBookInv` (Issue #146 P1 #1)

Provides the book-membership helpers and the prepared bankrupt-leg clearing step for a
`STATUS_WINDDOWN` market under `GenesisBookInv`, with ZERO static `BankruptSupply` and ZERO
sibling-disjointness premises.
-/

namespace Percolator.Verify.TypedWindDownDynStep

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedChainComposition TypedChainSums
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownPlan TypedWindDownReachableAux TypedMarketBookBase
open TypedMarketBookTrace TypedMarketBookExtractAux TypedMarketBookExtract TypedLiveRefresh
open TypedLiqMultiLegExists TypedLiqMultiLegCover TypedLiqMultiLegFinal TypedWindDownDynActive
open TypedWindDownDynMarked TypedWindDownDynRefresh TypedWindDownDynProbe TypedWindDownDynPrep

theorem wdEnv_of_gb {w : TypedWorld} {c : AccountDb} {d m : ChainAcct} {mk : Pubkey}
    (gb : GenesisBookInv w c) (hcdb : ChainDataBounded c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) (hWd : (mktOf m).status = STATUS_WINDDOWN) :
    WdEnv w.progId w.dexKey mk c d m := by
  obtain ⟨d0, _, hd0, ⟨od, sd, dm⟩, _⟩ := gb.gi.inv
  cases Option.some.inj (hd.symm.trans hd0)
  exact ⟨hcdb, hd, hm.1, od, hm.2.1.1, sd, hm.2.1.2.1, dm, hm.2.1.2.2, hm.2.2, hWd⟩

private theorem sub_minU_toNat (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (a - minU a b).toNat = a.toNat - b.toNat := by
  have hm : (minU a b).toNat = b.toNat := by
    rw [minU_toNat]
    omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hm]

private theorem shortfall_toNat_pos (a p c l : UInt64)
    (h : p.toNat + c.toNat + l.toNat < a.toNat) :
    0 < (have pb := minU a p
         have fd := minU (a - pb) c
         have ld := minU (a - pb - fd) l
         a - pb - fd - ld).toNat := by
  dsimp only
  have h1 : (a - minU a p).toNat = a.toNat - p.toNat := sub_minU_toNat a p (by omega)
  have h2 : (a - minU a p - minU (a - minU a p) c).toNat = (a - minU a p).toNat - c.toNat :=
    sub_minU_toNat (a - minU a p) c (by omega)
  have h3 : (a - minU a p - minU (a - minU a p) c -
      minU (a - minU a p - minU (a - minU a p) c) l).toNat =
      (a - minU a p - minU (a - minU a p) c).toNat - l.toNat :=
    sub_minU_toNat _ l (by omega)
  omega

private theorem loss_shortfall_of_pos {H : PortfolioHeader} {L : Leg} {M : Market}
    (hPos : 0 < legShortfallNat H L M) :
    TypedGeneralLiveness.kSideOf L M < L.entryK ∧
    L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < (lossOf L M).toNat ∧
    0 < (shortfallOf L M H).toNat := by
  have hLt := kSide_lt_of_shortfall_pos hPos
  have hLossEq : (lossOf L M).toNat = legLossNat L M := by
    unfold lossOf legLossNat
    simp only [hLt, ↓reduceIte]
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by omega))
  have hGt : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < (lossOf L M).toNat := by
    unfold legShortfallNat at hPos
    omega
  exact ⟨hLt, hGt, shortfall_toNat_pos (lossOf L M) L.posPnl H.capital L.lockedMm hGt⟩

private theorem nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hmem => ?_,
      ih (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) ht⟩
    obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hmem
    exact ha ((hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hEq) ▸ hb)

private theorem mem_le_sum {α : Type} {f : α → Nat} {x : α} {l : List α} (h : x ∈ l) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · have := ih ht
      omega

theorem book_mem_facts {w : TypedWorld} {c : AccountDb} {d m : ChainAcct} {mk : Pubkey}
    {j : Jb} (gb : GenesisBookInv w c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) (hp : PortfolioAt w.progId w.dexKey c j.key j.acct)
    (hilt : j.idx.toNat < 8) (hAct : j.leg.active ≠ 0) (hMkt : j.leg.market = mk)
    (hSide : j.leg.side ≠ SIDE_FLAT) :
    [w.dexKey, mk, j.key].Nodup ∧
    (∀ i < j.idx.toNat, (legOf j.acct i).active = 0 ∨ (legOf j.acct i).marketId ≠ (mktOf m).marketId) ∧
    j.leg.marketId = (mktOf m).marketId ∧ 0 < j.leg.rawBasis.toNat ∧
    j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then (mktOf m).rawBasisLong
      else (mktOf m).rawBasisShort).toNat ∧
    0 < (mktOf m).activeLegs.toNat ∧ j.leg.posPnl.toNat ≤ (mktOf m).totalPosPnl.toNat := by
  obtain ⟨openJb, flatJb, eb⟩ := extract_book_of_genesisBookInv gb hd hm
  have hIn := eb.complete j.key j.acct hp j.idx.toNat hilt hAct hMkt
  have hInOpen : j ∈ openJb := by
    rw [UInt64.ofNat_toNat] at hIn
    rcases hIn with hO | hF
    · exact hO
    · exact absurd (eb.flatOk _ hF).2.2.2.2.2.2.1 hSide
  obtain ⟨_, _, hfirst, _, hMid, _, _, hRawPos⟩ := eb.openOk j hInOpen
  have hRaw : j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then (mktOf m).rawBasisLong
      else (mktOf m).rawBasisShort).toNat := by
    by_cases hs : j.leg.side = SIDE_LONG
    · simp only [hs, ↓reduceIte]
      have h1 := mem_le_sum (f := fun x : Jb => if x.leg.side = SIDE_LONG then x.leg.rawBasis.toNat else 0) hInOpen
      have hL := eb.rawL
      simp only [hs, ↓reduceIte] at h1
      omega
    · simp only [hs, ↓reduceIte]
      have h1 := mem_le_sum (f := fun x : Jb => if x.leg.side = SIDE_LONG then 0 else x.leg.rawBasis.toNat) hInOpen
      have hS := eb.rawS
      simp only [hs, ↓reduceIte] at h1
      omega
  have hLegs : 0 < (mktOf m).activeLegs.toNat := by
    have hA := eb.legs
    have hPos := List.length_pos_of_mem hInOpen
    omega
  have hPnl : j.leg.posPnl.toNat ≤ (mktOf m).totalPosPnl.toNat := by
    have h1 := mem_le_sum (f := fun x : Jb => x.leg.posPnl.toNat) hInOpen
    have hP := eb.pnl
    omega
  have hDist : [w.dexKey, mk, j.key].Nodup := by
    have h1 := List.nodup_cons.mp eb.distinct
    have h2 := List.nodup_cons.mp h1.2
    have hMem : j.key ∈ openJb.map Jb.key ++ flatJb.map Jb.key :=
      List.mem_append.mpr (Or.inl (List.mem_map_of_mem hInOpen))
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_,
      List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩
    · rcases List.mem_cons.mp h with hEq | h'
      · exact h1.1 (hEq ▸ List.mem_cons_self ..)
      · exact h1.1 (List.mem_cons_of_mem _ ((List.mem_singleton.mp h') ▸ hMem))
    · exact h2.1 ((List.mem_singleton.mp h) ▸ hMem)
  exact ⟨hDist, hfirst, hMid, hRawPos, hRaw, hLegs, hPnl⟩

theorem clear_bankrupt_prepared_of_gb {w : TypedWorld} {c : AccountDb} {d m : ChainAcct}
    {mk : Pubkey} {j : Jb} (gb : GenesisBookInv w c) (hcdb : ChainDataBounded c)
    (hd : c.accts w.dexKey = some d) (hm : MarketAt w.progId w.dexKey c mk m)
    (hWd : (mktOf m).status = STATUS_WINDDOWN) (hp : PortfolioAt w.progId w.dexKey c j.key j.acct)
    (hilt : j.idx.toNat < 8) (hAct : j.leg.active ≠ 0) (hMkt : j.leg.market = mk)
    (hSide : j.leg.side ≠ SIDE_FLAT) (hSfPos : 0 < legShortfallNat j.hdr j.leg (mktOf m))
    (hSibs : ∀ i < 8, i ≠ j.idx.toNat → (legOf j.acct i).active ≠ 0 → (legOf j.acct i).side ≠ SIDE_FLAT →
      ∃ m_i, MarketAt w.progId w.dexKey c (legOf j.acct i).market m_i ∧
        (FreshLegAt c.slot (mktOf m_i) (legOf j.acct i) ∨
          ((legOf j.acct i).bankruptMark ≠ 0 ∧ (legOf j.acct i).lastRefreshSlot = c.slot ∧
            0 < legShortfallNat j.hdr (legOf j.acct i) (mktOf m_i))))
    (hMF : MarginFits j.leg (mktOf m) j.hdr) :
    ∃ (c1 : AccountDb) (d1 m1 : ChainAcct) (tr : w.AgaveTrace c c1),
      VaultScopedTrace w tr ∧ GenesisBookInv w c1 ∧ ChainDataBounded c1 ∧
      c1.accts w.dexKey = some d1 ∧ MarketAt w.progId w.dexKey c1 mk m1 ∧
      (mktOf m1).status = STATUS_WINDDOWN ∧ (mktOf m1).activeLegs.toNat = (mktOf m).activeLegs.toNat - 1 ∧
      ((mktOf m1).markPrice = (mktOf m).markPrice ∧ (mktOf m1).minMm = (mktOf m).minMm ∧
        (mktOf m1).mmBps = (mktOf m).mmBps ∧ (mktOf m1).imBps = (mktOf m).imBps) ∧
      (∀ k, k ≠ w.dexKey → k ≠ mk → k ≠ j.key → c1.accts k = c.accts k) := by
  obtain ⟨hDist, hfirst, hMid, hRawPos, hRaw, hLegs, hPnl⟩ :=
    book_mem_facts gb hd hm hp hilt hAct hMkt hSide
  let sibSlots : List Nat := (List.range 8).filter fun i =>
    decide (i ≠ j.idx.toNat ∧ (legOf j.acct i).active ≠ 0 ∧ (legOf j.acct i).side ≠ SIDE_FLAT)
  let trailing : List Pubkey := sibSlots.map fun i => (legOf j.acct i).market
  have hSibMem (i : Nat) : i ∈ sibSlots ↔
      i < 8 ∧ i ≠ j.idx.toNat ∧ (legOf j.acct i).active ≠ 0 ∧ (legOf j.acct i).side ≠ SIDE_FLAT := by
    simp only [sibSlots, List.mem_filter, List.mem_range, decide_eq_true_eq]
  have hTrNd : trailing.Nodup := nodup_map_on (fun a ha b hb hEq =>
    Classical.byContradiction fun hne => distinct_slot_markets_of_gb gb hp
      ((hSibMem a).mp ha).1 ((hSibMem b).mp hb).1 ((hSibMem a).mp ha).2.2.1 ((hSibMem b).mp hb).2.2.1 hne hEq)
    ((List.nodup_range).filter _)
  have hNotInTr (k : Pubkey) (hk : k = w.dexKey ∨ k = mk ∨ k = j.key) : k ∉ trailing := fun hMem => by
    obtain ⟨i, hiMem, hiEq⟩ := List.mem_map.mp hMem
    obtain ⟨hiLt, hiNe, hiA, hiS⟩ := (hSibMem i).mp hiMem
    obtain ⟨m_i, hm_i, _⟩ := hSibs i hiLt hiNe hiA hiS
    have ⟨hDx, hPk⟩ := mkt_ne_dex_and_pfl gb hd hm_i hp
    rcases hk with rfl | rfl | rfl
    · exact hDx hiEq
    · exact distinct_slot_markets_of_gb gb hp hiLt hilt hiA hAct hiNe (hiEq.trans hMkt.symm)
    · exact hPk hiEq
  have hNdTrail : (w.dexKey :: mk :: j.key :: trailing).Nodup := by
    have h1 := List.nodup_cons.mp hDist
    have h2 := List.nodup_cons.mp h1.2
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_,
      List.nodup_cons.mpr ⟨hNotInTr j.key (Or.inr (Or.inr rfl)), hTrNd⟩⟩⟩
    · rcases List.mem_cons.mp h with hEq | h'
      · exact h1.1 (hEq ▸ List.mem_cons_self ..)
      · rcases List.mem_cons.mp h' with hEq | h''
        · exact h1.1 (List.mem_cons_of_mem _ (hEq ▸ List.mem_cons_self ..))
        · exact hNotInTr w.dexKey (Or.inl rfl) h''
    · rcases List.mem_cons.mp h with hEq | h'
      · exact h2.1 (hEq ▸ List.mem_cons_self ..)
      · exact hNotInTr mk (Or.inr (Or.inl rfl)) h'
  have hTrLen : trailing.length ≤ 8 := by
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (by decide)
  have hTrInfo : ∀ k ∈ trailing, TrailMktInfo (worldPr w).pid c k := fun k hk => by
    obtain ⟨i, hiMem, rfl⟩ := List.mem_map.mp hk
    obtain ⟨hiLt, hiNe, hiA, hiS⟩ := (hSibMem i).mp hiMem
    obtain ⟨m_i, hm_i, _⟩ := hSibs i hiLt hiNe hiA hiS
    exact ⟨m_i, hm_i.1, hm_i.2.1.1, hm_i.2.1.2.1, hm_i.2.1.2.2⟩
  have hSibPre : ∀ i : Nat, i < 8 → i ≠ j.idx.toNat →
      let li := portfolioLayout.readSlotBytes j.acct.data i
      li.active ≠ 0 → li.side ≠ SIDE_FLAT → 0 < li.rawBasis.toNat ∧
      ((∃ b ∈ ([] : List Pb), b.idx.toNat = i) ∨ (∃ s ∈ ([] : List RefreshSol), s.idx.toNat = i) ∨
        SiblingFresh c mk trailing (foldSolH j.acct j.hdr []) li) := fun i hiLt hiNe hiA hiS => by
    obtain ⟨_, _, _, _, _, _, hPfl, _⟩ := gb.book
    have hRawI : 0 < (portfolioLayout.readSlotBytes j.acct.data i).rawBasis.toNat := by
      rcases (hPfl j.key j.acct hp).1 i hiLt hiA with ⟨_, hPos⟩ | ⟨hFl, _⟩
      · exact hPos
      · exact absurd hFl hiS
    obtain ⟨m_i, hm_i, hOk⟩ := hSibs i hiLt hiNe hiA hiS
    obtain ⟨r, hr⟩ := List.mem_iff_get.mp (List.mem_map.mpr ⟨i, (hSibMem i).mpr ⟨hiLt, hiNe, hiA, hiS⟩, rfl⟩)
    have hNeMkt : (portfolioLayout.readSlotBytes j.acct.data i).market ≠ mk := by
      rw [← hMkt]
      exact distinct_slot_markets_of_gb gb hp hiLt hilt hiA hAct hiNe
    refine ⟨hRawI, Or.inr (Or.inr ⟨⟨r, hr.symm⟩, hNeMkt, ?_, fun m' hm' => ?_⟩)⟩
    · rcases hOk with hF | ⟨_, hSl, _⟩
      · exact hF.1
      · exact hSl
    · cases Option.some.inj (hm'.symm.trans hm_i.1)
      rcases hOk with hF | ⟨hBm, _, hSfI⟩
      · exact Or.inl hF.2
      · obtain ⟨hLtI, hGtI, _⟩ := loss_shortfall_of_pos hSfI
        exact Or.inr ⟨hBm, hLtI, hGtI⟩
  obtain ⟨hLtT, hGtT, hSfT⟩ := loss_shortfall_of_pos hSfPos
  have hLock : j.leg.lockedMm.toNat ≤ j.hdr.totalLockedMm.toNat :=
    lockFits_of_genesisInv gb.gi hp hilt hAct
  have hCap : j.hdr.capital.toNat + j.hdr.totalLockedMm.toNat < 2 ^ 64 :=
    capFits_of_genesisInv gb.gi hd hp
  have hCredLe : j.hdr.capital.toNat + j.hdr.totalLockedMm.toNat ≤ (dexOf d).totalCapital.toNat :=
    credit_le_totalCapital_of_genesisInv gb.gi hd hp
  have hDebCap : (j.hdr.capital + j.leg.lockedMm).toNat ≤ (dexOf d).totalCapital.toNat := by
    rw [u64_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hLock _) hCap)]
    exact Nat.le_trans (Nat.add_le_add_left hLock _) hCredLe
  have hBufLe := bufCharge_le_totalBuffer_of_genesisInv (L := j.leg) (H := j.hdr) gb.gi hd hm
  obtain ⟨h1, h2, h3, h4⟩ := gb.step_headroom hd hm hBufLe hDebCap
  have hPre : FullPre (worldPr w) w.dexKey mk c d m (.bankrupt j [] [] trailing) :=
    ⟨wdEnv_of_gb gb hcdb hd hm hWd, hNdTrail, List.nodup_nil, hp.1,
      List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
      (fun _ h => by cases h), ⟨True.intro, fun _ h => by cases h⟩,
      hp.2.1.1, hp.2.1.2.1, hp.2.1.2.2, hp.2.2, hilt, hfirst, ⟨hAct, hMid, hMkt, hSide, hRawPos⟩,
      hTrLen, hTrInfo, hSibPre, (fun _ h => by cases h), (fun _ h => by cases h),
      ⟨hLtT, hSfT, hRaw, hLegs, hPnl, hLock, hCap,
        ⟨by
            dsimp only [mktOf] at hGtT
            omega, hDebCap⟩, hBufLe,
        h1, h2, h3, h4, hMF.1, hMF.2.1, hMF.2.2.1, hMF.2.2.2.1,
        hMF.2.2.2.2.1, hMF.2.2.2.2.2.1, hMF.2.2.2.2.2.2⟩⟩
  obtain ⟨c1, d1, m1, step⟩ := full_step_run (worldPr w) (.bankrupt j [] [] trailing) hPre
  obtain ⟨tr, sc⟩ := fullStep_extend_vaultScopedTrace w (VaultScopedTrace.refl c) step
  have gb1 := genesisBookInv_step gb step
  cases step with
  | bankrupt _ _ _ _ _ _ _ _ _ _ post =>
    have hm1 : MarketAt w.progId w.dexKey c1 mk m1 :=
      ⟨post.1.hm, ⟨post.1.om, post.1.sm, post.1.mmagic⟩, post.1.mdex⟩
    have hDec : (mktOf m1).activeLegs.toNat = (mktOf m).activeLegs.toNat - 1 := by
      rw [mktOf, post.2.2.1]
      dsimp only [losingClearedM]
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by exact hLegs : (1 : UInt64).toNat ≤ _))]
      rfl
    have hStatM : (mktOf m1).markPrice = (mktOf m).markPrice ∧ (mktOf m1).minMm = (mktOf m).minMm ∧
        (mktOf m1).mmBps = (mktOf m).mmBps ∧ (mktOf m1).imBps = (mktOf m).imBps := by
      rw [mktOf, post.2.2.1]
      by_cases hs : j.leg.side = SIDE_LONG
      all_goals simp [mktOf, losingClearedM, closeWdM, waterfallM, creditedM, hs]
    exact ⟨c1, d1, m1, tr, sc, gb1, post.1.cdb, post.1.hd, hm1, post.1.winddown, hDec, hStatM,
      fun k h1 h2 h3 => post.2.2.2.2.2 k h1 h2 h3 (by simp) (by simp)⟩

#print axioms clear_bankrupt_prepared_of_gb

end Percolator.Verify.TypedWindDownDynStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownDynStep."
