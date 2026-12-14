import Percolator.Verify.TypedWindDownGenesisBookAux

/-!
# Generalized Wind-Down Step & Full Drain Synthesis (Issue #146 Items 1–2)

Advances `GeneralizedWindDownBook` across `FullStep` without `BookHeadroom`, synthesizes
`FullPlan`, and executes `FullDrainTrace` from `GenesisBookInv`, preserving every flat
claimant `j ∈ flatJb` untouched and draining all open legs (`activeLegs = rawBasis = oi = 0`).
-/

namespace Percolator.Verify.TypedWindDownGenesisStep

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownZeroOiDrain TypedWindDownPlan
open TypedWindDownReachableAux TypedWindDownBookBase TypedWindDownBookStep TypedWindDownBookEntry
open TypedMarketBookBase TypedMarketBookTrace TypedWindDownGenesisBookAux

private theorem withActive_props (M : Market) (al : UInt64) :
    let M' := { M with activeLegs := al }
    StepStatic M M' ∧ ZeroOiPres M M' ∧ M'.rawBasisLong = M.rawBasisLong ∧ M'.rawBasisShort = M.rawBasisShort ∧
    M'.insurance = M.insurance ∧ M'.realizedPool = M.realizedPool ∧ M'.totalPosPnl = M.totalPosPnl ∧
    M'.activeLegs = al :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨id, id⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem capDebOf_le_add_locked (L : Leg) (M : Market) (H : PortfolioHeader)
    (hLock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hCap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    (capDebOf L M H).toNat ≤ (H.capital + L.lockedMm).toNat := by
  have hfd := minU_le_right_nat' (lossOf L M - minU (lossOf L M) L.posPnl) H.capital
  have hld := minU_le_right_nat' ((lossOf L M - minU (lossOf L M) L.posPnl) -
    minU (lossOf L M - minU (lossOf L M) L.posPnl) H.capital) L.lockedMm
  unfold capDebOf
  rw [u64_add_toNat (by omega), u64_add_toNat (by omega)]
  omega

private theorem bankrupt_effects_of_bounds {dk mk : Pubkey} {c c₂ : AccountDb} {d m d₂ m₂ : ChainAcct}
    {j : Jb} {bs : List Pb} {sols : List RefreshSol} {tr : List Pubkey}
    (hPnl : j.leg.posPnl.toNat ≤ (mktOf m).totalPosPnl.toNat)
    (hLock : j.leg.lockedMm.toNat ≤ (foldSolH j.acct j.hdr sols).totalLockedMm.toNat)
    (hCap : (foldSolH j.acct j.hdr sols).capital.toNat +
      (foldSolH j.acct j.hdr sols).totalLockedMm.toNat < 2 ^ 64)
    (hHi1 : (mktOf m).insurance.toNat +
      (bufChargeOf j.leg (mktOf m) (foldSolH j.acct j.hdr sols)).toNat +
      ((foldSolH j.acct j.hdr sols).capital + j.leg.lockedMm).toNat < 2 ^ 64)
    (hHi2 : (dexOf d).totalInsurance.toNat +
      (bufChargeOf j.leg (mktOf m) (foldSolH j.acct j.hdr sols)).toNat +
      ((foldSolH j.acct j.hdr sols).capital + j.leg.lockedMm).toNat < 2 ^ 64)
    (hHi3 : (mktOf m).realizedPool.toNat +
      (bufChargeOf j.leg (mktOf m) (foldSolH j.acct j.hdr sols)).toNat +
      ((foldSolH j.acct j.hdr sols).capital + j.leg.lockedMm).toNat < 2 ^ 64)
    (hHi4 : (dexOf d).totalResidual.toNat +
      (bufChargeOf j.leg (mktOf m) (foldSolH j.acct j.hdr sols)).toNat +
      ((foldSolH j.acct j.hdr sols).capital + j.leg.lockedMm).toNat < 2 ^ 64)
    (hRaw : j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then (mktOf m).rawBasisLong
      else (mktOf m).rawBasisShort).toNat)
    (hLegs : 0 < (mktOf m).activeLegs.toNat)
    (rd₂ : Dex.readBytes d₂.data = losingClearedD (Dex.readBytes d.data) (Market.readBytes m.data)
      j.leg (foldSolH j.acct j.hdr sols))
    (rm₂ : Market.readBytes m₂.data = losingClearedM (Market.readBytes m.data)
      j.leg (foldSolH j.acct j.hdr sols))
    (hsl : c₂.slot = c.slot)
    (hfr : ∀ k, k ≠ dk → k ≠ mk → k ≠ j.key → k ∉ bs.map Pb.mkt → k ∉ sols.map RefreshSol.mkt →
      c₂.accts k = c.accts k) :
    StepEffects dk mk c c₂ d m d₂ m₂ (.bankrupt j bs sols tr) := by
  let H1 := foldSolH j.acct j.hdr sols
  let pb := minU (lossOf j.leg (mktOf m)) j.leg.posPnl
  let buf := bufChargeOf j.leg (mktOf m) H1
  let deb := capDebOf j.leg (mktOf m) H1
  have hpbL : pb.toNat ≤ j.leg.posPnl.toNat := minU_le_right_nat' _ _
  have hpb : pb.toNat ≤ (mktOf m).totalPosPnl.toNat := Nat.le_trans hpbL hPnl
  have hDebLe : deb.toNat ≤ (H1.capital + j.leg.lockedMm).toNat :=
    capDebOf_le_add_locked j.leg (mktOf m) H1 hLock hCap
  have hBd : buf.toNat + deb.toNat ≤ (OpenEntry.bankrupt j bs sols tr).inflowCap (mktOf m) :=
    Nat.add_le_add (minU_le_left_nat _ _) hDebLe
  have wb := waterfall_bounds (dexOf d) (mktOf m) pb buf deb hpb
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hDebLe _) hHi1)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hDebLe _) hHi2)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hDebLe _) hHi3)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hDebLe _) hHi4)
  have wz := waterfallM_static_zero (mktOf m) pb buf deb
  have cz := closeWdM_static_zero (waterfallM (mktOf m) pb buf deb) j.leg.side j.leg.rawBasis
  have wa := withActive_props (closeWdM (waterfallM (mktOf m) pb buf deb) j.leg.side j.leg.rawBasis)
    ((mktOf m).activeLegs - 1)
  have cr := closeWdM_raw (waterfallM (mktOf m) pb buf deb) j.leg (by
    rw [wz.2.2.1, wz.2.2.2.1]
    exact hRaw)
  have rd₂' : dexOf d₂ = waterfallD (dexOf d) (mktOf m) pb buf deb := rd₂
  have rm₂' : mktOf m₂ = { closeWdM (waterfallM (mktOf m) pb buf deb) j.leg.side j.leg.rawBasis
      with activeLegs := (mktOf m).activeLegs - 1 } := rm₂
  refine ⟨rm₂' ▸ wz.1.trans (cz.1.trans wa.1), rm₂' ▸ wz.2.1.trans (cz.2.1.trans wa.2.1),
    by
      dsimp only [OpenEntry.j]
      rw [rm₂', wa.2.2.1, cr.1, wz.2.2.1]
      rfl,
    by
      dsimp only [OpenEntry.j]
      rw [rm₂', wa.2.2.2.1, cr.2, wz.2.2.2.1]
      rfl,
    rm₂' ▸ wa.2.2.2.2.2.2.2.symm ▸ u64_sub_toNat hLegs,
    by rw [rm₂', wa.2.2.2.2.1, cz.2.2.1]
       omega,
    by rw [rd₂']
       omega,
    by rw [rm₂', wa.2.2.2.2.2.1, cz.2.2.2.1]
       omega,
    by rw [rd₂']
       omega,
    by
      dsimp only [OpenEntry.j]
      rw [rm₂', wa.2.2.2.2.2.2.1, cz.2.2.2.2, wb.2.2.2.2]
      omega,
    hsl, fun k h1 h2 h3 haux => by
      simp only [OpenEntry.auxKeys, List.mem_append, not_or] at haux
      exact hfr k h1 h2 h3 haux.1 haux.2⟩

private theorem bankrupt_step_effects {w : TypedWorld} {mk : Pubkey} {c c₂ : AccountDb}
    {d m d₂ m₂ : ChainAcct} {j : Jb} {bs : List Pb} {sols : List RefreshSol} {tr : List Pubkey}
    (pre : FullPre (worldPr w) w.dexKey mk c d m (.bankrupt j bs sols tr))
    (step : FullStep (worldPr w) w.dexKey mk c d m (.bankrupt j bs sols tr) c₂ d₂ m₂) :
    StepEffects w.dexKey mk c c₂ d m d₂ m₂ (.bankrupt j bs sols tr) := by
  cases step with
  | bankrupt _ _ _ _ _ _ _ _ _ _ post =>
    obtain ⟨-, -, hRaw', hLegs', hPnl', hLock', hCap', -, -, hB1, hB2, hB3, hB4, -⟩ := pre.hPostBounds
    exact bankrupt_effects_of_bounds hPnl' hLock' hCap' hB1 hB2 hB3 hB4 hRaw' hLegs'
      post.2.1 post.2.2.1 post.2.2.2.2.1 post.2.2.2.2.2

private theorem sumInflow_singleton (M : Market) (e : OpenEntry) : sumInflow M [e] = e.inflowCap M :=
  Nat.add_zero (e.inflowCap M)

private theorem solvent_step_effects {w : TypedWorld} {mk : Pubkey} {c c₂ : AccountDb}
    {d m d₂ m₂ : ChainAcct} {j : Jb}
    (pre : FullPre (worldPr w) w.dexKey mk c d m (.solventLoss j))
    (step : FullStep (worldPr w) w.dexKey mk c d m (.solventLoss j) c₂ d₂ m₂)
    (hRaw : j.leg.rawBasis.toNat ≤
      (if j.leg.side = SIDE_LONG then (mktOf m).rawBasisLong else (mktOf m).rawBasisShort).toNat)
    (hLegs : 0 < (mktOf m).activeLegs.toNat) (hPnl : j.leg.posPnl.toNat ≤ (mktOf m).totalPosPnl.toNat)
    (h1 : (mktOf m).insurance.toNat + 0 + (capDebOf j.leg (mktOf m) j.hdr).toNat < 2 ^ 64)
    (h2 : (dexOf d).totalInsurance.toNat + 0 + (capDebOf j.leg (mktOf m) j.hdr).toNat < 2 ^ 64)
    (h3 : (mktOf m).realizedPool.toNat + 0 + (capDebOf j.leg (mktOf m) j.hdr).toNat < 2 ^ 64)
    (h4 : (dexOf d).totalResidual.toNat + 0 + (capDebOf j.leg (mktOf m) j.hdr).toNat < 2 ^ 64) :
    StepEffects w.dexKey mk c c₂ d m d₂ m₂ (.solventLoss j) := by
  rw [Nat.add_zero] at h1 h2 h3 h4
  have hS := sumInflow_singleton (mktOf m) (.solventLoss j)
  exact fullStep_effects (e := .solventLoss j) (es := []) pre step hRaw hLegs hPnl
    ⟨hS.symm ▸ h1, hS.symm ▸ h2, hS.symm ▸ h3, hS.symm ▸ h4⟩

private theorem zeroInflow_headroom (D : Dex) (M : Market) (e : OpenEntry)
    (hz : e.inflowCap M = 0) : BookHeadroom D M [e] :=
  have hs : sumInflow M [e] = 0 := (sumInflow_singleton M e).trans hz
  ⟨hs.symm ▸ M.insurance.toNat_lt, hs.symm ▸ D.totalInsurance.toNat_lt,
   hs.symm ▸ M.realizedPool.toNat_lt, hs.symm ▸ D.totalResidual.toNat_lt⟩

private theorem fullStep_effects_of_gb {w : TypedWorld} {mk : Pubkey} {c c₂ : AccountDb}
    {d m d₂ m₂ : ChainAcct} {e : OpenEntry} {es : List OpenEntry} {flatJb : List Jb}
    (gb : GenesisBookInv w c) (en : WdEnv w.progId w.dexKey mk c d m)
    (book : GeneralizedWindDownBook w mk c d m (e :: es) flatJb)
    (pre : FullPre (worldPr w) w.dexKey mk c d m e.toStep)
    (step : FullStep (worldPr w) w.dexKey mk c d m e.toStep c₂ d₂ m₂) :
    StepEffects w.dexKey mk c c₂ d m d₂ m₂ e := by
  have hm : MarketAt w.progId w.dexKey c mk m := ⟨en.hm, ⟨en.om, en.sm, en.mmagic⟩, en.mdex⟩
  obtain ⟨hp, hilt, _, htar, _, _⟩ := book.entries e (List.mem_cons_self ..)
  have hRaw : e.j.leg.rawBasis.toNat ≤
      (if e.j.leg.side = SIDE_LONG then (mktOf m).rawBasisLong else (mktOf m).rawBasisShort).toNat := by
    by_cases hs : e.j.leg.side = SIDE_LONG
    · simpa only [hs, ↓reduceIte, book.rawL, sumLong, List.map_cons, List.sum_cons] using Nat.le_add_right ..
    · simpa only [hs, ↓reduceIte, book.rawS, sumShort, List.map_cons, List.sum_cons] using Nat.le_add_right ..
  have hLegs : 0 < (mktOf m).activeLegs.toNat := book.legs ▸ Nat.succ_pos _
  have hPnl : e.j.leg.posPnl.toNat ≤ (mktOf m).totalPosPnl.toNat :=
    Nat.le_trans (by simpa only [sumPosPnl, List.map_cons, List.sum_cons] using Nat.le_add_right ..) book.pnl
  cases e with
  | deadPostAdl j =>
    exact fullStep_effects (e := .deadPostAdl j) (es := []) pre step hRaw hLegs hPnl
      (zeroInflow_headroom _ _ _ rfl)
  | notLosing j =>
    exact fullStep_effects (e := .notLosing j) (es := []) pre step hRaw hLegs hPnl
      (zeroInflow_headroom _ _ _ rfl)
  | solventLoss j =>
    dsimp only [OpenEntry.j] at hp hilt htar hRaw hPnl
    have hDeb : (capDebOf j.leg (mktOf m) j.hdr).toNat ≤ (dexOf d).totalCapital.toNat :=
      capDeb_le_totalCapital_of_genesisInv (M := mktOf m) gb.gi en.hd hp hilt htar.1
    obtain ⟨h1, h2, h3, h4⟩ := gb.step_headroom en.hd hm (Nat.zero_le _) hDeb
    exact solvent_step_effects pre step hRaw hLegs hPnl h1 h2 h3 h4
  | bankrupt j bs sols tr =>
    exact bankrupt_step_effects pre step

/-- Advances `GeneralizedWindDownBook` across a single `FullStep` while keeping every `j ∈ flatJb` untouched. -/
theorem generalized_book_step {w : TypedWorld} {mk : Pubkey} {c c₂ : AccountDb}
    {d m d₂ m₂ : ChainAcct} {e : OpenEntry} {es : List OpenEntry} {flatJb : List Jb}
    (gb : GenesisBookInv w c) (en : WdEnv w.progId w.dexKey mk c d m)
    (book : GeneralizedWindDownBook w mk c d m (e :: es) flatJb)
    (pre : FullPre (worldPr w) w.dexKey mk c d m e.toStep)
    (step : FullStep (worldPr w) w.dexKey mk c d m e.toStep c₂ d₂ m₂) :
    GeneralizedWindDownBook w mk c₂ d₂ m₂ es flatJb ∧
    StepEffects w.dexKey mk c c₂ d m d₂ m₂ e ∧
    (∀ j ∈ flatJb, c₂.accts j.key = c.accts j.key) := by
  have eff := fullStep_effects_of_gb gb en book pre step
  have hnd1 := List.nodup_cons.mp book.distinct
  have hnd2 := List.nodup_cons.mp hnd1.2
  have hnd3 := List.nodup_cons.mp hnd2.2
  have hpw := List.pairwise_cons.mp book.disjoint
  have hdist : (w.dexKey :: mk :: (es.map (·.j.key) ++ flatJb.map Jb.key)).Nodup :=
    List.nodup_cons.mpr ⟨fun h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact hnd1.1 (List.mem_cons_self ..)
      · exact hnd1.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')),
      List.nodup_cons.mpr ⟨fun h => hnd2.1 (List.mem_cons_of_mem _ h), hnd3.2⟩⟩
  have hFlatFr : ∀ j ∈ flatJb, c₂.accts j.key = c.accts j.key := by
    intro j hj
    have hmem : j.key ∈ es.map (·.j.key) ++ flatJb.map Jb.key :=
      List.mem_append.mpr (Or.inr (List.mem_map_of_mem hj))
    have hneD : j.key ≠ w.dexKey := fun h => hnd1.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h ▸ hmem)))
    have hneM : j.key ≠ mk := fun h => hnd2.1 (List.mem_cons_of_mem _ (h ▸ hmem))
    have hneE : j.key ≠ e.j.key := fun h => hnd3.1 (by simpa [h] using hmem)
    have hNotAux := entry_not_in_auxKeys (book.flatEntries j hj).1 (book.entries e (List.mem_cons_self ..))
    exact eff.frame j.key hneD hneM hneE hNotAux
  refine ⟨⟨hdist, hpw.2, ?_, ?_, ?_, ?_, ?_, ?_⟩, eff, hFlatFr⟩
  · rw [eff.rawL, book.rawL]
    simp only [sumLong, List.map_cons, List.sum_cons]
    omega
  · rw [eff.rawS, book.rawS]
    simp only [sumShort, List.map_cons, List.sum_cons]
    omega
  · rw [eff.legs, book.legs]
    simp only [List.length_cons]
    omega
  · have hp := book.pnl
    simp only [sumPosPnl, List.map_cons, List.sum_cons] at hp ⊢
    have hlo := eff.pnlLo
    omega
  · intro e₂ he₂
    have hmem : e₂.j.key ∈ es.map (·.j.key) ++ flatJb.map Jb.key :=
      List.mem_append.mpr (Or.inl (List.mem_map_of_mem he₂))
    have hneD : e₂.j.key ≠ w.dexKey := fun h => hnd1.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h ▸ hmem)))
    have hneM : e₂.j.key ≠ mk := fun h => hnd2.1 (List.mem_cons_of_mem _ (h ▸ hmem))
    exact entryOk_step eff hneD hneM (hpw.1 e₂ he₂) (book.entries e₂ (List.mem_cons_of_mem _ he₂))
  · intro j hj
    obtain ⟨hp, hilt, hfirst, htar⟩ := book.flatEntries j hj
    refine ⟨⟨(hFlatFr j hj).trans hp.1, hp.2⟩, hilt, ?_, ?_⟩
    · intro i hi
      rw [eff.static.1]
      exact hfirst i hi
    · rw [eff.static.1]
      exact htar

/-- Synthesizes a valid `FullPlan` directly from `GenesisBookInv` + `GeneralizedWindDownBook`,
    preserving `GenesisBookInv`, `StepStatic`, and keeping all `j ∈ flatJb` untouched. -/
theorem synthesize_generalized_plan {w : TypedWorld} {mk : Pubkey}
    {Q : Chain → ChainAcct → ChainAcct → Prop} (es : List OpenEntry) (flatJb : List Jb)
    {c : AccountDb} {d m : ChainAcct}
    (gb : GenesisBookInv w c) (en : WdEnv w.progId w.dexKey mk c d m)
    (book : GeneralizedWindDownBook w mk c d m es flatJb)
    (hQ : ∀ c₁ d₁ m₁, FullDrainTrace (worldPr w) w.dexKey mk (es.map OpenEntry.toStep) c d m c₁ d₁ m₁ →
      WdEnv w.progId w.dexKey mk c₁ d₁ m₁ → GenesisBookInv w c₁ →
      StepStatic (mktOf m) (mktOf m₁) →
      (∀ j ∈ flatJb, c₁.accts j.key = some j.acct) →
      (mktOf m₁).rawBasisLong = 0 → (mktOf m₁).rawBasisShort = 0 → (mktOf m₁).activeLegs = 0 →
      Q c₁ d₁ m₁) :
    FullPlan (worldPr w) w.dexKey mk Q (es.map OpenEntry.toStep) c d m := by
  induction es generalizing c d m with
  | nil =>
    have hrl : (mktOf m).rawBasisLong = 0 :=
      UInt64.toNat_inj.mp (book.rawL.trans (by simp [sumLong]))
    have hrs : (mktOf m).rawBasisShort = 0 :=
      UInt64.toNat_inj.mp (book.rawS.trans (by simp [sumShort]))
    have hal : (mktOf m).activeLegs = 0 :=
      UInt64.toNat_inj.mp (book.legs.trans (by simp))
    exact ⟨hrl, hrs, hal, hQ c d m (.nil c d m) en gb
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun j hj => (book.flatEntries j hj).1.1) hrl hrs hal⟩
  | cons e rest ih =>
    have pre := entry_to_fullPre_of_gb gb en book
    have hm : MarketAt w.progId w.dexKey c mk m := ⟨en.hm, ⟨en.om, en.sm, en.mmagic⟩, en.mdex⟩
    refine ⟨pre, fun c₁ d₁ m₁ step => ?_⟩
    have gb₁ := genesisBookInv_step gb step
    have inv := full_step_invariant pre step (oiLeRaw_of_genesisInv gb.gi hm)
    obtain ⟨book₁, eff, _⟩ := generalized_book_step gb en book pre step
    exact ih gb₁ inv.1 book₁ fun c₂ d₂ m₂ tr' en₂ gb₂ hSt hFr =>
      hQ c₂ d₂ m₂ (.cons step tr') en₂ gb₂ (eff.static.trans hSt) hFr

#print axioms generalized_book_step
#print axioms synthesize_generalized_plan

end Percolator.Verify.TypedWindDownGenesisStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownGenesisStep."
