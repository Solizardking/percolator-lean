import Percolator.Verify.TypedResolvedClaimDrain
import Percolator.Verify.TypedWindDownDrainClaimants

/-!
# Generalized Wind-Down Book & Headroom-Free `FullPre` Synthesis (Issue #146 Items 1–2)

Defines `FlatEntryOk` (flat `posPnl > 0` claimants kept alive by `debitLegRaw` + `freeLegIfEmpty`)
and `GeneralizedWindDownBook` covering BOTH open legs (`es`) AND flat claimants (`flatJb`) with
ZERO `BookHeadroom` premise, discharging all per-step overflow bounds directly from `GenesisBookInv`.
-/

namespace Percolator.Verify.TypedWindDownGenesisBookAux

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownZeroOiDrain TypedWindDownPlan
open TypedWindDownReachableAux TypedWindDownBookBase TypedWindDownBookStep TypedWindDownBookEntry
open TypedMarketBookBase TypedMarketBookTrace TypedMarketBookExtractAux TypedMarketBookExtract

/-- Flat claimant (`side = SIDE_FLAT`, `rawBasis = 0`, `lockedMm = 0`, `0 < posPnl`) on a wind-down market. -/
def FlatEntryOk (w : TypedWorld) (mk : Pubkey) (c : AccountDb) (m : ChainAcct) (j : Jb) : Prop :=
  PortfolioAt w.progId w.dexKey c j.key j.acct ∧ j.idx.toNat < 8 ∧
  (∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
    (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ (mktOf m).marketId) ∧
  (j.leg.active ≠ 0 ∧ j.leg.marketId = (mktOf m).marketId ∧ j.leg.market = mk ∧
    j.leg.side = SIDE_FLAT ∧ j.leg.rawBasis = 0 ∧ j.leg.lockedMm = 0 ∧ 0 < j.leg.posPnl.toNat)

/-- Generalized wind-down book tracking BOTH open legs (`es`) AND flat `posPnl > 0` claimants (`flatJb`),
    with ZERO `BookHeadroom` premise (all overflow headroom derives from `GenesisBookInv`). -/
structure GeneralizedWindDownBook (w : TypedWorld) (mk : Pubkey) (c : AccountDb)
    (d m : ChainAcct) (es : List OpenEntry) (flatJb : List Jb) : Prop where
  distinct : (w.dexKey :: mk :: (es.map (·.j.key) ++ flatJb.map Jb.key)).Nodup
  disjoint : es.Pairwise StepDisjoint
  rawL : (mktOf m).rawBasisLong.toNat = sumLong es
  rawS : (mktOf m).rawBasisShort.toNat = sumShort es
  legs : (mktOf m).activeLegs.toNat = es.length
  pnl : sumPosPnl es ≤ (mktOf m).totalPosPnl.toNat
  entries : ∀ e ∈ es, EntryOk w mk c m e
  flatEntries : ∀ j ∈ flatJb, FlatEntryOk w mk c m j

theorem entry_not_in_auxKeys {w : TypedWorld} {mk k : Pubkey} {c : AccountDb}
    {m f : ChainAcct} {e : OpenEntry}
    (hp : PortfolioAt w.progId w.dexKey c k f) (hok : EntryOk w mk c m e) : k ∉ e.auxKeys := by
  have hSzNe : portfolioLayout.totalSize.toNat ≠ Market.size.toNat := by decide
  cases e with
  | deadPostAdl _ | notLosing _ | solventLoss _ => simp [OpenEntry.auxKeys]
  | bankrupt j bs sols tr =>
    intro hmem
    simp only [OpenEntry.auxKeys, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨b, hb, rfl⟩ | ⟨s, hs, rfl⟩
    · have h1 := hok.2.2.2.2.2.hb b hb
      have heq : f = b.macct := Option.some.inj (hp.1.symm.trans h1.1)
      exact hSzNe (hp.2.1.2.1.symm.trans ((congrArg (fun a => a.data.size) heq).trans h1.2.1.size))
    · have h1 : c.accts s.mkt = some s.macct ∧ MAcc w.progId w.dexKey s.macct := by
        have hsol := hok.2.2.2.2.2.hsol.1
        clear hok
        generalize j.hdr = H at hsol
        induction sols generalizing H with
        | nil => cases hs
        | cons s' ss ih =>
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact ⟨hsol.1.hm, hsol.1.ma⟩
          · exact ih hs' _ hsol.2
      have heq : f = s.macct := Option.some.inj (hp.1.symm.trans h1.1)
      exact hSzNe (hp.2.1.2.1.symm.trans ((congrArg (fun a => a.data.size) heq).trans h1.2.size))

/-- Synthesizes `FullPre` for the head open entry directly from `GenesisBookInv` (no `BookHeadroom`). -/
theorem entry_to_fullPre_of_gb {w : TypedWorld} {mk : Pubkey} {c : AccountDb} {d m : ChainAcct}
    {e : OpenEntry} {es : List OpenEntry} {flatJb : List Jb}
    (gb : GenesisBookInv w c) (en : WdEnv w.progId w.dexKey mk c d m)
    (book : GeneralizedWindDownBook w mk c d m (e :: es) flatJb) :
    FullPre (worldPr w) w.dexKey mk c d m e.toStep := by
  have hm : MarketAt w.progId w.dexKey c mk m := ⟨en.hm, ⟨en.om, en.sm, en.mmagic⟩, en.mdex⟩
  have hOi := oiLeRaw_of_genesisInv gb.gi hm
  obtain ⟨hp, hilt, hfirst, htar, hrmf, hcls⟩ := book.entries e (List.mem_cons_self ..)
  have hdist : [w.dexKey, mk, e.j.key].Nodup := by
    have nd1 := List.nodup_cons.mp book.distinct
    have nd2 := List.nodup_cons.mp nd1.2
    refine List.nodup_cons.mpr ⟨fun h => ?_,
      List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩
    · rcases List.mem_cons.mp h with rfl | h'
      · exact nd1.1 (List.mem_cons_self ..)
      · exact nd1.1 (List.mem_cons_of_mem _ ((List.mem_singleton.mp h') ▸ List.mem_cons_self ..))
    · exact nd2.1 ((List.mem_singleton.mp h) ▸ List.mem_cons_self ..)
  have hRaw : e.j.leg.rawBasis.toNat ≤
      (if e.j.leg.side = SIDE_LONG then (mktOf m).rawBasisLong else (mktOf m).rawBasisShort).toNat := by
    by_cases hs : e.j.leg.side = SIDE_LONG
    · simp only [hs, ↓reduceIte]
      rw [book.rawL]
      simp only [sumLong, List.map_cons, List.sum_cons, hs, ↓reduceIte]
      exact Nat.le_add_right ..
    · simp only [hs, ↓reduceIte]
      rw [book.rawS]
      simp only [sumShort, List.map_cons, List.sum_cons, hs, ↓reduceIte]
      exact Nat.le_add_right ..
  have hLegs : 0 < (mktOf m).activeLegs.toNat := by
    rw [book.legs]
    exact Nat.succ_pos _
  have hPnl : e.j.leg.posPnl.toNat ≤ (mktOf m).totalPosPnl.toNat := by
    have h0 : e.j.leg.posPnl.toNat ≤ sumPosPnl (e :: es) := by
      simp only [sumPosPnl, List.map_cons, List.sum_cons]
      exact Nat.le_add_right ..
    exact Nat.le_trans h0 book.pnl
  have hLock := lockFits_of_genesisInv gb.gi hp hilt htar.1
  have hCap := capFits_of_genesisInv gb.gi en.hd hp
  have hmf := hrmf.toMarginFits hOi
  cases e with
  | deadPostAdl j =>
    exact ⟨en, hdist, hp.1, hp.2.1.1, hp.2.1.2.1, hp.2.1.2.2, hp.2.2, hilt, hfirst, htar,
      hcls.2, hcls.1, hRaw, hLegs,
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_left ..) _) hrmf.2.1,
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_left ..) _) hrmf.2.2, hLock, hCap⟩
  | notLosing j =>
    exact ⟨en, hdist, hp.1, hp.2.1.1, hp.2.1.2.1, hp.2.1.2.2, hp.2.2, hilt, hfirst, htar,
      hcls, hRaw, hLegs, hmf, hLock, hCap⟩
  | solventLoss j =>
    dsimp only [OpenEntry.j] at hp hilt htar
    have hDeb : (capDebOf j.leg (mktOf m) j.hdr).toNat ≤ (dexOf d).totalCapital.toNat :=
      capDeb_le_totalCapital_of_genesisInv (M := mktOf m) gb.gi en.hd hp hilt htar.1
    obtain ⟨h1, h2, h3, h4⟩ := gb.step_headroom en.hd hm (Nat.zero_le _) hDeb
    have h1' : (mktOf m).insurance.toNat + (capDebOf j.leg (mktOf m) j.hdr).toNat < 2 ^ 64 := by
      simpa only [Nat.add_zero] using h1
    have h2' : (dexOf d).totalInsurance.toNat + (capDebOf j.leg (mktOf m) j.hdr).toNat < 2 ^ 64 := by
      simpa only [Nat.add_zero] using h2
    have h3' : (mktOf m).realizedPool.toNat + (capDebOf j.leg (mktOf m) j.hdr).toNat < 2 ^ 64 := by
      simpa only [Nat.add_zero] using h3
    have h4' : (dexOf d).totalResidual.toNat + (capDebOf j.leg (mktOf m) j.hdr).toNat < 2 ^ 64 := by
      simpa only [Nat.add_zero] using h4
    have hsp : SPre (worldPr w) w.dexKey mk c d m j :=
      ⟨en, hdist, hp.1, hp.2.1.1, hp.2.1.2.1, hp.2.1.2.2, hp.2.2, hilt, hfirst, htar, hcls.1, hcls.2,
        Nat.le_trans (minU_le_right_nat' _ _) hPnl, Nat.le_trans (minU_le_right_nat' _ _) hLock,
        hDeb, h1', h2', h3', h4',
        ⟨hmf.1, hmf.2.1, hmf.2.2.1, hmf.2.2.2.1, hmf.2.2.2.2.1, hmf.2.2.2.2.2.1, hmf.2.2.2.2.2.2, hLock, hCap⟩⟩
    exact ⟨hsp, clearFitsAny_of_rawMarginFits hsp hOi hRaw hLegs hrmf⟩
  | bankrupt j bs sols tr =>
    dsimp only [OpenEntry.j] at hp hilt htar hCap
    have hCredEq := foldSolH_conserves_credit sols j.hdr hcls.hsol.1
    have hCredLe : j.hdr.capital.toNat + j.hdr.totalLockedMm.toNat ≤ (dexOf d).totalCapital.toNat :=
      credit_le_totalCapital_of_genesisInv gb.gi en.hd hp
    have hCap1 : (foldSolH j.acct j.hdr sols).capital.toNat +
        (foldSolH j.acct j.hdr sols).totalLockedMm.toNat < 2 ^ 64 := hCredEq ▸ hCap
    have hDebCap : ((foldSolH j.acct j.hdr sols).capital + j.leg.lockedMm).toNat ≤ (dexOf d).totalCapital.toNat := by
      have hlp := hcls.lockPost
      have hNoWrap : (foldSolH j.acct j.hdr sols).capital.toNat + j.leg.lockedMm.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_left hlp _) hCap1
      rw [u64_add_toNat hNoWrap]
      exact Nat.le_trans (Nat.add_le_add_left hlp _) (hCredEq.symm ▸ hCredLe)
    have hBufLe := bufCharge_le_totalBuffer_of_genesisInv (L := j.leg) (H := foldSolH j.acct j.hdr sols) gb.gi en.hd hm
    obtain ⟨h1, h2, h3, h4⟩ := gb.step_headroom en.hd hm hBufLe hDebCap
    have hmf1 := hcls.rmfPost.toMarginFits hOi
    exact ⟨en, hcls.ndTrail, hcls.ndRef, hp.1, hcls.hidx, hcls.hb, hcls.hsol, hp.2.1.1, hp.2.1.2.1, hp.2.1.2.2,
      hp.2.2, hilt, hfirst, htar, hcls.trLen, hcls.hTr, hcls.hSibPre, hcls.hBsCap, hcls.hSolFits,
      ⟨hcls.losing, hcls.bankrupt, hRaw, hLegs, hPnl, hcls.lockPost, hCap1, ⟨hcls.pnlLeLoss, hDebCap⟩, hBufLe,
        h1, h2, h3, h4, hmf1.1, hmf1.2.1, hmf1.2.2.1, hmf1.2.2.2.1,
        hmf1.2.2.2.2.1, hmf1.2.2.2.2.2.1, hmf1.2.2.2.2.2.2⟩⟩

#print axioms entry_not_in_auxKeys
#print axioms entry_to_fullPre_of_gb

end Percolator.Verify.TypedWindDownGenesisBookAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownGenesisBookAux."
