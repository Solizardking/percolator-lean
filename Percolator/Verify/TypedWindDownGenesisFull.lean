import Percolator.Verify.TypedWindDownGenesisBook

/-!
# General 4-Class Wind-Down Exit from Genesis with Flat Claimants (Issue #146 Items 1–3)

Provides `winddown_composed_exit_from_genesis_book` for ANY `STATUS_WINDDOWN` market reachable
from clean `InitDex` genesis across ALL 4 open-leg drain classes (`deadPostAdl`, `notLosing`,
`solventLoss`, `bankrupt`) PLUS arbitrary flat `posPnl > 0` claimants, with ZERO `es`,
`hBook`, `hExactPnl`, `BookHeadroom`, or `ResolveHeadroom` caller premises.
-/

namespace Percolator.Verify.TypedWindDownGenesisFull

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownZeroOiDrain TypedWindDownPlan
open TypedWindDownReachableAux TypedWindDownBookBase TypedWindDownBookStep TypedWindDownBookEntry
open TypedMarketBookBase TypedMarketBookTrace TypedMarketBookExtractAux TypedMarketBookExtract
open TypedWindDownGenesisBookAux TypedWindDownGenesisStep TypedWindDownGenesisBook
open Classical

private theorem resolveMarket_nonOut :
    IxOp.resolveMarket ≠ 7 ∧ IxOp.resolveMarket ≠ 9 ∧ IxOp.resolveMarket ≠ 12 ∧
    IxOp.resolveMarket ≠ 21 ∧ IxOp.resolveMarket ≠ 25 := by decide

private theorem claimResolved_nonOut :
    IxOp.claimResolved ≠ 7 ∧ IxOp.claimResolved ≠ 9 ∧ IxOp.claimResolved ≠ 12 ∧
    IxOp.claimResolved ≠ 21 ∧ IxOp.claimResolved ≠ 25 := by decide

/-- Sibling-market witness supply for any bankrupt open leg on `mk`, with disjointness of
    sibling markets across distinct bankrupt portfolios. -/
structure BankruptSupply (w : TypedWorld) (mk : Pubkey) (c : AccountDb) (m : ChainAcct) where
  bs : Pubkey → List Pb
  sols : Pubkey → List RefreshSol
  tr : Pubkey → List Pubkey
  valid : ∀ pk p, PortfolioAt w.progId w.dexKey c pk p → ∀ idx < 8,
    (legOf p idx).active ≠ 0 → (legOf p idx).market = mk → (legOf p idx).side ≠ SIDE_FLAT →
    kSideOf (legOf p idx) (mktOf m) < (legOf p idx).entryK →
    shortfallOf (legOf p idx) (mktOf m) (pflOf p) ≠ 0 →
    BankruptSibs w mk c m ⟨pk, p, UInt64.ofNat idx⟩ (bs pk) (sols pk) (tr pk)
  trailDisjoint : ∀ pk1 pk2 p1 p2,
    PortfolioAt w.progId w.dexKey c pk1 p1 → PortfolioAt w.progId w.dexKey c pk2 p2 →
    pk1 ≠ pk2 → ∀ k ∈ tr pk2, k ≠ pk1 ∧ k ∉ (bs pk1).map Pb.mkt ++ (sols pk1).map RefreshSol.mkt

private theorem classified_stepDisjoint {w : TypedWorld} {mk : Pubkey} {c : AccountDb} {m : ChainAcct}
    (sup : BankruptSupply w mk c m) (es : List OpenEntry)
    (hnd : (es.map (·.j.key)).Nodup)
    (hOk : ∀ e ∈ es, EntryOk w mk c m e ∧
      (e.auxKeys = [] ∨ e.auxKeys = (sup.bs e.j.key).map Pb.mkt ++ (sup.sols e.j.key).map RefreshSol.mkt) ∧
      (trailKeys e = [] ∨ trailKeys e = sup.tr e.j.key)) :
    es.Pairwise StepDisjoint := by
  induction es with
  | nil => exact List.Pairwise.nil
  | cons e rest ih =>
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have ⟨hOkE, hAuxE, _⟩ := hOk e (List.mem_cons_self ..)
    refine List.pairwise_cons.mpr ⟨fun e₂ he₂ => ?_,
      ih hnd' fun x hx => hOk x (List.mem_cons_of_mem _ hx)⟩
    have ⟨hOk2, _, hTr2⟩ := hOk e₂ (List.mem_cons_of_mem _ he₂)
    have hne : e₂.j.key ≠ e.j.key :=
      fun h => hnot (by simpa [h] using List.mem_map_of_mem (f := fun x => x.j.key) he₂)
    have hNotAux2 : e₂.j.key ∉ e.auxKeys := entry_not_in_auxKeys hOk2.1 hOkE
    refine ⟨hne, hNotAux2, fun k hk => ?_⟩
    rcases hTr2 with hNil | hTrEq
    · simp [hNil] at hk
    · rw [hTrEq] at hk
      have ⟨hNe1, hNotM⟩ := sup.trailDisjoint e.j.key e₂.j.key e.j.acct e₂.j.acct
        hOkE.1 hOk2.1 (Ne.symm hne) k hk
      refine ⟨hNe1, ?_⟩
      rcases hAuxE with hANil | hAEq
      · simp [hANil]
      · rw [hAEq]
        exact hNotM

/-- General 4-class genesis-to-exit wind-down theorem (covering `deadPostAdl`, `notLosing`,
    `solventLoss`, `bankrupt`, AND flat `posPnl > 0` winners): constructs the complete open + flat
    book directly from `CleanGenesis + InitDexStep + VaultScopedTrace` with ZERO `es`, `hBook`,
    `hExactPnl`, `BookHeadroom`, or `ResolveHeadroom` caller premises. -/
theorem winddown_composed_exit_from_genesis_book (w : TypedWorld) {c0 c1 cN : AccountDb}
    {signers : List Pubkey} {mintKey payer mk : Pubkey} {m : ChainAcct}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (initStep : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace)
    (hcdb : ChainDataBounded cN) (hm : MarketAt w.progId w.dexKey cN mk m)
    (hwd : (mktOf m).status = STATUS_WINDDOWN)
    (hAuth : (mktOf m).insuranceAuth ≠ Pubkey.zero ∧ (mktOf m).bufferAuth ≠ Pubkey.zero)
    (hRMF : ∀ pk p, PortfolioAt w.progId w.dexKey cN pk p → ∀ idx < 8,
      (legOf p idx).active ≠ 0 → (legOf p idx).market = mk → (legOf p idx).side ≠ SIDE_FLAT →
      RawMarginFits (legOf p idx) (mktOf m) (pflOf p))
    (sup : BankruptSupply w mk cN m) :
    ∃ (d : ChainAcct) (openJb flatJb : List Jb) (ds : List FullDrainStep)
      (c₂ : AccountDb) (d₂ m₂ : ChainAcct) (c₃ : AccountDb) (unpaid : List Jb)
      (c₄ : AccountDb) (d₄ m₄ : ChainAcct),
      cN.accts w.dexKey = some d ∧
      ExtractedBook w mk cN m openJb flatJb ∧
      OiLeRawMkt (mktOf m) ∧ RawOi (mktOf m) ∧
      FullDrainTrace (worldPr w) w.dexKey mk ds cN d m c₂ d₂ m₂ ∧
      (mktOf m₂).oiLong = 0 ∧ (mktOf m₂).oiShort = 0 ∧
      (mktOf m₂).rawBasisLong = 0 ∧ (mktOf m₂).rawBasisShort = 0 ∧ (mktOf m₂).activeLegs = 0 ∧
      (∀ j ∈ flatJb, c₂.accts j.key = some j.acct) ∧
      StpOp (worldPr w) IxOp.resolveMarket c₂ c₃ ∧
      (unpaid.map (·.leg.posPnl.toNat)).sum = (mktOf m₂).totalPosPnl.toNat ∧
      (unpaid.map (Jb.pay (resolvedM (mktOf m₂)))).sum ≤ (mktOf m₂).realizedPool.toNat ∧
      (unpaid.map (Jb.pay (resolvedM (mktOf m₂)))).sum ≤ (dexOf d₂).totalResidual.toNat ∧
      (∀ j ∈ flatJb, j ∈ unpaid) ∧
      StepsNOp (worldPr w) IxOp.claimResolved unpaid.length c₃ c₄ ∧
      (∀ j ∈ unpaid, ∃ f, c₄.accts j.key = some f ∧
        pflOf f = { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay (resolvedM (mktOf m₂))) }) ∧
      c₄.accts w.dexKey = some d₄ ∧ MarketAt w.progId w.dexKey c₄ mk m₄ ∧
      (mktOf m₄).totalPosPnl = 0 ∧ (mktOf m₄).realizedPool = 0 ∧
      ∃ tr' : w.AgaveTrace c1 c₄, VaultScopedTrace w tr' := by
  have gb := genesisBookInv_from_genesis w genesis initStep scope
  obtain ⟨d, hd, en⟩ := wdEnv_of_genesisInv gb.gi hcdb hm hwd
  have hOi := oiLeRaw_of_genesisInv gb.gi hm
  obtain ⟨openJb, flatJb, eb⟩ := extract_book_of_genesisBookInv gb hd hm
  let classify (j : Jb) : OpenEntry :=
    if j.leg.entryK ≤ kSideOf j.leg (mktOf m) then
      if (if j.leg.side = SIDE_LONG then (mktOf m).oiLong else (mktOf m).oiShort) = 0
      then .deadPostAdl j else .notLosing j
    else if shortfallOf j.leg (mktOf m) j.hdr = 0 then .solventLoss j
    else .bankrupt j (sup.bs j.key) (sup.sols j.key) (sup.tr j.key)
  let es := openJb.map classify
  have hJ : ∀ j, (classify j).j = j := fun j => by
    unfold classify
    by_cases h1 : j.leg.entryK ≤ kSideOf j.leg (mktOf m)
    · rw [ite_eq_left h1]
      by_cases h2 : (if j.leg.side = SIDE_LONG then (mktOf m).oiLong else (mktOf m).oiShort) = 0
      · rw [ite_eq_left h2]
        rfl
      · rw [ite_eq_right h2]
        rfl
    · rw [ite_eq_right h1]
      by_cases h3 : shortfallOf j.leg (mktOf m) j.hdr = 0
      · rw [ite_eq_left h3]
        rfl
      · rw [ite_eq_right h3]
        rfl
  have hMapJ : es.map (·.j.key) = openJb.map Jb.key := by
    rw [List.map_map]
    exact List.map_congr_left fun j _ => congrArg Jb.key (hJ j)
  have hndOpen : (es.map (·.j.key)).Nodup := by
    have hnd1 := List.nodup_cons.mp (hMapJ ▸ eb.distinct)
    have hnd2 := List.nodup_cons.mp hnd1.2
    exact (List.nodup_append.mp hnd2.2).1
  have hEntryFull : ∀ e ∈ es, EntryOk w mk cN m e ∧
      (e.auxKeys = [] ∨ e.auxKeys = (sup.bs e.j.key).map Pb.mkt ++ (sup.sols e.j.key).map RefreshSol.mkt) ∧
      (trailKeys e = [] ∨ trailKeys e = sup.tr e.j.key) := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    obtain ⟨hp, hilt, hfirst, hact, hmid, hmk, hnf, hpos⟩ := eb.openOk j hj
    have hrmf := hRMF j.key j.acct hp j.idx.toNat hilt hact hmk hnf
    unfold classify
    by_cases hNonL : j.leg.entryK ≤ kSideOf j.leg (mktOf m)
    · rw [ite_eq_left hNonL]
      by_cases hOi0 : (if j.leg.side = SIDE_LONG then (mktOf m).oiLong else (mktOf m).oiShort) = 0
      · rw [ite_eq_left hOi0]
        exact ⟨⟨hp, hilt, hfirst, ⟨hact, hmid, hmk, hnf, hpos⟩, hrmf, hNonL, hOi0⟩,
          Or.inl rfl, Or.inl rfl⟩
      · rw [ite_eq_right hOi0]
        exact ⟨⟨hp, hilt, hfirst, ⟨hact, hmid, hmk, hnf, hpos⟩, hrmf, hNonL⟩,
          Or.inl rfl, Or.inl rfl⟩
    · rw [ite_eq_right hNonL]
      have hLt : kSideOf j.leg (mktOf m) < j.leg.entryK := UInt64.lt_iff_toNat_lt.mpr (by
        have hNot : ¬ (j.leg.entryK.toNat ≤ (kSideOf j.leg (mktOf m)).toNat) :=
          fun h => hNonL (UInt64.le_iff_toNat_le.mpr h)
        omega)
      by_cases hSf0 : shortfallOf j.leg (mktOf m) j.hdr = 0
      · rw [ite_eq_left hSf0]
        exact ⟨⟨hp, hilt, hfirst, ⟨hact, hmid, hmk, hnf, hpos⟩, hrmf, hLt, hSf0⟩,
          Or.inl rfl, Or.inl rfl⟩
      · rw [ite_eq_right hSf0]
        have hSib := sup.valid j.key j.acct hp j.idx.toNat hilt hact hmk hnf hLt hSf0
        rw [UInt64.ofNat_toNat] at hSib
        exact ⟨⟨hp, hilt, hfirst, ⟨hact, hmid, hmk, hnf, hpos⟩, hrmf, hSib⟩,
          Or.inr rfl, Or.inr rfl⟩
  have hBook : GeneralizedWindDownBook w mk cN d m es flatJb := by
    refine ⟨hMapJ ▸ eb.distinct, classified_stepDisjoint sup es hndOpen hEntryFull, ?_, ?_, ?_, ?_,
      fun e he => (hEntryFull e he).1, eb.flatOk⟩
    · rw [eb.rawL, sumLong, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun j _ => by simp [hJ j])
    · rw [eb.rawS, sumShort, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun j _ => by simp [hJ j])
    · rw [eb.legs, List.length_map]
    · rw [← eb.pnl, sumPosPnl, List.map_map]
      have hEq : (openJb.map fun j => (classify j).j.leg.posPnl.toNat).sum =
          (openJb.map (·.leg.posPnl.toNat)).sum :=
        congrArg List.sum (List.map_congr_left fun j _ => by simp [hJ j])
      change (openJb.map fun j => (classify j).j.leg.posPnl.toNat).sum ≤ _
      rw [hEq]
      exact Nat.le_add_right ..
  obtain ⟨c₂, d₂, m₂, c₃, unpaid, c₄, d₄, m₄, dtr, ol, os, rl, rs, al, hFlat₂, res,
    hSum, hPP, hPR, hFlatIn, clms, hPaid, hd₄, hm₄, hTp0, hPool0, _⟩ :=
    winddown_composed_exit_of_generalized_book es flatJb gb en hBook hAuth
  obtain ⟨tr₁, sc₁⟩ := fullDrainTrace_extend_vaultScopedTrace w scope dtr
  obtain ⟨tr₂, sc₂⟩ := stpOp_extend_vaultScopedTrace w resolveMarket_nonOut sc₁ res
  obtain ⟨tr₃, sc₃⟩ := stepsNOp_extend_vaultScopedTrace w claimResolved_nonOut sc₂ clms
  exact ⟨d, openJb, flatJb, es.map OpenEntry.toStep, c₂, d₂, m₂, c₃, unpaid, c₄, d₄, m₄, hd, eb,
    hOi, hOi.toRawOi, dtr, ol, os, rl, rs, al, hFlat₂, res, hSum, hPP, hPR, hFlatIn, clms,
    hPaid, hd₄, hm₄, hTp0, hPool0, tr₃, sc₃⟩

#print axioms winddown_composed_exit_from_genesis_book

end Percolator.Verify.TypedWindDownGenesisFull

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownGenesisFull."
