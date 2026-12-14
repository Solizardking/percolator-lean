import Percolator.Verify.TypedMarketBookTrace

/-!
# Book Extraction Definitions & List Lemmas (Issue #146)

Core definitions (`findActiveSlotOnMkt`, `extractJb`, `ExtractedBook`) and pure list-sum /
partition lemmas backing `TypedMarketBookExtract`.
-/

namespace Percolator.Verify.TypedMarketBookExtractAux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedWindDownComplete TypedMarketBookBase TypedMarketBookTrace Classical

/-- Predicate checking if slot `j` in portfolio `p` is an active leg on market `mk`. -/
def slotMatchesMkt (mk : Pubkey) (p : ChainAcct) (j : Nat) : Bool :=
  ((legOf p j).active != 0) && ((legOf p j).market == mk)

theorem slotMatchesMkt_iff {mk : Pubkey} {p : ChainAcct} {j : Nat} :
    slotMatchesMkt mk p j = true ↔ (legOf p j).active ≠ 0 ∧ (legOf p j).market = mk := by
  simp [slotMatchesMkt]

/-- Finds the active leg slot (if any) targeting market `mk` in portfolio `p`. -/
def findActiveSlotOnMkt (mk : Pubkey) (p : ChainAcct) : Option Nat :=
  (List.range 8).find? (slotMatchesMkt mk p)

/-- Extracts the `Jb` record for portfolio `pk` on market `mk` if `pk` is live and holds an active leg on `mk`. -/
noncomputable def extractJb (prog dex mk : Pubkey) (c : AccountDb) (pk : Pubkey) : Option Jb :=
  match c.accts pk with
  | none => none
  | some p =>
    if IsPflAcct prog p ∧ (pflOf p).dex = dex then
      match findActiveSlotOnMkt mk p with
      | none => none
      | some idx => some ⟨pk, p, UInt64.ofNat idx⟩
    else none

/-- Open-leg + flat-claimant book extracted directly from `MarketBookInv` on market `mk`. -/
structure ExtractedBook (w : TypedWorld) (mk : Pubkey) (c : AccountDb) (m : ChainAcct)
    (openJb flatJb : List Jb) : Prop where
  distinct : (w.dexKey :: mk :: (openJb.map Jb.key ++ flatJb.map Jb.key)).Nodup
  rawL : (mktOf m).rawBasisLong.toNat =
    (openJb.map fun j => if j.leg.side = SIDE_LONG then j.leg.rawBasis.toNat else 0).sum
  rawS : (mktOf m).rawBasisShort.toNat =
    (openJb.map fun j => if j.leg.side = SIDE_LONG then 0 else j.leg.rawBasis.toNat).sum
  legs : (mktOf m).activeLegs.toNat = openJb.length
  pnl : (openJb.map (·.leg.posPnl.toNat)).sum + (flatJb.map (·.leg.posPnl.toNat)).sum =
    (mktOf m).totalPosPnl.toNat
  openOk : ∀ j ∈ openJb,
    PortfolioAt w.progId w.dexKey c j.key j.acct ∧ j.idx.toNat < 8 ∧
    (∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
      (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ (mktOf m).marketId) ∧
    (j.leg.active ≠ 0 ∧ j.leg.marketId = (mktOf m).marketId ∧ j.leg.market = mk ∧
      j.leg.side ≠ SIDE_FLAT ∧ 0 < j.leg.rawBasis.toNat)
  flatOk : ∀ j ∈ flatJb,
    PortfolioAt w.progId w.dexKey c j.key j.acct ∧ j.idx.toNat < 8 ∧
    (∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
      (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ (mktOf m).marketId) ∧
    (j.leg.active ≠ 0 ∧ j.leg.marketId = (mktOf m).marketId ∧ j.leg.market = mk ∧
      j.leg.side = SIDE_FLAT ∧ j.leg.rawBasis = 0 ∧ j.leg.lockedMm = 0 ∧ 0 < j.leg.posPnl.toNat)
  complete : ∀ pk p, PortfolioAt w.progId w.dexKey c pk p → ∀ idx < 8,
    (legOf p idx).active ≠ 0 → (legOf p idx).market = mk →
    (⟨pk, p, UInt64.ofNat idx⟩ : Jb) ∈ openJb ∨ (⟨pk, p, UInt64.ofNat idx⟩ : Jb) ∈ flatJb

theorem list_sum_zero_all {α : Type} (xs : List α) (f : α → Nat)
    (hz : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, hz x (List.mem_cons_self ..), Nat.zero_add]
    exact ih fun y hy => hz y (List.mem_cons_of_mem _ hy)

theorem list_sum_single {α : Type} [DecidableEq α] (xs : List α) (hnd : xs.Nodup)
    (a : α) (ha : a ∈ xs) (f : α → Nat) (hz : ∀ x ∈ xs, x ≠ a → f x = 0) :
    (xs.map f).sum = f a := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · have h0 := list_sum_zero_all xs f fun z hz' => hz z (List.mem_cons_of_mem _ hz') fun he => hnd'.1 (he ▸ hz')
      rw [h0, Nat.add_zero]
    · have hfx : f x = 0 := hz x (List.mem_cons_self ..) fun he => hnd'.1 (he ▸ ha')
      rw [hfx, Nat.zero_add, ih hnd'.2 ha' fun y hy hne => hz y (List.mem_cons_of_mem _ hy) hne]

theorem ofNat_u64_toNat_lt8 {idx : Nat} (h : idx < 8) : (UInt64.ofNat idx).toNat = idx := by
  rw [show (UInt64.ofNat idx).toNat = idx % 2 ^ 64 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

theorem filter_partition_sum {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    ((xs.filter p).map f).sum + ((xs.filter fun a => !p a).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.map_cons, List.sum_cons]
      omega
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.map_cons, List.sum_cons]
      omega

theorem filter_sum_eq_ite {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    ((xs.filter p).map f).sum = (xs.map fun a => if p a then f a else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
        Nat.zero_add, ih]
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.sum_cons, ih]

theorem filter_length_eq_sum {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = (xs.map fun a => if p a then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
        Nat.zero_add, ih]
    · simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons, List.map_cons, List.sum_cons, ih]
      omega

theorem filterMap_sum_eq {α β : Type} (xs : List α) (g : α → Option β) (f : β → Nat)
    (h : α → Nat) (heq : ∀ a ∈ xs, match g a with | none => h a = 0 | some b => h a = f b) :
    sumListMap h xs = ((xs.filterMap g).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := heq x (List.mem_cons_self ..)
    have hrest := ih fun a ha => heq a (List.mem_cons_of_mem _ ha)
    cases hg : g x with
    | none =>
      rw [hg] at hx
      simp only [sumListMap, List.filterMap_cons, hg, hx, Nat.zero_add]
      exact hrest
    | some b =>
      rw [hg] at hx
      simp only [sumListMap, List.filterMap_cons, hg, List.map_cons, List.sum_cons, hx, hrest]

theorem filterMap_map_sublist {α β : Type} (xs : List α) (g : α → Option β) (key : β → α)
    (hkey : ∀ a b, g a = some b → key b = a) : ((xs.filterMap g).map key).Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
    cases hg : g x with
    | none =>
      simp only [List.filterMap_cons, hg]
      exact List.Sublist.cons x ih
    | some b =>
      simp only [List.filterMap_cons, hg, List.map_cons, hkey x b hg]
      exact List.Sublist.cons_cons x ih

private theorem nodup_map_inj {α β : Type} {xs : List α} {key : α → β} {a1 a2 : α}
    (hnd : (xs.map key).Nodup) (hm1 : a1 ∈ xs) (hm2 : a2 ∈ xs) (hEq : key a1 = key a2) : a1 = a2 := by
  induction xs with
  | nil => cases hm1
  | cons x xs ih =>
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hm1 with rfl | hm1'
    · rcases List.mem_cons.mp hm2 with rfl | hm2'
      · rfl
      · exact absurd (hEq ▸ List.mem_map_of_mem hm2') hnot
    · rcases List.mem_cons.mp hm2 with rfl | hm2'
      · exact absurd (hEq.symm ▸ List.mem_map_of_mem hm1') hnot
      · exact ih hnd' hm1' hm2'

theorem partition_keys_nodup {α β : Type} (xs : List α) (p : α → Bool) (key : α → β)
    (hnd : (xs.map key).Nodup) :
    (((xs.filter p).map key) ++ ((xs.filter fun a => !p a).map key)).Nodup := by
  have h1 : ((xs.filter p).map key).Nodup := hnd.sublist (List.filter_sublist.map key)
  have h2 : ((xs.filter fun a => !p a).map key).Nodup := hnd.sublist (List.filter_sublist.map key)
  refine List.nodup_append.mpr ⟨h1, h2, fun b1 hb1 b2 hb2 hEqB => ?_⟩
  subst hEqB
  obtain ⟨a1, ha1, rfl⟩ := List.mem_map.mp hb1
  obtain ⟨a2, ha2, hEq⟩ := List.mem_map.mp hb2
  have ⟨hm1, hp1⟩ := List.mem_filter.mp ha1
  have ⟨hm2, hp2⟩ := List.mem_filter.mp ha2
  have hEqA : a1 = a2 := nodup_map_inj hnd hm1 hm2 hEq.symm
  subst hEqA
  simp [hp1] at hp2

theorem extract_slot_unique {p : ChainAcct} {mk : Pubkey} {mid : UInt64} {idx : Nat}
    (hdm : PflDistinctMids p)
    (hbi : ∀ j < 8, (legOf p j).active ≠ 0 → ((legOf p j).market = mk ↔ (legOf p j).marketId = mid))
    (hFind : findActiveSlotOnMkt mk p = some idx) :
    idx < 8 ∧ (legOf p idx).active ≠ 0 ∧ (legOf p idx).market = mk ∧ (legOf p idx).marketId = mid ∧
    (∀ j < 8, j ≠ idx → (legOf p j).active = 0 ∨ (legOf p j).marketId ≠ mid) ∧
    (∀ j < 8, j ≠ idx → ¬ ((legOf p j).active ≠ 0 ∧ (legOf p j).market = mk)) := by
  have hFind' : (List.range 8).find? (slotMatchesMkt mk p) = some idx := hFind
  have hMem : idx ∈ List.range 8 := List.mem_of_find?_eq_some hFind'
  have hPred : (legOf p idx).active ≠ 0 ∧ (legOf p idx).market = mk :=
    slotMatchesMkt_iff.mp (List.find?_some hFind')
  have hi : idx < 8 := List.mem_range.mp hMem
  have hMid : (legOf p idx).marketId = mid := (hbi idx hi hPred.1).mp hPred.2
  have hOtherMid : ∀ j < 8, j ≠ idx → (legOf p j).active = 0 ∨ (legOf p j).marketId ≠ mid := by
    intro j hj hne
    by_cases ha : (legOf p j).active = 0
    · exact Or.inl ha
    · exact Or.inr fun he => hne (hdm j idx hj hi ha hPred.1 (he.trans hMid.symm))
  refine ⟨hi, hPred.1, hPred.2, hMid, hOtherMid, fun j hj hne ⟨ha, hmk⟩ => ?_⟩
  rcases hOtherMid j hj hne with h0 | hneM
  · exact ha h0
  · exact hneM ((hbi j hj ha).mp hmk)

#print axioms partition_keys_nodup
#print axioms extract_slot_unique

end Percolator.Verify.TypedMarketBookExtractAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookExtractAux."
