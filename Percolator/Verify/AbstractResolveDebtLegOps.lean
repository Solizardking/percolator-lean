import Percolator.Verify.AbstractResolveDebtSettle
import LeanSVM.Verify.Hygiene
/-!
# Portfolio Leg-List Permutations & Slot-Level Debt Transport (Issue #158)
Provides `svmPflLegs`, exact list-permutation splits for single-slot and
1- or 2-portfolio updates over `progMarketLegs`, flat/zero-raw leg invariance
of `sideRaw`/`unreal`, and `MktDebtOk` preservation under settled position
updates (`mktDebtOk_positions_step`).
-/
namespace Percolator.Verify.AbstractResolveDebtLegOps
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt AbstractResolveDebtBase
open AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame Classical
/-- Active legs of portfolio pointer `p` in `SvmState` referencing market `mk`. -/
def svmPflLegs (mk : Pubkey) (s : SvmState) (p : Ptr) : List Leg :=
  ((List.range MAX_LEGS.toNat).map fun j => Leg.read s (legPtrAt p (UInt64.ofNat j))).filter
    (fun l => l.active != 0 && l.market == mk)
/-- `svmPflLegs` agrees with `pflLegsFor` when each slot reads from the account bytes. -/
theorem svmPflLegs_eq_pflLegsFor {mk : Pubkey} {s : SvmState} {p : Ptr} {a : ChainAcct}
    (hRd : ∀ j < MAX_LEGS.toNat, Leg.read s (legPtrAt p (UInt64.ofNat j)) = legOf a j) :
    svmPflLegs mk s p = pflLegsFor mk a := by
  unfold svmPflLegs pflLegsFor
  exact congrArg (List.filter _) (List.map_congr_left fun j hj => hRd j (List.mem_range.mp hj))
/-- `sideRaw` is unchanged by prepending a flat or zero-rawBasis leg. -/
theorem sideRaw_cons_zero (sd : UInt8) (l : Leg) (ls : List Leg)
    (hz : l.side = SIDE_FLAT ∨ l.rawBasis = 0) (hsd : sd = SIDE_LONG ∨ sd = SIDE_SHORT) :
    sideRaw sd (l :: ls) = sideRaw sd ls := by
  unfold sideRaw PureChainInvariants.sumBy
  simp only [List.filter_cons]
  split
  · rename_i hEq
    have hs := beq_iff_eq.mp hEq
    rcases hz with hf | hr
    · rw [hf] at hs
      rcases hsd with hL | hS
      · exact absurd (hs.trans hL) (by decide)
      · exact absurd (hs.trans hS) (by decide)
    · simp [hr]
  · rfl
/-- `sideUnreal` is unchanged by prepending a flat or zero-rawBasis leg. -/
theorem sideUnreal_cons_zero (sd : UInt8) (k : Nat) (l : Leg) (ls : List Leg)
    (hz : l.side = SIDE_FLAT ∨ l.rawBasis = 0) (hsd : sd = SIDE_LONG ∨ sd = SIDE_SHORT) :
    sideUnreal sd k (l :: ls) = sideUnreal sd k ls := by
  unfold sideUnreal
  simp only [List.filter_cons]
  split
  · rename_i hEq
    have hs := beq_iff_eq.mp hEq
    rcases hz with hf | hr
    · rw [hf] at hs
      rcases hsd with hL | hS
      · exact absurd (hs.trans hL) (by decide)
      · exact absurd (hs.trans hS) (by decide)
    · simp [legUnreal, hr]
  · rfl
/-- A list of legs each settled (or flat/zero-raw) has zero unrealized PnL on both sides. -/
def LegsSettled (m : Market) (ls : List Leg) : Prop :=
  ∀ l ∈ ls, l.side = SIDE_FLAT ∨ l.rawBasis = 0 ∨
    l.entryK.toNat = TypedChainComposition.kSideOf m l.side
theorem legsSettled_unreal_zero {m : Market} {ls : List Leg} (h : LegsSettled m ls) :
    unrealLong m ls = 0 ∧ unrealShort m ls = 0 := by
  have go (sd : UInt8) (k : Nat) : ∀ xs : List Leg,
      (∀ l ∈ xs, l.side = sd → l.rawBasis = 0 ∨ l.entryK.toNat = k) →
      sideUnreal sd k xs = 0 := by
    intro xs
    induction xs with
    | nil =>
      intro _
      rfl
    | cons l rest ih =>
      intro hk
      unfold sideUnreal
      simp only [List.filter_cons]
      split
      · rename_i hEq
        have hs := beq_iff_eq.mp hEq
        have h0 : legUnreal k l = 0 := by
          rcases hk l List.mem_cons_self hs with hr | he
          · simp [legUnreal, hr]
          · simp [legUnreal, he]
        simp only [List.map_cons, List.sum_cons, h0, Int.zero_add]
        exact ih fun x hx => hk x (List.mem_cons_of_mem _ hx)
      · exact ih fun x hx => hk x (List.mem_cons_of_mem _ hx)
  refine ⟨go SIDE_LONG m.kLong.toNat ls ?_, go SIDE_SHORT m.kShort.toNat ls ?_⟩
  · intro l hl hs
    rcases h l hl with hf | hr | he
    · exact absurd (hs.symm.trans hf) (by decide)
    · exact Or.inl hr
    · exact Or.inr (by simpa [TypedChainComposition.kSideOf, hs] using he)
  · intro l hl hs
    rcases h l hl with hf | hr | he
    · exact absurd (hs.symm.trans hf) (by decide)
    · exact Or.inl hr
    · exact Or.inr (by
        simpa [TypedChainComposition.kSideOf, hs, show (SIDE_SHORT == SIDE_LONG) = false from rfl] using he)
/-- `MktDebtOk` is preserved whenever marks and `poolNet` are unchanged and replaced legs are settled. -/
theorem mktDebtOk_positions_step {m n : Market} {old fresh rest : List Leg} {u : Nat}
    (ok : MktDebtOk m (old ++ rest) u)
    (hKL : n.kLong = m.kLong) (hKS : n.kShort = m.kShort)
    (hNet : poolNet n = poolNet m) (hPm : PotMutex n) (hRes : ResolvedOk n)
    (hAct : n.status = STATUS_ACTIVE → n.oiLong = n.oiShort)
    (hOiL : n.oiLong.toNat ≤ n.rawBasisLong.toNat)
    (hOiS : n.oiShort.toNat ≤ n.rawBasisShort.toNat)
    (hRawL : n.rawBasisLong.toNat = sideRaw SIDE_LONG (fresh ++ rest))
    (hRawS : n.rawBasisShort.toNat = sideRaw SIDE_SHORT (fresh ++ rest))
    (hOld : LegsSettled m old) (hFresh : LegsSettled n fresh) :
    MktDebtOk n (fresh ++ rest) u := by
  have h1 := frontedDebtInv_iff.mp ok.1
  have hZ1 := legsSettled_unreal_zero hOld
  have hZ2 := legsSettled_unreal_zero hFresh
  have hDebt : FrontedDebtInv n (fresh ++ rest) u := by
    rw [frontedDebtInv_iff]
    unfold debtPotential unrealLong unrealShort at h1 ⊢
    rw [sideUnreal_append, sideUnreal_append] at h1 ⊢
    rw [hKL, hKS, hNet]
    have uL1 : sideUnreal SIDE_LONG m.kLong.toNat old = 0 := hZ1.1
    have uS1 : sideUnreal SIDE_SHORT m.kShort.toNat old = 0 := hZ1.2
    have uL2 : sideUnreal SIDE_LONG m.kLong.toNat fresh = 0 := by simpa [unrealLong, hKL] using hZ2.1
    have uS2 : sideUnreal SIDE_SHORT m.kShort.toNat fresh = 0 := by simpa [unrealShort, hKS] using hZ2.2
    omega
  exact ⟨hDebt, hPm, hRes, hAct, hOiL, hOiS, hRawL, hRawS⟩
/-- Splitting a list of 8 leg indices around a single index `i < 8`. -/
def otherSlots (i : Nat) : List Nat :=
  (List.range MAX_LEGS.toNat).filter (fun j => j != i)
theorem range8_perm_cons_otherSlots {i : Nat} (hi : i < MAX_LEGS.toNat) :
    (List.range MAX_LEGS.toNat).Perm (i :: otherSlots i) := by
  have hNd : (List.range MAX_LEGS.toNat).Nodup := List.nodup_range
  have hMem : i ∈ List.range MAX_LEGS.toNat := List.mem_range.mpr hi
  have hNd' : (i :: otherSlots i).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, hNd.filter _⟩
    intro hIn
    have hF := (List.mem_filter.mp hIn).2
    simp at hF
  refine (List.perm_ext_iff_of_nodup hNd hNd').mpr fun x => ?_
  simp only [otherSlots, List.mem_cons, List.mem_filter, bne_iff_ne]
  by_cases hxi : x = i
  · subst hxi
    simp [hMem]
  · simp [hxi]
/-- Split `svmPflLegs` into slot `i` (if active & matching `mk`) plus all other 7 slots. -/
def svmOtherLegs (mk : Pubkey) (s : SvmState) (p : Ptr) (i : Nat) : List Leg :=
  ((otherSlots i).map fun j => Leg.read s (legPtrAt p (UInt64.ofNat j))).filter
    (fun l => l.active != 0 && l.market == mk)
def optSlotLeg (mk : Pubkey) (l : Leg) : List Leg :=
  if l.active != 0 && l.market == mk then [l] else []
theorem svmPflLegs_perm_split {mk : Pubkey} {s : SvmState} {p : Ptr} {i : Nat} (hi : i < 8) :
    (svmPflLegs mk s p).Perm
      (optSlotLeg mk (Leg.read s (legPtrAt p (UInt64.ofNat i))) ++ svmOtherLegs mk s p i) := by
  have hP := ((range8_perm_cons_otherSlots hi).map
    (fun j => Leg.read s (legPtrAt p (UInt64.ofNat j)))).filter (fun l => l.active != 0 && l.market == mk)
  unfold svmPflLegs svmOtherLegs optSlotLeg
  simp only [List.map_cons, List.filter_cons] at hP
  split at hP
  · rename_i hT
    simpa only [hT, ↓reduceIte, List.singleton_append] using hP
  · rename_i hF
    simpa only [hF, Bool.false_eq_true, ↓reduceIte, List.nil_append] using hP
theorem svmOtherLegs_eq {mk : Pubkey} {s t : SvmState} {p : Ptr} {i : UInt64} (_hi : i.toNat < 8)
    (hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    svmOtherLegs mk t p i.toNat = svmOtherLegs mk s p i.toNat := by
  unfold svmOtherLegs
  apply congrArg (List.filter _)
  apply List.map_congr_left
  intro j hj
  obtain ⟨hR, hNe⟩ := List.mem_filter.mp hj
  have hj8 : j < 8 := List.mem_range.mp hR
  have hJNe : UInt64.ofNat j ≠ i := by
    intro hEq
    have hN : (UInt64.ofNat j).toNat = i.toNat := congrArg UInt64.toNat hEq
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hN
    exact (bne_iff_ne.mp hNe) hN
  have hJ8 : (UInt64.ofNat j).toNat < 8 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hj8
  exact hOther (UInt64.ofNat j) hJ8 hJNe
private theorem perm_flatMap {α β : Type} (f : α → List β) {xs ys : List α} (h : xs.Perm ys) :
    (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact ih.append_left (f x)
  | swap x y zs =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact (List.perm_append_comm.append_right (zs.flatMap f))
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
/-- Split `progMarketLegs` around 1 portfolio key `pk ∈ pKeys`. -/
noncomputable def progOtherLegs1 (pid mk : Pubkey) (c : AccountDb) (pKeys : List Pubkey)
    (pk : Pubkey) : List Leg :=
  (pKeys.filter fun q => q != pk).flatMap fun q =>
    match c.accts q with
    | none => []
    | some p => if IsPflAcct pid p then pflLegsFor mk p else []
theorem progMarketLegs_perm_split1 {pid mk pk : Pubkey} {c : AccountDb} {pKeys : List Pubkey}
    {p : ChainAcct} (hNd : pKeys.Nodup) (hMem : pk ∈ pKeys)
    (hGet : c.accts pk = some p) (hPfl : IsPflAcct pid p) :
    (progMarketLegs pid mk c pKeys).Perm (pflLegsFor mk p ++ progOtherLegs1 pid mk c pKeys pk) := by
  have hNd' : (pk :: pKeys.filter fun q => q != pk).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, hNd.filter _⟩
    intro hIn
    simp at hIn
  have hP : pKeys.Perm (pk :: pKeys.filter fun q => q != pk) := by
    refine (List.perm_ext_iff_of_nodup hNd hNd').mpr fun x => ?_
    simp only [List.mem_cons, List.mem_filter, bne_iff_ne]
    by_cases hxq : x = pk
    · subst hxq
      simp [hMem]
    · simp [hxq]
  have hF := perm_flatMap (fun q => match c.accts q with
    | none => []
    | some a => if IsPflAcct pid a then pflLegsFor mk a else []) hP
  simp only [List.flatMap_cons, hGet, ite_eq_left hPfl] at hF
  exact hF
/-- Split `progMarketLegs` around 2 distinct portfolio keys `pk1 ≠ pk2` in `pKeys`. -/
noncomputable def progOtherLegs2 (pid mk : Pubkey) (c : AccountDb) (pKeys : List Pubkey)
    (pk1 pk2 : Pubkey) : List Leg :=
  (pKeys.filter fun q => q != pk1 && q != pk2).flatMap fun q =>
    match c.accts q with
    | none => []
    | some p => if IsPflAcct pid p then pflLegsFor mk p else []
theorem progMarketLegs_perm_split2 {pid mk pk1 pk2 : Pubkey} {c : AccountDb} {pKeys : List Pubkey}
    {p1 p2 : ChainAcct} (hNd : pKeys.Nodup) (hNe : pk1 ≠ pk2)
    (hMem1 : pk1 ∈ pKeys) (hMem2 : pk2 ∈ pKeys)
    (hGet1 : c.accts pk1 = some p1) (hPfl1 : IsPflAcct pid p1)
    (hGet2 : c.accts pk2 = some p2) (hPfl2 : IsPflAcct pid p2) :
    (progMarketLegs pid mk c pKeys).Perm
      (pflLegsFor mk p1 ++ pflLegsFor mk p2 ++ progOtherLegs2 pid mk c pKeys pk1 pk2) := by
  have hNd' : (pk1 :: pk2 :: pKeys.filter fun q => q != pk1 && q != pk2).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hNd.filter _⟩⟩
    · intro hIn
      rcases List.mem_cons.mp hIn with h12 | hF
      · exact hNe h12
      · simp at hF
    · intro hIn
      simp at hIn
  have hP : pKeys.Perm (pk1 :: pk2 :: pKeys.filter fun q => q != pk1 && q != pk2) := by
    refine (List.perm_ext_iff_of_nodup hNd hNd').mpr fun x => ?_
    simp only [List.mem_cons, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
    by_cases h1 : x = pk1
    · subst h1
      simp [hMem1]
    · by_cases h2 : x = pk2
      · subst h2
        simp [hMem2]
      · simp [h1, h2]
  have hF := perm_flatMap (fun q => match c.accts q with
    | none => []
    | some a => if IsPflAcct pid a then pflLegsFor mk a else []) hP
  simp only [List.flatMap_cons, hGet1, hGet2, ite_eq_left hPfl1, ite_eq_left hPfl2, ← List.append_assoc] at hF
  exact hF
/-- `progMarketLegs` is identical if every key in `pKeys` preserves its portfolio legs. -/
theorem progMarketLegs_eq_of_pointwise {pid mk : Pubkey} {c c' : AccountDb} {pKeys : List Pubkey}
    (hEq : ∀ q ∈ pKeys,
      (match c'.accts q with | none => [] | some p => if IsPflAcct pid p then pflLegsFor mk p else []) =
      (match c.accts q with | none => [] | some p => if IsPflAcct pid p then pflLegsFor mk p else [])) :
    progMarketLegs pid mk c' pKeys = progMarketLegs pid mk c pKeys := by
  unfold progMarketLegs
  revert hEq
  induction pKeys with
  | nil =>
    intro _
    rfl
  | cons q qs ih =>
    intro hEq
    simp only [List.flatMap_cons]
    have h1 := hEq q List.mem_cons_self
    have h2 := ih fun x hx => hEq x (List.mem_cons_of_mem _ hx)
    exact congr (congrArg List.append h1) h2
#print axioms mktDebtOk_positions_step
#print axioms svmPflLegs_perm_split
#print axioms progMarketLegs_perm_split1
#print axioms progMarketLegs_perm_split2
end Percolator.Verify.AbstractResolveDebtLegOps
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtLegOps."
