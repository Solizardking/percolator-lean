import Percolator.Verify.TypedMarketBookTransport3
import Percolator.Verify.TypedMarketBookKernels1

/-! Shared two-portfolio in-memory book relation `TwoPflBookRel` for Ops 11, 12, and 23. -/

namespace Percolator.Verify.TypedMarketBookTwoPfl

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels TypedChainComposition TypedChainSums
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookTransport3 TypedMarketBookKernels1

def svmSlotSum (f : Leg → Nat) (s : SvmState) (p : Ptr) : Nat :=
  f (Leg.read s (legPtrAt p 0)) + f (Leg.read s (legPtrAt p 1)) +
  f (Leg.read s (legPtrAt p 2)) + f (Leg.read s (legPtrAt p 3)) +
  f (Leg.read s (legPtrAt p 4)) + f (Leg.read s (legPtrAt p 5)) +
  f (Leg.read s (legPtrAt p 6)) + f (Leg.read s (legPtrAt p 7))

abbrev svmPflLong (s : SvmState) (p : Ptr) (mk : Pubkey) : Nat := svmSlotSum (slotLong mk) s p
abbrev svmPflShort (s : SvmState) (p : Ptr) (mk : Pubkey) : Nat := svmSlotSum (slotShort mk) s p
abbrev svmPflActive (s : SvmState) (p : Ptr) (mk : Pubkey) : Nat := svmSlotSum (slotActive mk) s p
abbrev svmPflPosPnl (s : SvmState) (p : Ptr) (mk : Pubkey) : Nat := svmSlotSum (slotPosPnl mk) s p

private theorem svmSlotSum_congr {f : Leg → Nat} {s t : SvmState} {p : Ptr}
    (h : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    svmSlotSum f t p = svmSlotSum f s p := by
  unfold svmSlotSum
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem svmPfl_eq_of_legs {s t : SvmState} {p : Ptr} {mk : Pubkey}
    (h : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    svmPflLong t p mk = svmPflLong s p mk ∧ svmPflShort t p mk = svmPflShort s p mk ∧
    svmPflActive t p mk = svmPflActive s p mk ∧ svmPflPosPnl t p mk = svmPflPosPnl s p mk :=
  ⟨svmSlotSum_congr h, svmSlotSum_congr h, svmSlotSum_congr h, svmSlotSum_congr h⟩

private theorem svmSlotSum_eq_acct {f : Leg → Nat} {s : SvmState} {p : Ptr} {a : ChainAcct}
    (h : ∀ j < 8, legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    pflSlotSum f a = svmSlotSum f s p := by
  simp only [pflSlotSum, svmSlotSum, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  rfl

theorem svmPfl_eq_acct {s : SvmState} {p : Ptr} {mk : Pubkey} {a : ChainAcct}
    (h : ∀ j < 8, legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    pflMktLong mk a = svmPflLong s p mk ∧ pflMktShort mk a = svmPflShort s p mk ∧
    pflMktActive mk a = svmPflActive s p mk ∧ pflMktPosPnl mk a = svmPflPosPnl s p mk :=
  ⟨svmSlotSum_eq_acct h, svmSlotSum_eq_acct h, svmSlotSum_eq_acct h, svmSlotSum_eq_acct h⟩

private theorem svmSlotSum_single_slot {f : Leg → Nat} {s t : SvmState} {p i : Ptr} (hi : i.toNat < 8)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    svmSlotSum f t p + f (Leg.read s (legPtrAt p i)) = svmSlotSum f s p + f (Leg.read t (legPtrAt p i)) := by
  have hOf (k : UInt64) (hk : k.toNat < 8) (hne : i.toNat ≠ k.toNat) :
      Leg.read t (legPtrAt p k) = Leg.read s (legPtrAt p k) :=
    hOth k hk (fun he => hne (congrArg UInt64.toNat he).symm)
  have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    have : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨
        i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 ∨ i.toNat = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h
    all_goals exact (by first | exact Or.inl (UInt64.toNat_inj.mp h) |
      exact Or.inr (Or.inl (UInt64.toNat_inj.mp h)) |
      exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))) |
      exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))) |
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))) |
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))) |
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))))) |
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h))))))))
  unfold svmSlotSum
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try rw [hOf 0 (by decide) (by decide)]
    try rw [hOf 1 (by decide) (by decide)]
    try rw [hOf 2 (by decide) (by decide)]
    try rw [hOf 3 (by decide) (by decide)]
    try rw [hOf 4 (by decide) (by decide)]
    try rw [hOf 5 (by decide) (by decide)]
    try rw [hOf 6 (by decide) (by decide)]
    try rw [hOf 7 (by decide) (by decide)]
    omega

theorem svmPfl_single_slot {s t : SvmState} {p i : Ptr} {mk : Pubkey} (hi : i.toNat < 8)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    svmPflLong t p mk + slotLong mk (Leg.read s (legPtrAt p i)) =
      svmPflLong s p mk + slotLong mk (Leg.read t (legPtrAt p i)) ∧
    svmPflShort t p mk + slotShort mk (Leg.read s (legPtrAt p i)) =
      svmPflShort s p mk + slotShort mk (Leg.read t (legPtrAt p i)) ∧
    svmPflActive t p mk + slotActive mk (Leg.read s (legPtrAt p i)) =
      svmPflActive s p mk + slotActive mk (Leg.read t (legPtrAt p i)) ∧
    svmPflPosPnl t p mk + slotPosPnl mk (Leg.read s (legPtrAt p i)) =
      svmPflPosPnl s p mk + slotPosPnl mk (Leg.read t (legPtrAt p i)) :=
  ⟨svmSlotSum_single_slot hi hOth, svmSlotSum_single_slot hi hOth,
   svmSlotSum_single_slot hi hOth, svmSlotSum_single_slot hi hOth⟩

/-- In-memory portfolio leg well-formedness + distinct active marketIds. -/
def SvmPflWf (s : SvmState) (p : Ptr) : Prop :=
  (∀ j : UInt64, j.toNat < 8 → LegWf (Leg.read s (legPtrAt p j))) ∧
  (∀ i j : UInt64, i.toNat < 8 → j.toNat < 8 →
    (Leg.read s (legPtrAt p i)).active ≠ 0 → (Leg.read s (legPtrAt p j)).active ≠ 0 →
    (Leg.read s (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p j)).marketId → i = j)

theorem svmPflWf_of_acct {s : SvmState} {p : Ptr} {a : ChainAcct}
    (h : ∀ j < 8, legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j)))
    (hwf : ∀ j < 8, LegWf (legOf a j)) (hdm : PflDistinctMids a) : SvmPflWf s p := by
  refine ⟨fun j hj => ?_, fun i j hi hj hai haj hmid => ?_⟩
  · have := hwf j.toNat hj
    rwa [h j.toNat hj, UInt64.ofNat_toNat] at this
  · apply UInt64.toNat_inj.mp
    apply hdm i.toNat j.toNat hi hj
    · rwa [h i.toNat hi, UInt64.ofNat_toNat]
    · rwa [h j.toNat hj, UInt64.ofNat_toNat]
    · rwa [h i.toNat hi, h j.toNat hj, UInt64.ofNat_toNat, UInt64.ofNat_toNat]

private theorem ofNat_lt8 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
  simp only [UInt64.toNat_ofNat']
  omega

theorem acct_of_svmPflWf {s : SvmState} {p : Ptr} {a : ChainAcct}
    (h : ∀ j < 8, legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j)))
    (hwf : SvmPflWf s p) : (∀ j < 8, LegWf (legOf a j)) ∧ PflDistinctMids a := by
  refine ⟨fun j hj => by
      rw [h j hj]
      exact hwf.1 (UInt64.ofNat j) (ofNat_lt8 hj),
    fun i j hi hj hai haj hmid => ?_⟩
  rw [h i hi] at hai hmid
  rw [h j hj] at haj hmid
  have heq := hwf.2 (UInt64.ofNat i) (UInt64.ofNat j) (ofNat_lt8 hi) (ofNat_lt8 hj) hai haj hmid
  have hN := congrArg UInt64.toNat heq
  simp at hN
  omega

/-- Single-slot update preserves `PflDistinctMids` when either the slot keeps its `marketId` or
    no other active slot had the new `marketId`. -/
theorem svmPflWf_single_slot {s t : SvmState} {p i : Ptr} (_hi : i.toNat < 8) (hwf : SvmPflWf s p)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j))
    (hWfI : LegWf (Leg.read t (legPtrAt p i)))
    (hId : (Leg.read t (legPtrAt p i)).active = 0 ∨
      ((Leg.read s (legPtrAt p i)).active ≠ 0 ∧
        (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId) ∨
      (∀ j : UInt64, j.toNat < 8 → j ≠ i → (Leg.read s (legPtrAt p j)).active = 0 ∨
        (Leg.read s (legPtrAt p j)).marketId ≠ (Leg.read t (legPtrAt p i)).marketId)) :
    SvmPflWf t p := by
  refine ⟨fun j hj => if he : j = i then he ▸ hWfI else (hOth j hj he).symm ▸ hwf.1 j hj,
    fun a b ha hb haa hba hmid => ?_⟩
  by_cases ea : a = i
  · subst a
    by_cases eb : b = i
    · exact eb.symm
    · rw [hOth b hb eb] at hba hmid
      rcases hId with h0 | ⟨hsa, hsm⟩ | hnone
      · exact absurd h0 haa
      · exact absurd (hwf.2 i b ha hb hsa hba (hsm.symm.trans hmid)).symm eb
      · rcases hnone b hb eb with h0 | hne
        · exact absurd h0 hba
        · exact absurd hmid.symm hne
  · by_cases eb : b = i
    · subst b
      rw [hOth a ha ea] at haa hmid
      rcases hId with h0 | ⟨hsa, hsm⟩ | hnone
      · exact absurd h0 hba
      · exact absurd (hwf.2 a i ha hb haa hsa (hmid.trans hsm)) ea
      · rcases hnone a ha ea with h0 | hne
        · exact absurd h0 haa
        · exact absurd hmid hne
    · rw [hOth a ha ea] at haa hmid
      rw [hOth b hb eb] at hba hmid
      exact hwf.2 a b ha hb haa hba hmid

/-- Unified two-portfolio in-memory book relation for `(d, m, p1, p2)` on market key `mk`. -/
structure TwoPflBookRel (d m p1 p2 : Ptr) (mk : Pubkey) (s t : SvmState) : Prop where
  res : ResidualDelta s t d m
  nextId : (Dex.read t d).nextMarketId = (Dex.read s d).nextMarketId
  mid : (Market.read t m).marketId = (Market.read s m).marketId
  notRes : (Market.read s m).status ≠ STATUS_RESOLVED → (Market.read t m).status ≠ STATUS_RESOLVED
  wf1 : SvmPflWf s p1 → SvmPflWf t p1
  wf2 : SvmPflWf s p2 → SvmPflWf t p2
  slot1 : ∀ j : UInt64, j.toNat < 8 →
    Leg.read t (legPtrAt p1 j) = Leg.read s (legPtrAt p1 j) ∨
    (Leg.read t (legPtrAt p1 j)).active = 0 ∨
    ((Leg.read t (legPtrAt p1 j)).market = mk ∧
      (Leg.read t (legPtrAt p1 j)).marketId = (Market.read s m).marketId)
  slot2 : ∀ j : UInt64, j.toNat < 8 →
    Leg.read t (legPtrAt p2 j) = Leg.read s (legPtrAt p2 j) ∨
    (Leg.read t (legPtrAt p2 j)).active = 0 ∨
    ((Leg.read t (legPtrAt p2 j)).market = mk ∧
      (Leg.read t (legPtrAt p2 j)).marketId = (Market.read s m).marketId)
  other1 : ∀ mk', mk' ≠ mk →
    svmPflLong t p1 mk' = svmPflLong s p1 mk' ∧ svmPflShort t p1 mk' = svmPflShort s p1 mk' ∧
    svmPflActive t p1 mk' = svmPflActive s p1 mk' ∧ svmPflPosPnl t p1 mk' = svmPflPosPnl s p1 mk'
  other2 : ∀ mk', mk' ≠ mk →
    svmPflLong t p2 mk' = svmPflLong s p2 mk' ∧ svmPflShort t p2 mk' = svmPflShort s p2 mk' ∧
    svmPflActive t p2 mk' = svmPflActive s p2 mk' ∧ svmPflPosPnl t p2 mk' = svmPflPosPnl s p2 mk'
  deltaL : SvmPflWf s p1 → SvmPflWf s p2 →
    (Market.read t m).rawBasisLong.toNat + svmPflLong s p1 mk + svmPflLong s p2 mk =
    (Market.read s m).rawBasisLong.toNat + svmPflLong t p1 mk + svmPflLong t p2 mk
  deltaS : SvmPflWf s p1 → SvmPflWf s p2 →
    (Market.read t m).rawBasisShort.toNat + svmPflShort s p1 mk + svmPflShort s p2 mk =
    (Market.read s m).rawBasisShort.toNat + svmPflShort t p1 mk + svmPflShort t p2 mk
  deltaA : SvmPflWf s p1 → SvmPflWf s p2 →
    (Market.read t m).activeLegs.toNat + svmPflActive s p1 mk + svmPflActive s p2 mk =
    (Market.read s m).activeLegs.toNat + svmPflActive t p1 mk + svmPflActive t p2 mk
  deltaP : SvmPflWf s p1 → SvmPflWf s p2 →
    (Market.read t m).totalPosPnl.toNat + svmPflPosPnl s p1 mk + svmPflPosPnl s p2 mk =
    (Market.read s m).totalPosPnl.toNat + svmPflPosPnl t p1 mk + svmPflPosPnl t p2 mk

theorem TwoPflBookRel.refl (d m p1 p2 : Ptr) (mk : Pubkey) (s : SvmState) :
    TwoPflBookRel d m p1 p2 mk s s :=
  ⟨ResidualDelta.of_reads rfl rfl, rfl, rfl, id, id, id, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl,
   fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem TwoPflBookRel.of_reads {d m p1 p2 : Ptr} {mk : Pubkey} {s t : SvmState}
    (hd : Dex.read t d = Dex.read s d) (hm : Market.read t m = Market.read s m)
    (h1 : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p1 j) = Leg.read s (legPtrAt p1 j))
    (h2 : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p2 j) = Leg.read s (legPtrAt p2 j)) :
    TwoPflBookRel d m p1 p2 mk s t := by
  have wfEq (p : Ptr) (hp : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j))
      (hwf : SvmPflWf s p) : SvmPflWf t p :=
    ⟨fun j hj => (hp j hj).symm ▸ hwf.1 j hj, fun i j hi hj => by
      rw [hp i hi, hp j hj]
      exact hwf.2 i j hi hj⟩
  have e1 (mk' : Pubkey) := svmPfl_eq_of_legs (mk := mk') h1
  have e2 (mk' : Pubkey) := svmPfl_eq_of_legs (mk := mk') h2
  refine ⟨ResidualDelta.of_reads hd hm, congrArg Dex.nextMarketId hd, congrArg Market.marketId hm,
    fun hnr => hm ▸ hnr, wfEq p1 h1, wfEq p2 h2, fun j hj => Or.inl (h1 j hj), fun j hj => Or.inl (h2 j hj),
    fun mk' _ => e1 mk', fun mk' _ => e2 mk',
    fun _ _ => by rw [hm, (e1 mk).1, (e2 mk).1],
    fun _ _ => by rw [hm, (e1 mk).2.1, (e2 mk).2.1],
    fun _ _ => by rw [hm, (e1 mk).2.2.1, (e2 mk).2.2.1],
    fun _ _ => by rw [hm, (e1 mk).2.2.2, (e2 mk).2.2.2]⟩

theorem TwoPflBookRel.swap {d m p1 p2 : Ptr} {mk : Pubkey} {s t : SvmState}
    (r : TwoPflBookRel d m p1 p2 mk s t) : TwoPflBookRel d m p2 p1 mk s t :=
  ⟨r.res, r.nextId, r.mid, r.notRes, r.wf2, r.wf1, r.slot2, r.slot1, r.other2, r.other1,
   fun w2 w1 => by
     have := r.deltaL w1 w2
     omega,
   fun w2 w1 => by
     have := r.deltaS w1 w2
     omega,
   fun w2 w1 => by
     have := r.deltaA w1 w2
     omega,
   fun w2 w1 => by
     have := r.deltaP w1 w2
     omega⟩

theorem TwoPflBookRel.trans {d m p1 p2 : Ptr} {mk : Pubkey} {s u t : SvmState}
    (a : TwoPflBookRel d m p1 p2 mk s u) (b : TwoPflBookRel d m p1 p2 mk u t) :
    TwoPflBookRel d m p1 p2 mk s t := by
  refine ⟨a.res.trans b.res, b.nextId.trans a.nextId, b.mid.trans a.mid, fun hnr => b.notRes (a.notRes hnr),
    fun w1 => b.wf1 (a.wf1 w1), fun w2 => b.wf2 (a.wf2 w2), fun j hj => ?_, fun j hj => ?_,
    fun mk' hne => ⟨(b.other1 mk' hne).1.trans (a.other1 mk' hne).1,
      (b.other1 mk' hne).2.1.trans (a.other1 mk' hne).2.1,
      (b.other1 mk' hne).2.2.1.trans (a.other1 mk' hne).2.2.1,
      (b.other1 mk' hne).2.2.2.trans (a.other1 mk' hne).2.2.2⟩,
    fun mk' hne => ⟨(b.other2 mk' hne).1.trans (a.other2 mk' hne).1,
      (b.other2 mk' hne).2.1.trans (a.other2 mk' hne).2.1,
      (b.other2 mk' hne).2.2.1.trans (a.other2 mk' hne).2.2.1,
      (b.other2 mk' hne).2.2.2.trans (a.other2 mk' hne).2.2.2⟩,
    fun w1 w2 => by
      have := a.deltaL w1 w2
      have := b.deltaL (a.wf1 w1) (a.wf2 w2)
      omega,
    fun w1 w2 => by
      have := a.deltaS w1 w2
      have := b.deltaS (a.wf1 w1) (a.wf2 w2)
      omega,
    fun w1 w2 => by
      have := a.deltaA w1 w2
      have := b.deltaA (a.wf1 w1) (a.wf2 w2)
      omega,
    fun w1 w2 => by
      have := a.deltaP w1 w2
      have := b.deltaP (a.wf1 w1) (a.wf2 w2)
      omega⟩
  · rcases b.slot1 j hj with hEq | h0 | ⟨hm, hi⟩
    · rw [hEq]
      exact a.slot1 j hj
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr ⟨hm, hi.trans a.mid⟩)
  · rcases b.slot2 j hj with hEq | h0 | ⟨hm, hi⟩
    · rw [hEq]
      exact a.slot2 j hj
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr ⟨hm, hi.trans a.mid⟩)

#print axioms TwoPflBookRel.trans

end Percolator.Verify.TypedMarketBookTwoPfl

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTwoPfl."
