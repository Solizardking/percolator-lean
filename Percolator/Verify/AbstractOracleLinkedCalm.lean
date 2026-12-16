import Percolator.OracleAdapter
import LeanSVM.Verify
import LeanSVM.Verify.Hygiene

/-!
Stack-and-window frames for caller prefixes, with a budgeted proof search (Issue #176).

`Quiet W s t` says that `t` is `s` with new memory and stack pointer only, that the stack pointer did not
grow, and that memory at or above the stack pointer of `s` changed only inside the window `W`. `Calm W n m`
says that every successful run of `m` from a state with at least `n` bytes of stack is `Quiet` and spends at
most `n` stack bytes. `Leads W n Tail m` says that every successful run of `m` is a `Quiet` prefix followed
by a run of a continuation satisfying `Tail`. The `calm_auto` and `leads_auto` tactics search these
syntactically through binds, conditionals and join points.
-/
namespace Percolator.Verify.AbstractOracleLinkedCalm

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Math Percolator

/-- `t` is `s` with new memory and stack pointer, the stack only shrank, and memory at or above the stack
    pointer of `s` changed only inside `W`. -/
structure Quiet (W : Ptr → Prop) (s t : SvmState) : Prop where
  plain : ∃ m sp, t = { s with mem := m, stackSp := sp }
  spLe : t.stackSp.toNat ≤ s.stackSp.toNat
  mem : ∀ x, s.stackSp.toNat ≤ x.toNat → ¬ W x → t.mem x = s.mem x

theorem Quiet.refl (W : Ptr → Prop) (s : SvmState) : Quiet W s s :=
  ⟨⟨s.mem, s.stackSp, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl⟩

theorem Quiet.trans {W : Ptr → Prop} {s u t : SvmState} (h : Quiet W s u) (g : Quiet W u t) : Quiet W s t :=
  ⟨by
    obtain ⟨m, sp, hu⟩ := h.plain
    obtain ⟨m', sp', ht⟩ := g.plain
    exact ⟨m', sp', ht.trans (hu ▸ rfl)⟩,
   Nat.le_trans g.spLe h.spLe,
   fun x hx hw => (g.mem x (Nat.le_trans h.spLe hx) hw).trans (h.mem x hx hw)⟩

/-- Every successful run of `m` with `n` bytes of stack is `Quiet` and spends at most `n` stack bytes. -/
def Calm (W : Ptr → Prop) (n : Nat) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a t, n ≤ s.stackSp.toNat → m s = .ok a t → Quiet W s t ∧ s.stackSp.toNat ≤ t.stackSp.toNat + n

theorem calm_mono {W : Ptr → Prop} {n k : Nat} {α : Type} {m : SolanaM α} (h : Calm W n m) (hk : n ≤ k) :
    Calm W k m := fun s a t hR hRun =>
  let ⟨q, b⟩ := h s a t (Nat.le_trans hk hR) hRun
  ⟨q, Nat.le_trans b (Nat.add_le_add_left hk _)⟩

theorem calm_pureOp {W : Ptr → Prop} {α : Type} (m : SolanaM α) [SvmPeel.PureOp m] : Calm W 0 m :=
  fun s a t _ hRun => by
    have := SvmPeel.PureOp.pureM s a t hRun
    subst this
    exact ⟨Quiet.refl W _, Nat.le_refl _⟩

theorem calm_bind {W : Ptr → Prop} {n1 n2 : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Calm W n1 m) (hf : ∀ a, Calm W n2 (f a)) : Calm W (n1 + n2) (m >>= f) := fun s b t hR hRun => by
  obtain ⟨a, u, h1, h2⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨q1, b1⟩ := hm s a u (by omega) h1
  obtain ⟨q2, b2⟩ := hf a u b t (by omega) h2
  exact ⟨q1.trans q2, by omega⟩

theorem calm_ite {W : Ptr → Prop} {n1 n2 : Nat} {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : Calm W n1 a) (hb : Calm W n2 b) : Calm W (max n1 n2) (if p then a else b) := by
  by_cases hp : p
  · simpa only [hp, ↓reduceIte] using calm_mono ha (Nat.le_max_left _ _)
  · simpa only [hp, ↓reduceIte] using calm_mono hb (Nat.le_max_right _ _)

theorem calm_mulDiv64 {W : Ptr → Prop} (a b d : UInt64) : Calm W 8 (mulDiv64 a b d) := fun s q t hR hRun => by
  rcases MathSpecs.mulDiv64_state_eq a b d q s t hRun with rfl | rfl
  · exact ⟨Quiet.refl W _, Nat.le_add_right _ _⟩
  · have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have hLt := s.stackSp.toNat_lt
    refine ⟨⟨⟨_, _, rfl⟩, ?_, fun x hx _ => ?_⟩, ?_⟩
    · change (s.stackSp - 8).toNat ≤ _
      omega
    · exact CPI.mem_writeU64_outside_nat _ _ x _ (by omega) (Or.inr (by omega))
    · change _ ≤ (s.stackSp - 8).toNat + 8
      omega

/-- A 64-bit store whose bytes all lie in the window. -/
theorem calm_storeU64 {W : Ptr → Prop} (p off v : UInt64) (hW : ∀ x, WSpan (p + off) 8 x → W x) :
    Calm W 0 (storeU64 p off v) := fun s _ t _ hRun => by
  unfold storeU64 rawStoreU64 at hRun
  cases hRun
  exact ⟨⟨⟨_, _, rfl⟩, Nat.le_refl _, fun x _ hw => mem_writeU64_of_not_wspan s v fun h => hw (hW x h)⟩,
    Nat.le_refl _⟩

theorem calm_clock {W : Ptr → Prop} : Calm W 40 OracleAdapter.getClockSlotAndTs := fun s a t hR hRun => by
  unfold OracleAdapter.getClockSlotAndTs at hRun
  obtain ⟨buf, s1, hA, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold stackAlloc rawStackAlloc at hA
  cases hA
  obtain ⟨rc, s2, hC, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hT : t = s2 := SvmPeel.PureOp.pureM s2 a t hRun
  subst hT
  have hAl : ((40 : UInt64) + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  rw [hAl] at hC
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have hLt := s.stackSp.toNat_lt
  have hAdd (k : UInt64) (hk : k.toNat ≤ 32) : (s.stackSp - 40 + k).toNat = s.stackSp.toNat - 40 + k.toNat :=
    (u64_add_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_eq hSub) hk) (by omega))).trans
      (by rw [hSub])
  unfold sysGetClock at hC
  split at hC
  · cases hC
    refine ⟨⟨⟨_, _, rfl⟩, ?_, fun _ _ _ => rfl⟩, ?_⟩
    · change (s.stackSp - 40).toNat ≤ _
      omega
    · change _ ≤ (s.stackSp - 40).toNat + 40
      omega
  · split at hC
    · cases hC
    · cases hC
      refine ⟨⟨⟨_, _, rfl⟩, ?_, fun x hx _ => ?_⟩, ?_⟩
      · change (s.stackSp - 40).toNat ≤ _
        omega
      · have h8 := hAdd 8 (by decide)
        have h16 := hAdd 16 (by decide)
        have h24 := hAdd 24 (by decide)
        have h32 := hAdd 32 (by decide)
        have e8 : (8 : UInt64).toNat = 8 := rfl
        have e16 : (16 : UInt64).toNat = 16 := rfl
        have e24 : (24 : UInt64).toNat = 24 := rfl
        have e32 : (32 : UInt64).toNat = 32 := rfl
        rw [CPI.mem_writeU64_outside_nat _ _ x _ (by omega) (Or.inr (by omega)),
          CPI.mem_writeU64_outside_nat _ _ x _ (by omega) (Or.inr (by omega)),
          CPI.mem_writeU64_outside_nat _ _ x _ (by omega) (Or.inr (by omega)),
          CPI.mem_writeU64_outside_nat _ _ x _ (by omega) (Or.inr (by omega)),
          CPI.mem_writeU64_outside_nat _ _ x _ (by omega) (Or.inr (by omega))]
      · change _ ≤ (s.stackSp - 40).toNat + 40
        omega

/-- Every successful run of `m` is a `Quiet` prefix spending at most `n` stack bytes, followed by a run of a
    continuation satisfying `Tail`. -/
def Leads (W : Ptr → Prop) (n : Nat) (Tail : SolanaM Unit → Prop) (m : SolanaM Unit) : Prop :=
  ∀ s t, n ≤ s.stackSp.toNat → m s = .ok () t →
    ∃ u T, Quiet W s u ∧ s.stackSp.toNat ≤ u.stackSp.toNat + n ∧ Tail T ∧ T u = .ok () t

theorem leads_tail {W : Ptr → Prop} {Tail : SolanaM Unit → Prop} {m : SolanaM Unit} (h : Tail m) :
    Leads W 0 Tail m := fun s _ _ hRun => ⟨s, m, Quiet.refl W s, Nat.le_refl _, h, hRun⟩

theorem leads_mono {W : Ptr → Prop} {n k : Nat} {Tail : SolanaM Unit → Prop} {m : SolanaM Unit}
    (h : Leads W n Tail m) (hk : n ≤ k) : Leads W k Tail m := fun s t hR hRun =>
  let ⟨u, T, q, b, ht, hT⟩ := h s t (Nat.le_trans hk hR) hRun
  ⟨u, T, q, Nat.le_trans b (Nat.add_le_add_left hk _), ht, hT⟩

theorem leads_bind {W : Ptr → Prop} {n1 n2 : Nat} {Tail : SolanaM Unit → Prop} {α : Type} {m : SolanaM α}
    {f : α → SolanaM Unit} (hm : Calm W n1 m) (hf : ∀ a, Leads W n2 Tail (f a)) :
    Leads W (n1 + n2) Tail (m >>= f) := fun s t hR hRun => by
  obtain ⟨a, u, h1, h2⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨q1, b1⟩ := hm s a u (by omega) h1
  obtain ⟨v, T, q2, b2, ht, hT⟩ := hf a u t (by omega) h2
  exact ⟨v, T, q1.trans q2, by omega, ht, hT⟩

theorem leads_ite {W : Ptr → Prop} {n1 n2 : Nat} {Tail : SolanaM Unit → Prop} (p : Prop) [Decidable p]
    {a b : SolanaM Unit} (ha : Leads W n1 Tail a) (hb : Leads W n2 Tail b) :
    Leads W (max n1 n2) Tail (if p then a else b) := by
  by_cases hp : p
  · simpa only [hp, ↓reduceIte] using leads_mono ha (Nat.le_max_left _ _)
  · simpa only [hp, ↓reduceIte] using leads_mono hb (Nat.le_max_right _ _)

theorem leads_run {W : Ptr → Prop} {n : Nat} {Tail : SolanaM Unit → Prop} {m : SolanaM Unit} {s t : SvmState}
    (L : Leads W n Tail m) (hR : n ≤ s.stackSp.toNat) (h : m s = .ok () t) :
    ∃ u T, Quiet W s u ∧ s.stackSp.toNat ≤ u.stackSp.toNat + n ∧ Tail T ∧ T u = .ok () t := L s t hR h

/-- Syntax-directed `Calm` proof search. Budgets are natural metavariables resolved by unification. -/
macro "calm_auto" : tactic => `(tactic| repeat' first
  | with_reducible exact calm_pureOp _ | with_reducible exact calm_mulDiv64 _ _ _
  | with_reducible exact calm_clock | with_reducible exact calm_storeU64 _ _ _ (fun _ h => h)
  | with_reducible apply calm_bind | with_reducible apply calm_ite
  | with_reducible intro _ | with_reducible split
  | (dsimp only
     done))

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedCalm."
end Percolator.Verify.AbstractOracleLinkedCalm
