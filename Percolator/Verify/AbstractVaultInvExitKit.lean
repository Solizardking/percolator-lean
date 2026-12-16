import Percolator.Verify.AbstractVaultSovereignTrace
import LeanSVM.Verify.ChainLiveness

/-!
Generic kit for the concrete inventory-bearing exit witness of the PercolatorVault #191 Sovereign Exit
framework (Issue #195).
- `readU64_of_bytes` and `words_of_bytes`: two memories that agree bytewise on a region (at possibly
  different base addresses) agree on every `u64` word of it. This turns a kernel-checked byte
  comparison of two serializations into the `∀ off` word equalities of `TxView` and `UnwindW`.
- `ser_word_eq`: two serializations of the same chain account agree on every data word, by the
  serializer readback lemma (no byte evaluation).
- `bytesEq` and `words_of_bytesEq`: the `Bool` form of that comparison, evaluated by `decide +kernel`.
- `decide_all`: closes all open goals with a single `decide +kernel` of their conjunction.
- `just_prepend`: prepending one step to a `J`-just trace keeps it `J`-just when the fired action
  answers (fires or interferes with) every honest action enabled at the new first state.
-/

namespace Percolator.Verify.AbstractVaultInvExitKit

open LeanSVM LeanSVM.Verify Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractJustMustExit

/-- Eight bytewise equalities give the `u64` word equality (the two addresses may differ). -/
theorem readU64_of_bytes {s t : SvmState} {p q : Ptr}
    (h : ∀ i : Fin 8, s.mem (p + UInt64.ofNat i.val) = t.mem (q + UInt64.ofNat i.val)) :
    s.readU64 p = t.readU64 q := by
  have hk : ∀ k : Nat, k < 8 → s.mem (p + UInt64.ofNat k) = t.mem (q + UInt64.ofNat k) := fun k hk => h ⟨k, hk⟩
  have h0 : s.mem (p + 0) = t.mem (q + 0) := hk 0 (by decide)
  rw [UInt64.add_zero, UInt64.add_zero] at h0
  have h1 : s.mem (p + 1) = t.mem (q + 1) := hk 1 (by decide)
  have h2 : s.mem (p + 2) = t.mem (q + 2) := hk 2 (by decide)
  have h3 : s.mem (p + 3) = t.mem (q + 3) := hk 3 (by decide)
  have h4 : s.mem (p + 4) = t.mem (q + 4) := hk 4 (by decide)
  have h5 : s.mem (p + 4 + 1) = t.mem (q + 4 + 1) := by
    rw [UInt64.add_assoc, UInt64.add_assoc]
    exact hk 5 (by decide)
  have h6 : s.mem (p + 4 + 2) = t.mem (q + 4 + 2) := by
    rw [UInt64.add_assoc, UInt64.add_assoc]
    exact hk 6 (by decide)
  have h7 : s.mem (p + 4 + 3) = t.mem (q + 4 + 3) := by
    rw [UInt64.add_assoc, UInt64.add_assoc]
    exact hk 7 (by decide)
  simp only [SvmState.readU64, SvmState.readU32, h0, h1, h2, h3, h4, h5, h6, h7]

/-- Bytewise agreement of an `n`-byte region gives agreement of every `u64` word inside it. -/
theorem words_of_bytes {s t : SvmState} {p q : Ptr} {n : Nat}
    (h : ∀ j : Fin n, s.mem (p + UInt64.ofNat j.val) = t.mem (q + UInt64.ofNat j.val))
    (off : UInt64) (ho : off.toNat + 8 ≤ n) : s.readU64 (p + off) = t.readU64 (q + off) :=
  readU64_of_bytes fun i => by
    have hj := h ⟨off.toNat + i.val, by omega⟩
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat, ← UInt64.add_assoc, ← UInt64.add_assoc] at hj
    exact hj

/-- Kernel-checkable bytewise agreement of bytes `lo .. lo + n` at `p` in `s` and at `q` in `t`. -/
def bytesEq (s t : SvmState) (p q : Ptr) (lo n : Nat) : Bool :=
  (List.range n).all fun j => s.mem (p + UInt64.ofNat (lo + j)) == t.mem (q + UInt64.ofNat (lo + j))

theorem bytesEq_at {s t : SvmState} {p q : Ptr} {lo n : Nat} (h : bytesEq s t p q lo n = true) (j : Nat)
    (h1 : lo ≤ j) (h2 : j < lo + n) : s.mem (p + UInt64.ofNat j) = t.mem (q + UInt64.ofNat j) := by
  have hj := List.all_eq_true.mp h (j - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (j - lo) = j from by omega] at hj
  exact beq_iff_eq.mp hj

/-- Adjacent chunks combine (the kernel checks a large region in several declarations). -/
theorem bytesEq_append {s t : SvmState} {p q : Ptr} {lo m k : Nat} (h1 : bytesEq s t p q lo m = true)
    (h2 : bytesEq s t p q (lo + m) k = true) : bytesEq s t p q lo (m + k) = true := by
  refine List.all_eq_true.mpr fun j hj => beq_iff_eq.mpr ?_
  have hj' := List.mem_range.mp hj
  by_cases h : j < m
  · exact bytesEq_at h1 (lo + j) (by omega) (by omega)
  · exact bytesEq_at h2 (lo + j) (by omega) (by omega)

/-- `bytesEq` on a whole region gives agreement of every `u64` word of it. -/
theorem words_of_bytesEq {s t : SvmState} {p q : Ptr} {n : Nat} (h : bytesEq s t p q 0 n = true)
    (off : UInt64) (ho : off.toNat + 8 ≤ n) : s.readU64 (p + off) = t.readU64 (q + off) :=
  words_of_bytes (n := n) (fun j => bytesEq_at h j.val (Nat.zero_le _) (by omega)) off ho

/-- The same from two adjacent halves (the kernel checks a large region in two declarations). -/
theorem words_of_bytesEq2 {s t : SvmState} {p q : Ptr} {m k : Nat} (h1 : bytesEq s t p q 0 m = true)
    (h2 : bytesEq s t p q m k = true) (off : UInt64) (ho : off.toNat + 8 ≤ m + k) :
    s.readU64 (p + off) = t.readU64 (q + off) :=
  words_of_bytes (n := m + k) (fun j => by
    by_cases hj : j.val < m
    · exact bytesEq_at h1 j.val (Nat.zero_le _) (by omega)
    · exact bytesEq_at h2 j.val (by omega) (by omega)) off ho

/-- `readU64` only depends on the memory. -/
theorem readU64_mem {s t : SvmState} (h : s.mem = t.mem) (p : Ptr) : s.readU64 p = t.readU64 p := by
  simp only [SvmState.readU64, SvmState.readU32, h]

/-- Two states whose memories are serializations of the same chain account (possibly of different
    chains, at different account positions) agree on every `u64` data word. Structural, no kernel
    evaluation of the bytes. -/
theorem ser_word_eq {s1 s2 : SvmState} {c1 c2 : Chain} {m1 m2 : List TxAccMeta} {sg1 sg2 : List Pubkey}
    {ix1 ix2 : ByteArray} {pid1 pid2 : Pubkey} (h1 : s1.mem = (serializeTx c1 m1 sg1 ix1 pid1).mem)
    (h2 : s2.mem = (serializeTx c2 m2 sg2 ix2 pid2).mem) (hB1 : AgaveTxBounds c1 m1 sg1 ix1)
    (hB2 : AgaveTxBounds c2 m2 sg2 ix2) {j1 j2 : Nat} (hj1 : j1 < m1.length) (hj2 : j2 < m2.length)
    (hnd1 : ((txAccSpecs c1 m1 sg1)[j1]'(by
      rw [txAccSpecs_length]
      exact hj1)).isDup = false)
    (hnd2 : ((txAccSpecs c2 m2 sg2)[j2]'(by
      rw [txAccSpecs_length]
      exact hj2)).isDup = false)
    {acct : ChainAcct} (hA1 : c1.accts (m1[j1]'hj1).key = some acct) (hA2 : c2.accts (m2[j2]'hj2).key = some acct)
    (off : UInt64) (hfit : off.toNat + 8 ≤ acct.data.size) :
    s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c1 m1 sg1) j1) + off) =
      s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c2 m2 sg2) j2) + off) :=
  (readU64_mem h1 _).trans ((ChainLiveness.serializeTx_slot_readU64_at c1 m1 sg1 ix1 pid1 hB1 hj1 hnd1 hA1 off
    hfit).trans ((ChainLiveness.serializeTx_slot_readU64_at c2 m2 sg2 ix2 pid2 hB2 hj2 hnd2 hA2 off hfit).symm.trans
      (readU64_mem h2 _).symm))

/-- Prepend one step to a `J`-just trace. -/
theorem just_prepend {State ActorId AccountId IxPayload : Type}
    {lts : SealevelLts State ActorId AccountId IxPayload}
    {Honest : SealevelAction ActorId AccountId IxPayload → Prop} {J : Nat} {c : State}
    {a : SealevelAction ActorId AccountId IxPayload} {tr : Nat → State}
    {act : Nat → SealevelAction ActorId AccountId IxPayload} (hStep : lts.step c a (tr 0))
    (hResp : ∀ a_u, Honest a_u → Enabled lts c a_u → a = a_u ∨ Interferes a a_u)
    (hJ : VanGlabbeekJust lts Honest J tr act) :
    VanGlabbeekJust lts Honest J (fun t => match t with | 0 => c | k + 1 => tr k)
      (fun t => match t with | 0 => a | k + 1 => act k) := by
  refine ⟨fun t => ?_, fun t a_u hH hEn => ?_⟩
  · cases t with
    | zero => exact hStep
    | succ k => exact hJ.1 k
  · cases t with
    | zero =>
      exact ⟨0, Nat.zero_le J, (hResp a_u hH hEn).elim (fun h => .fired h) (fun h => .interfere h)⟩
    | succ k =>
      obtain ⟨δ, hδ, r⟩ := hJ.2 k a_u hH hEn
      refine ⟨δ, hδ, ?_⟩
      have e : k + 1 + δ = (k + δ) + 1 := by omega
      cases r with
      | fired h => exact .fired (by
          rw [e]
          exact h)
      | interfere h => exact .interfere (by
          rw [e]
          exact h)

open Lean Elab Tactic Meta in
/-- Close every open goal with ONE `decide +kernel` of their conjunction. The kernel then evaluates
    the serialized state once for all goals instead of once per goal. -/
elab "decide_all" : tactic => do
  let gs ← getGoals
  if gs.isEmpty then return
  let tys ← gs.mapM fun g => do instantiateMVars (← g.getType)
  let conj := tys.dropLast.foldr (fun t acc => mkApp2 (mkConst ``And) t acc) tys.getLast!
  let m ← mkFreshExprSyntheticOpaqueMVar conj
  setGoals [m.mvarId!]
  evalTactic (← `(tactic| decide +kernel))
  let mut cur : Expr := m
  let mut i := 0
  for g in gs do
    if i + 1 < gs.length then
      g.assign (mkProj ``And 0 cur)
      cur := mkProj ``And 1 cur
    else
      g.assign cur
    i := i + 1
  setGoals []

end Percolator.Verify.AbstractVaultInvExitKit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultInvExitKit."
