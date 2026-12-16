import Percolator.Core.Dispatch
import Percolator.Verify.AbstractInsWithdrawPayment
import Percolator.Verify.AbstractVaultWithdrawFinal
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.CpiStaging
import LeanSVM.Verify.SplTransport
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.CpiCommitAuto

/-! Pure word, list and byte-range algebra shared by the Core CPI discharge leaves (#101). -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe
  getClockSlot
open LeanSVM.Verify Percolator Percolator.Core Percolator.Core.VaultOps Percolator.InsuranceModule

theorem add_ofNat_eq {b : UInt64} {k n : Nat} (hb : b.toNat + n ≤ 2 ^ 64) (hk : k < n) :
    (b + UInt64.ofNat k).toNat = b.toNat + k :=
  u64_add_ofNat_toNat_noWrap (by omega)

theorem ptr_add_ofNat_eq {p o : UInt64} {j : Nat} (_h : p.toNat + o.toNat + j < 2 ^ 64) :
    p + o + UInt64.ofNat j = p + UInt64.ofNat (o.toNat + j) := by
  rw [UInt64.add_assoc, UInt64.ofNat_add, UInt64.ofNat_toNat]

macro "uomega" : tactic =>
  `(tactic| (
    try simp only [UInt64.reduceToNat, DexOff.size, Dex.size, DexOff.vaultBalance, Dex.vaultBalanceOff,
      PflOff.size, MktOff.size, ABI.accKeyOffset, ABI.accOwnerOffset, ABI.accLamportsOffset,
      ABI.accDataLenOffset, ABI.accDataOffset, ABI.maxPermittedDataIncrease, MAX_PERMITTED_DATA_INCREASE,
      MAX_ACCOUNT_DATA_LEN, STACK_MEM_HI, ACC_MEM_LO, SPL_TOKEN_AMOUNT_OFF, InsPoolOff.totalShares,
      InsPoolOff.size, InsPoolOff.poolKind, MAX_LEGS] at *
    omega))

theorem memEqRangeBool_congr_right (len : Nat) (base : UInt64) {bmem m1 m2 : UInt64 → UInt8}
    (hNW : base.toNat + len ≤ 2 ^ 64)
    (hEq : ∀ x : UInt64, base.toNat ≤ x.toNat → x.toNat < base.toNat + len → m1 x = m2 x) :
    memEqRangeBool bmem m1 base len = memEqRangeBool bmem m2 base len := by
  induction len generalizing base with
  | zero => rfl
  | succ n ih =>
    have hCur : m1 base = m2 base := hEq base (Nat.le_refl _) (by omega)
    cases n with
    | zero => simp [memEqRangeBool, hCur]
    | succ m =>
      have h1 : (base + 1).toNat = base.toNat + 1 := u64_add_toNat_noWrap (by
        have : (1 : UInt64).toNat = 1 := rfl
        omega)
      have hRec := ih (base + 1) (by omega) fun x hx1 hx2 => hEq x (by omega) (by omega)
      change (bmem base == m1 base && memEqRangeBool bmem m1 (base + 1) (m + 1)) =
        (bmem base == m2 base && memEqRangeBool bmem m2 (base + 1) (m + 1))
      rw [hCur, hRec]

theorem dataPtr_add_toNat {a off : UInt64} (h : a.toNat + 88 + off.toNat < 2 ^ 64) :
    (AccountView.dataPtr a + off).toNat = a.toNat + 88 + off.toNat := by
  have hD := dataPtr_toNat_of_lt (a := a) (by omega)
  rw [u64_add_toNat_noWrap (by omega), hD]

theorem getElem_eq_of_eq {α : Type} {l1 l2 : List α} (h : l1 = l2) {k : Nat} (hk : k < l1.length) :
    l1[k]'hk = l2[k]'(h ▸ hk) := h ▸ rfl

theorem exists_unit {P : Unit → Prop} : (∃ x : Unit, P x) ↔ P () :=
  ⟨fun ⟨(), h⟩ => h, fun h => ⟨(), h⟩⟩

theorem totalAccsBytes_map_le {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (infos : List CpiAccountInfo) (hLenMax : ∀ info ∈ infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) :
    totalAccsBytes (infos.map (cpiCalleeAccSpec mem inv)) ≤ infos.length * 10_496_104 ∧
    ∀ info ∈ infos, info.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  induction infos with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons a rest ih =>
    have ha := UInt64.le_iff_toNat_le.mp (hLenMax a List.mem_cons_self)
    have hMax : MAX_ACCOUNT_DATA_LEN.toNat = 10_485_760 := rfl
    have hRound : ABI.accStrideRoundAdd.toNat = 10343 := by decide
    have hDsz : a.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by omega
    have hStr := accStride_bounds a.dataLen hDsz
    have hRec := ih fun x hx => hLenMax x (List.mem_cons_of_mem a hx)
    refine ⟨?_, fun x hx => (List.mem_cons.mp hx).elim (· ▸ hDsz) (hRec.2 x)⟩
    simp only [List.map_cons, List.length_cons, Nat.succ_mul]
    change ((a.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat +
      totalAccsBytes (rest.map (cpiCalleeAccSpec mem inv)) ≤ _
    omega

theorem find?_range_eq_some (n k : Nat) (hk : k < n) (p : Nat → Bool)
    (hp : ∀ i < n, p i = decide (i = k)) : (List.range n).find? p = some k := by
  have hGo : ∀ m ≤ n, (List.range m).find? p = if k < m then some k else none := fun m hm => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.find?_append, ih (by omega)]
      by_cases hkm : k < m
      · simp [hkm, show k < m + 1 by omega]
      · simp only [hkm, ↓reduceIte, Option.none_or, List.find?_singleton, hp m (by omega)]
        by_cases hEq : m = k
        · simp [hEq]
        · simp [hEq, show ¬ k < m + 1 by omega]
  simpa [hk] using hGo n (Nat.le_refl n)

theorem pairwise_ne_of_symm {α : Type} {R : α → α → Prop} (hSymm : ∀ a b, R a b → R b a)
    {l : List α} (hP : l.Pairwise R) :
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), i ≠ j → R (l[i]'hi) (l[j]'hj) := by
  intro i j hi hj hne
  exact (Nat.lt_or_gt_of_ne hne).elim (List.pairwise_iff_getElem.mp hP i j hi hj)
    fun hgt => hSymm _ _ (List.pairwise_iff_getElem.mp hP j i hj hi hgt)

theorem cpi7_byte_at : ∀ (n : Nat) (_hn : n ≤ 32) {m : Nat} {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64},
    m < n → memReadBytes m1 p1 n = memReadBytes m2 p2 n →
    m1 (p1 + UInt64.ofNat m) = m2 (p2 + UInt64.ofNat m)
  | 0, _, _, _, _, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, _, 0, _, _, p1, p2, _, hEq => by
    simp only [memReadBytes, List.cons.injEq] at hEq
    simpa [UInt64.add_zero] using hEq.1
  | n + 1, hn, m + 1, m1, m2, p1, p2, hm, hEq => by
    simp only [memReadBytes, List.cons.injEq] at hEq
    have hStep : ∀ p : UInt64, p + 1 + UInt64.ofNat m = p + UInt64.ofNat (m + 1) := fun p => by
      rw [UInt64.add_assoc, Nat.add_comm, UInt64.ofNat_add]
      rfl
    rw [← hStep p1, ← hStep p2]
    exact cpi7_byte_at n (by omega) (by omega) hEq.2

theorem pairwise_disj_cong {s P : SvmState} {l : List AccountView}
    (hLen : ∀ a ∈ l, P.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset))
    (hPw : l.Pairwise fun a b =>
      a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat) :
    l.Pairwise fun a b =>
      a.toNat + 88 + (P.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (P.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat := by
  refine hPw.imp_of_mem fun ha hb h => ?_
  rw [hLen _ ha, hLen _ hb]
  exact h

/-! Decidability of the layout predicates, for the concrete witnesses here and in the importing modules. -/
instance (p : Ptr) (n : Nat) : Decidable (WireAuto.CpiBufAuto.inAccMem p n) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (p n q m : UInt64) : Decidable (spansDisjoint p n q m) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (s : SvmState) (n : Nat) : Decidable (MathSpecs.StackRoom s n) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (s : SvmState) (a : AccountView) : Decidable (CallerAccount s a) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (pk : Pubkey) : Decidable (ConcreteIsOffCurvePda pk) :=
  inferInstanceAs (Decidable (ed25519IsOffCurve pk = true))

instance (s : SvmState) (p : Ptr) (spec : SerializedAccSpec) : Decidable (ValidAccSlot s p spec) := by
  unfold ValidAccSlot
  infer_instance

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
