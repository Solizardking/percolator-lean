import Percolator.Verify.TypedInsResolvedExitWitnessDepMarshal
import LeanSVM.Verify.Hygiene

/-!
# Stage-2 CPI Memory Congruence Utilities (Issue #163)

Small pointer-span, list-congruence, and memory-reader congruence lemmas for `s2InvLit`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessDepCongrU

open LeanSVM LeanSVM.Verify LeanSVM.Input
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessDepPre
open Percolator.Verify.TypedInsResolvedExitWitnessDepMarshal

theorem u64_add_toNat_lt {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem list_any_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem list_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.all_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem list_find?_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.find?_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem list_filterMap_congr {α β : Type} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filterMap_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

def ptrSpanInAcc (p : Ptr) (n : Nat) : Bool :=
  decide (ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + n ≤ 2 ^ 64)

def infoInAcc (info : CpiAccountInfo) : Bool :=
  ptrSpanInAcc info.keyPtr 32 && ptrSpanInAcc (info.keyPtr - ABI.accKeyOffset) 88 &&
  ptrSpanInAcc info.ownerPtr 32 && ptrSpanInAcc info.lamportsPtr 16 &&
  ptrSpanInAcc (info.lamportsPtr - 71) 72 && ptrSpanInAcc info.dataPtr info.dataLen.toNat &&
  decide (info.infoPtr.toNat + 24 ≤ ACC_MEM_LO.toNat)

private def s2InvPtrsBool : Bool :=
  ptrSpanInAcc s2InvLit.progKeyPtr 32 && s2InvLit.infos.all infoInAcc &&
  (decodeCpiMetas s2FlatMem (s2Buf + 40) 7).all (fun mt => ptrSpanInAcc mt.pubkeyPtr 32) &&
  (cpiCalleeAccSpecsOf s2FlatMem s2InvLit s2InvLit.infos).all (fun s => !s.isDup)

theorem s2_inv_ptrs_ok :
    ptrSpanInAcc s2InvLit.progKeyPtr 32 = true ∧ s2InvLit.infos.all infoInAcc = true ∧
    (decodeCpiMetas s2FlatMem (s2Buf + 40) 7).all (fun mt => ptrSpanInAcc mt.pubkeyPtr 32) = true ∧
    (cpiCalleeAccSpecsOf s2FlatMem s2InvLit s2InvLit.infos).all (fun s => !s.isDup) = true := by
  have h : s2InvPtrsBool = true := by decide +kernel
  unfold s2InvPtrsBool at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem s2_resolve_flat : resolveCpiInfos s2FlatMem s2InvLit = some s2InvLit.infos := by
  decide +kernel

theorem span_acc_eq {m : Ptr → UInt8}
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a)
    {p : Ptr} {n : Nat} (hSpan : ptrSpanInAcc p n = true) {k : Nat} (hk : k < n) :
    m (p + UInt64.ofNat k) = s2FlatMem (p + UInt64.ofNat k) := by
  have ⟨hLo, hHi⟩ := of_decide_eq_true hSpan
  apply hAcc
  rw [u64_add_ofNat_toNat_noWrap (by omega)]
  omega

theorem memReadU64_eq_of_span {m1 m2 : Ptr → UInt8} {p : Ptr}
    (h : ∀ k < 8, m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k)) :
    memReadU64 m1 p = memReadU64 m2 p := by
  have h0 : m1 p = m2 p := by simpa [u64_add_0] using h 0 (by decide)
  have h1 : m1 (p + 1) = m2 (p + 1) := h 1 (by decide)
  have h2 : m1 (p + 2) = m2 (p + 2) := h 2 (by decide)
  have h3 : m1 (p + 3) = m2 (p + 3) := h 3 (by decide)
  have h4 : m1 (p + 4) = m2 (p + 4) := h 4 (by decide)
  have h5 : m1 (p + 4 + 1) = m2 (p + 4 + 1) := by
    rw [show p + 4 + 1 = p + UInt64.ofNat 5 from by
      rw [u64_add_assoc]
      rfl]
    exact h 5 (by decide)
  have h6 : m1 (p + 4 + 2) = m2 (p + 4 + 2) := by
    rw [show p + 4 + 2 = p + UInt64.ofNat 6 from by
      rw [u64_add_assoc]
      rfl]
    exact h 6 (by decide)
  have h7 : m1 (p + 4 + 3) = m2 (p + 4 + 3) := by
    rw [show p + 4 + 3 = p + UInt64.ofNat 7 from by
      rw [u64_add_assoc]
      rfl]
    exact h 7 (by decide)
  unfold memReadU64 memReadU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem memReadU64_acc_off {m1 m2 : Ptr → UInt8}
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m1 a = m2 a)
    {p : Ptr} {n : Nat} (hSpan : ptrSpanInAcc p n = true) {c : UInt64} (hc : c.toNat + 8 ≤ n) :
    memReadU64 m1 (p + c) = memReadU64 m2 (p + c) := by
  have ⟨hLo, hHi⟩ := of_decide_eq_true hSpan
  have hPc : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_lt (by omega)
  exact memReadU64_eq_of_span fun k hk => by
    apply hAcc
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega

theorem memReadU64_acc {m1 m2 : Ptr → UInt8}
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m1 a = m2 a)
    {p : Ptr} {n : Nat} (hSpan : ptrSpanInAcc p n = true) (hn : 8 ≤ n) :
    memReadU64 m1 p = memReadU64 m2 p := by
  simpa [u64_add_0] using memReadU64_acc_off hAcc hSpan (c := 0) (by simpa using hn)

theorem memReadPubkey_acc {m : Ptr → UInt8}
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a)
    {p : Ptr} (hSpan : ptrSpanInAcc p 32 = true) :
    memReadPubkey m p = memReadPubkey s2FlatMem p := by
  unfold memReadPubkey
  rw [memReadU64_acc hAcc hSpan (by decide),
    memReadU64_acc_off hAcc hSpan (c := 8) (by decide),
    memReadU64_acc_off hAcc hSpan (c := 16) (by decide),
    memReadU64_acc_off hAcc hSpan (c := 24) (by decide)]

theorem memReadBytes_acc {m : Ptr → UInt8}
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m a = s2FlatMem a) :
    ∀ (n : Nat) (p : Ptr), ptrSpanInAcc p n = true →
      memReadBytes m p n = memReadBytes s2FlatMem p n
  | 0, _, _ => rfl
  | 1, p, hSpan => by
    have ⟨hLo, _⟩ := of_decide_eq_true hSpan
    unfold memReadBytes
    rw [hAcc p hLo]
    rfl
  | k + 2, p, hSpan => by
    have ⟨hLo, hHi⟩ := of_decide_eq_true hSpan
    have hNext : ptrSpanInAcc (p + 1) (k + 1) = true := by
      unfold ptrSpanInAcc
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [u64_add_toNat_lt (by omega), h1]
      exact decide_eq_true ⟨by omega, by omega⟩
    unfold memReadBytes
    rw [hAcc p hLo, memReadBytes_acc hAcc (k + 1) (p + 1) hNext]

theorem memEq32_acc {m1 m2 : Ptr → UInt8}
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → m1 a = m2 a)
    {p q : Ptr} (hp : ptrSpanInAcc p 32 = true) (hq : ptrSpanInAcc q 32 = true) :
    memEq32 m1 p q = memEq32 m2 p q := by
  unfold memEq32
  rw [memReadU64_acc hAcc hp (by decide), memReadU64_acc hAcc hq (by decide),
    memReadU64_acc_off hAcc hp (c := 8) (by decide), memReadU64_acc_off hAcc hq (c := 8) (by decide),
    memReadU64_acc_off hAcc hp (c := 16) (by decide), memReadU64_acc_off hAcc hq (c := 16) (by decide),
    memReadU64_acc_off hAcc hp (c := 24) (by decide), memReadU64_acc_off hAcc hq (c := 24) (by decide)]

theorem memEq32Across_acc {f1 f2 g1 g2 : Ptr → UInt8}
    (hF : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → f1 a = f2 a)
    (hG : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → g1 a = g2 a)
    {p : Ptr} (hp : ptrSpanInAcc p 32 = true) :
    memEq32Across f1 g1 p p = memEq32Across f2 g2 p p := by
  unfold memEq32Across
  rw [memReadU64_acc hF hp (by decide), memReadU64_acc hG hp (by decide),
    memReadU64_acc_off hF hp (c := 8) (by decide), memReadU64_acc_off hG hp (c := 8) (by decide),
    memReadU64_acc_off hF hp (c := 16) (by decide), memReadU64_acc_off hG hp (c := 16) (by decide),
    memReadU64_acc_off hF hp (c := 24) (by decide), memReadU64_acc_off hG hp (c := 24) (by decide)]

theorem infoInAcc_elim {info : CpiAccountInfo} (h : infoInAcc info = true) :
    ptrSpanInAcc info.keyPtr 32 = true ∧ ptrSpanInAcc (info.keyPtr - ABI.accKeyOffset) 88 = true ∧
    ptrSpanInAcc info.ownerPtr 32 = true ∧ ptrSpanInAcc info.lamportsPtr 16 = true ∧
    ptrSpanInAcc (info.lamportsPtr - 71) 72 = true ∧
    ptrSpanInAcc info.dataPtr info.dataLen.toNat = true ∧
    info.infoPtr.toNat + 24 ≤ ACC_MEM_LO.toNat := by
  unfold infoInAcc at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem info_in_acc {info : CpiAccountInfo} (hMem : info ∈ s2InvLit.infos) :
    infoInAcc info = true :=
  List.all_eq_true.mp s2_inv_ptrs_ok.2.1 info hMem

theorem memWriteU8_preserves {f1 f2 : Ptr → UInt8} {a p : Ptr} {v : UInt8}
    (h : f1 a = f2 a) : memWriteU8 f1 p v a = memWriteU8 f2 p v a := by
  unfold memWriteU8
  split
  · rfl
  · exact h

theorem memWriteU64_preserves {f1 f2 : Ptr → UInt8} {a p : Ptr} {v : UInt64}
    (h : f1 a = f2 a) : memWriteU64 f1 p v a = memWriteU64 f2 p v a := by
  unfold memWriteU64
  exact memWriteU8_preserves (memWriteU8_preserves (memWriteU8_preserves (memWriteU8_preserves
    (memWriteU8_preserves (memWriteU8_preserves (memWriteU8_preserves (memWriteU8_preserves h)))))))

theorem memPatchRange_eq_inside {f1 f2 srcM : Ptr → UInt8} {dst src a : Ptr} {n : Nat}
    (h : inSpanNat dst n a) :
    memPatchRange f1 srcM dst src n a = memPatchRange f2 srcM dst src n a := by
  unfold memPatchRange
  simp only [h.1, h.2, and_self, ↓reduceIte]

theorem memPatchRange_preserves {f1 f2 srcM : Ptr → UInt8} {a dst src : Ptr} {n : Nat}
    (h : f1 a = f2 a) : memPatchRange f1 srcM dst src n a = memPatchRange f2 srcM dst src n a := by
  unfold memPatchRange
  split
  · rfl
  · exact h

#print axioms memEq32Across_acc

end Percolator.Verify.TypedInsResolvedExitWitnessDepCongrU

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessDepCongrU."
