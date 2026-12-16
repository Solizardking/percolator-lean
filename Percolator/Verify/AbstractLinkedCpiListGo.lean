import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.Hygiene

/-!
Pointwise description of the committed linked-CPI writeback loop (Issue #176).

`commitCpiCalleeWritable` folds `commitOneCpiAccount` over the resolved infos. `writeback_at` reads that fold
at one address `x`: if `x` lies outside the patch ranges (`OutOf`) of every writable info other than the
`k`-th, the fold at `x` is the single commit of the `k`-th info over the original memory. It is stated for
an arbitrary info list.
-/
namespace Percolator.Verify.AbstractLinkedCpiListGo

open LeanSVM LeanSVM.Verify

/-- `x` is outside the five byte ranges a committed writeback of `info` can touch. -/
def OutOf (info : CpiAccountInfo) (x : UInt64) : Prop :=
  ¬ inSpanNat info.ownerPtr 32 x ∧ ¬ inSpanNat (info.infoPtr + 16) 8 x ∧
  ¬ inSpanNat (info.lamportsPtr + 8) 8 x ∧ ¬ inSpanNat info.dataPtr info.dataLen.toNat x ∧
  ¬ inSpan info.lamportsPtr 8 x

theorem one_outside (origMem : UInt64 → UInt8) (inv : CpiInvocation) (cs' : SvmState) (slotPtr : Ptr)
    (info : CpiAccountInfo) (curMem : UInt64 → UInt8) (x : UInt64)
    (hOut : cpiMetaAllowsWrite origMem inv info = true → OutOf info x) :
    commitOneCpiAccount origMem inv cs' slotPtr info curMem x = curMem x := by
  unfold commitOneCpiAccount
  cases hW : cpiMetaAllowsWrite origMem inv info with
  | false => simp
  | true =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hOut hW
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hNW
      rw [memWriteU64_outside _ info.lamportsPtr x _ (of_decide_eq_true hNW) h5,
        memPatchRange_outside _ _ _ _ _ _ h4, memPatchRange_outside _ _ _ _ _ _ h3,
        memPatchRange_outside _ _ _ _ _ _ h2, memPatchRange_outside _ _ _ _ _ _ h1]
    · rw [memPatchRange_outside _ _ _ _ _ _ h4, memPatchRange_outside _ _ _ _ _ _ h3,
        memPatchRange_outside _ _ _ _ _ _ h2, memPatchRange_outside _ _ _ _ _ _ h1]

private theorem patch_congr {b1 b2 src : UInt64 → UInt8} {dst sp : UInt64} {len : Nat} {x : UInt64}
    (h : b1 x = b2 x) : memPatchRange b1 src dst sp len x = memPatchRange b2 src dst sp len x := by
  unfold memPatchRange
  split
  · rfl
  · exact h

private theorem w8_congr {m1 m2 : UInt64 → UInt8} {p : UInt64} {v : UInt8} {x : UInt64} (h : m1 x = m2 x) :
    memWriteU8 m1 p v x = memWriteU8 m2 p v x := by
  unfold memWriteU8
  split
  · rfl
  · exact h

private theorem w64_congr {m1 m2 : UInt64 → UInt8} {p v x : UInt64} (h : m1 x = m2 x) :
    memWriteU64 m1 p v x = memWriteU64 m2 p v x := by
  unfold memWriteU64
  exact w8_congr (w8_congr (w8_congr (w8_congr (w8_congr (w8_congr (w8_congr (w8_congr h)))))))

/-- A single commit at `x` depends on the current memory only through its value at `x`. -/
theorem one_congr (origMem : UInt64 → UInt8) (inv : CpiInvocation) (cs' : SvmState) (slotPtr : Ptr)
    (info : CpiAccountInfo) {m1 m2 : UInt64 → UInt8} {x : UInt64} (h : m1 x = m2 x) :
    commitOneCpiAccount origMem inv cs' slotPtr info m1 x =
      commitOneCpiAccount origMem inv cs' slotPtr info m2 x := by
  unfold commitOneCpiAccount
  split
  · exact h
  · dsimp only
    split
    · exact w64_congr (patch_congr (patch_congr (patch_congr (patch_congr h))))
    · exact patch_congr (patch_congr (patch_congr (patch_congr h)))

theorem go_outside (origMem : UInt64 → UInt8) (inv : CpiInvocation) (allSpecs : List SerializedAccSpec)
    (cs' : SvmState) (x : UInt64) : ∀ (infos : List CpiAccountInfo) (idx : Nat)
      (specs : List SerializedAccSpec) (cur : UInt64 → UInt8),
      (∀ info ∈ infos, cpiMetaAllowsWrite origMem inv info = true → OutOf info x) →
      commitCpiCalleeWritableGo origMem inv allSpecs cs' idx infos specs cur x = cur x
  | [], _, specs, _, _ => by
    cases specs
    all_goals rfl
  | _ :: _, _, [], _, _ => rfl
  | info :: rest, idx, spec :: restS, cur, hOut => by
    unfold commitCpiCalleeWritableGo
    dsimp only
    rw [go_outside origMem inv allSpecs cs' x rest (idx + 1) restS _
      fun i hi => hOut i (List.mem_cons_of_mem info hi)]
    cases spec.isDup with
    | true => rfl
    | false => exact one_outside origMem inv cs' _ info cur x (hOut info List.mem_cons_self)

theorem go_at (origMem : UInt64 → UInt8) (inv : CpiInvocation) (allSpecs : List SerializedAccSpec)
    (cs' : SvmState) (x : UInt64) : ∀ (k : Nat) (infos : List CpiAccountInfo) (specs : List SerializedAccSpec)
      (idx : Nat) (cur : UInt64 → UInt8) (hk : k < infos.length) (hks : k < specs.length),
      (specs[k]'hks).isDup = false →
      (∀ j (hj : j < infos.length), j ≠ k → cpiMetaAllowsWrite origMem inv (infos[j]'hj) = true →
        OutOf (infos[j]'hj) x) →
      commitCpiCalleeWritableGo origMem inv allSpecs cs' idx infos specs cur x =
        commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO allSpecs (idx + k)) (infos[k]'hk) cur x
  | 0, info :: rest, spec :: restS, idx, cur, _, _, hNd, hOut => by
    unfold commitCpiCalleeWritableGo
    dsimp only
    rw [go_outside origMem inv allSpecs cs' x rest (idx + 1) restS _ fun i hi => by
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hi
      exact hOut (n + 1) (Nat.succ_lt_succ hn) (Nat.succ_ne_zero n)]
    have hNd' : spec.isDup = false := hNd
    simp only [hNd', Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.getElem_cons_zero]
  | k + 1, info :: rest, spec :: restS, idx, cur, hk, hks, hNd, hOut => by
    unfold commitCpiCalleeWritableGo
    dsimp only
    rw [go_at origMem inv allSpecs cs' x k rest restS (idx + 1) _ (Nat.lt_of_succ_lt_succ hk)
      (Nat.lt_of_succ_lt_succ hks) hNd fun j hj hjk =>
        hOut (j + 1) (Nat.succ_lt_succ hj) (fun h => hjk (Nat.succ.inj h))]
    rw [show idx + 1 + k = idx + (k + 1) by omega]
    apply one_congr
    cases spec.isDup with
    | true => rfl
    | false => exact one_outside origMem inv cs' _ info cur x (hOut 0 (Nat.zero_lt_succ _) (Nat.succ_ne_zero k).symm)

/-- **Pointwise Writeback**: at an address outside every other writable info's patch ranges, the committed
    writeback is the single commit of the `k`-th info over the original memory. -/
theorem writeback_at {origMem : UInt64 → UInt8} {inv : CpiInvocation} {cs' : SvmState} {x : UInt64}
    (hRes : resolveCpiInfos origMem inv = some inv.infos) {k : Nat} (hk : k < inv.infos.length)
    (hNd : ((cpiCalleeAccSpecs origMem inv)[k]'((cpiCalleeAccSpecs_length hRes).symm ▸ hk)).isDup = false)
    (hOut : ∀ j (hj : j < inv.infos.length), j ≠ k →
      cpiMetaAllowsWrite origMem inv (inv.infos[j]'hj) = true → OutOf (inv.infos[j]'hj) x) :
    commitCpiCalleeWritable origMem inv cs' x =
      commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) k)
        (inv.infos[k]'hk) origMem x := by
  have hSpecOf : cpiCalleeAccSpecs origMem inv = cpiCalleeAccSpecsOf origMem inv inv.infos := by
    simp [cpiCalleeAccSpecs, hRes]
  unfold commitCpiCalleeWritable
  rw [hRes]
  dsimp only
  have h := go_at origMem inv (cpiCalleeAccSpecsOf origMem inv inv.infos) cs' x k inv.infos
    (cpiCalleeAccSpecsOf origMem inv inv.infos) 0 origMem hk
    ((cpiCalleeAccSpecsOf_length origMem inv inv.infos).symm ▸ hk)
    (by simpa [hSpecOf] using hNd) hOut
  rw [Nat.zero_add] at h
  rw [h, hSpecOf]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpiListGo."
end Percolator.Verify.AbstractLinkedCpiListGo
