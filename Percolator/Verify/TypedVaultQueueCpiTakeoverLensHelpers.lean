import Percolator.Verify.TypedVaultQueueCpiLiqAllPost
import Percolator.Verify.TypedVaultQueueCpiTakeoverAuthHelpers
import Percolator.Verify.TypedVaultQueueCpiBind
import LeanSVM.Verify.Hygiene

/-!
Helper lemmas (`u8_of_readU64_eq`, `commitGo_preserves_len_of_layout`) for lifting
`core_liquidate_all_lens_pres` through `commitCpiCalleeWritable`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiTakeoverLensHelpers

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core
open Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedInsCpiNonVacuity
open Percolator.Verify.TypedAuthenticCorePoolCpi
open Percolator.Verify.TypedVaultQueueCpiGeom Percolator.Verify.TypedVaultQueueCpiBind
open Percolator.Verify.TypedVaultQueueCpiTakeoverAuthHelpers

private theorem u32_of_pack64 {a b c d : UInt32}
    (h : (a.toUInt64 ||| b.toUInt64 <<< 32) = (c.toUInt64 ||| d.toUInt64 <<< 32)) :
    a = c ∧ b = d := by
  have h1 : ∀ (x y : UInt32), (x.toUInt64 ||| y.toUInt64 <<< 32).toUInt32 = x := fun x y => by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  have h2 : ∀ (x y : UInt32), ((x.toUInt64 ||| y.toUInt64 <<< 32) >>> 32).toUInt32 = y := fun x y => by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show 32 + i < 64 from by omega,
      show ¬ (32 + i < 32) from by omega, show 32 + i - 32 = i from by omega]
  exact ⟨by have := congrArg UInt64.toUInt32 h
            rwa [h1, h1] at this,
    by have := congrArg (fun v : UInt64 => (v >>> 32).toUInt32) h
       rwa [h2, h2] at this⟩

private theorem u8_of_pack32 {a0 a1 a2 a3 b0 b1 b2 b3 : UInt8}
    (h : (a0.toUInt32 ||| a1.toUInt32 <<< 8 ||| a2.toUInt32 <<< 16 ||| a3.toUInt32 <<< 24) =
      (b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24)) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have hB (x0 x1 x2 x3 : UInt8) (k : Nat) (hk : k < 4) :
      ((x0.toUInt32 ||| x1.toUInt32 <<< 8 ||| x2.toUInt32 <<< 16 ||| x3.toUInt32 <<< 24) >>>
        UInt32.ofNat (8 * k)).toUInt8 =
      match k with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3 := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        simp
  refine ⟨by have := congrArg (fun v : UInt32 => (v >>> UInt32.ofNat (8 * 0)).toUInt8) h
             simpa only [hB _ _ _ _ 0 (by decide)] using this,
    by have := congrArg (fun v : UInt32 => (v >>> UInt32.ofNat (8 * 1)).toUInt8) h
       simpa only [hB _ _ _ _ 1 (by decide)] using this,
    by have := congrArg (fun v : UInt32 => (v >>> UInt32.ofNat (8 * 2)).toUInt8) h
       simpa only [hB _ _ _ _ 2 (by decide)] using this,
    by have := congrArg (fun v : UInt32 => (v >>> UInt32.ofNat (8 * 3)).toUInt8) h
       simpa only [hB _ _ _ _ 3 (by decide)] using this⟩

theorem u8_of_readU64_eq {s1 s2 : SvmState} {p1 p2 : Ptr}
    (h : s1.readU64 p1 = s2.readU64 p2) {off : Nat} (hOff : off < 8) :
    s1.mem (p1 + UInt64.ofNat off) = s2.mem (p2 + UInt64.ofNat off) := by
  unfold SvmState.readU64 at h
  dsimp only at h
  obtain ⟨hLo, hHi⟩ := u32_of_pack64 h
  unfold SvmState.readU32 at hLo hHi
  dsimp only at hLo hHi
  obtain ⟨e0, e1, e2, e3⟩ := u8_of_pack32 hLo
  obtain ⟨e4, e5, e6, e7⟩ := u8_of_pack32 hHi
  match off, hOff with
  | 0, _ => simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using e0
  | 1, _ => exact e1
  | 2, _ => exact e2
  | 3, _ => exact e3
  | 4, _ => exact e4
  | 5, _ => simpa only [u64_add_assoc, show (4 : UInt64) + 1 = UInt64.ofNat 5 from rfl] using e5
  | 6, _ => simpa only [u64_add_assoc, show (4 : UInt64) + 2 = UInt64.ofNat 6 from rfl] using e6
  | 7, _ => simpa only [u64_add_assoc, show (4 : UInt64) + 3 = UInt64.ofNat 7 from rfl] using e7

theorem commitGo_preserves_len_of_layout {ι : Type} [DecidableEq ι]
    {L : OriginalSlotLayout ι} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {allSpecs : List SerializedAccSpec} {cs cs' : SvmState}
    (hv : ValidSerializedInput cs ACC_MEM_LO allSpecs 10)
    (hAllLens : ∀ (k : Nat) (hk : k < allSpecs.length), (allSpecs[k]'hk).isDup = false →
      ∀ off < 8, cs'.mem (accPtr ACC_MEM_LO allSpecs k + ABI.accDataLenOffset + UInt64.ofNat off) =
        cs.mem (accPtr ACC_MEM_LO allSpecs k + ABI.accDataLenOffset + UInt64.ofNat off))
    (hLenAt : ∀ (k : Nat) (hk : k < allSpecs.length) (info : CpiAccountInfo),
      info ∈ inv.infos → (allSpecs[k]'hk).isDup = false → (allSpecs[k]'hk).dataLen = info.dataLen →
      ∀ off < 8, cs.mem (accPtr ACC_MEM_LO allSpecs k + ABI.accDataLenOffset + UInt64.ofNat off) =
        mem (info.lamportsPtr + 8 + UInt64.ofNat off))
    (i : ι) (off : Nat) (hOff : off < 8) :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (specs : List SerializedAccSpec) (cur : UInt64 → UInt8),
      (∀ (j : Nat) (hj : j < infos.length) (hjs : j < specs.length),
        infos[j]'hj ∈ inv.infos ∧
        ∃ hIdx : idx + j < allSpecs.length, specs[j]'hjs = allSpecs[idx + j]'hIdx ∧
        ∃ k, L.Binds (infos[j]'hj) k ∧ (infos[j]'hj).dataLen.toNat ≤ L.origLen k ∧
          ((specs[j]'hjs).isDup = false → (allSpecs[idx + j]'hIdx).dataLen = (infos[j]'hj).dataLen)) →
      cur (L.lamportsPtr i + 8 + UInt64.ofNat off) = mem (L.lamportsPtr i + 8 + UInt64.ofNat off) →
      commitCpiCalleeWritableGo mem inv allSpecs cs' idx infos specs cur
        (L.lamportsPtr i + 8 + UInt64.ofNat off) = mem (L.lamportsPtr i + 8 + UInt64.ofNat off)
  | _, [], _, _, _, hCur => hCur
  | _, _ :: _, [], _, _, hCur => hCur
  | idx, info :: rI, spec :: rS, cur, hBind, hCur => by
    unfold commitCpiCalleeWritableGo
    apply commitGo_preserves_len_of_layout hv hAllLens hLenAt i off hOff (idx + 1) rI rS _
    · intro j hj hjs
      have h := hBind (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjs)
      simpa only [show idx + (j + 1) = idx + 1 + j by omega, List.getElem_cons_succ] using h
    · cases hD : spec.isDup
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hIn, hIdxLt, hSpEq, k, hBk, hLenLe, hDataEq⟩ :=
          hBind 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        simp only [Nat.add_zero, List.getElem_cons_zero] at hIn hIdxLt hSpEq hBk hLenLe hDataEq
        obtain ⟨_, hBkOwn, hBkLam, hBkData, hBkInfEnd⟩ := hBk
        have hNd : (allSpecs[idx]'hIdxLt).isDup = false := hSpEq ▸ hD
        have hFi := L.fits i
        have hFk := L.fits k
        have hLi := L.lamportsPtr_toNat i
        have hLk := L.lamportsPtr_toNat k
        have hDi := L.dataPtr_toNat i
        have hDk := L.dataPtr_toNat k
        have hOi := L.ownerPtr_toNat i
        have hOk := L.ownerPtr_toNat k
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hLenNW : (L.lamportsPtr i + 8).toNat + 8 ≤ 2 ^ 64 := by
          rw [u64_add_toNat_noWrap (by omega), h8]
          omega
        by_cases hEq : k = i
        · subst hEq
          cases hAw : cpiMetaAllowsWrite mem inv info
          · unfold commitOneCpiAccount
            simp only [hAw, Bool.not_false, ↓reduceIte]
            exact hCur
          · have hL8L : spansDisjoint (info.lamportsPtr + 8) 8 info.lamportsPtr 8 := by
              rw [hBkLam]
              unfold spansDisjoint
              rw [u64_add_toNat_noWrap (by omega), h8]
              exact Or.inr (by omega)
            have hL8D : spansDisjoint (info.lamportsPtr + 8) 8 info.dataPtr info.dataLen := by
              rw [hBkLam, hBkData]
              unfold spansDisjoint
              rw [u64_add_toNat_noWrap (by omega), h8]
              exact Or.inl (by omega)
            rw [← hBkLam]
            rw [commitOne_at_len hAw hOff (hBkLam.symm ▸ hLenNW) hL8L hL8D]
            exact (hAllLens idx hIdxLt hNd off hOff).trans (hLenAt idx hIdxLt info hIn hNd (hDataEq hD) off hOff)
        · have hDisj := L.disjoint k i hEq
          have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
          have hAbvI := L.above i
          have hL8 : (L.lamportsPtr i + 8).toNat = (L.slotPtr i).toNat + 80 := by
            rw [u64_add_toNat_noWrap (by omega), h8]
            omega
          have hX : (L.lamportsPtr i + 8 + UInt64.ofNat off).toNat = (L.slotPtr i).toNat + 80 + off := by
            rw [u64_add_ofNat_toNat_noWrap (by omega), hL8]
          have hOut := commitOne_outside (mem := mem) (inv := inv) (cs' := cs')
            (slotPtr := accPtr ACC_MEM_LO allSpecs idx) (info := info) (cur := cur)
            (x := L.lamportsPtr i + 8 + UInt64.ofNat off)
            (by rw [hBkLam]
                unfold inSpan
                omega)
            (by rw [hBkData]
                unfold inSpanNat
                omega)
            (by unfold inSpanNat
                omega)
            (by rw [hBkLam]
                unfold inSpanNat
                rw [u64_add_toNat_noWrap (by omega), h8]
                omega)
            (by rw [hBkOwn]
                unfold inSpanNat
                omega)
          exact hOut.trans hCur
      · simp only [↓reduceIte]
        exact hCur

end Percolator.Verify.TypedVaultQueueCpiTakeoverLensHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiTakeoverLensHelpers."
