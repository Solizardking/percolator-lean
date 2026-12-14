import Percolator.Verify.TypedInsResolvedExitWitnessDepPre
import LeanSVM.Verify.Hygiene

/-!
# Concrete Stage 2b-i: Flat Memory Helpers for LP B `Deposit(1000)` (Issue #163)

Proves `s2_fast_eq_flat_outside` (account memory agrees with `s2FlatMem` outside the 6
`depWrites` fields) and `wr64_span_eq`/`wr32_span_eq` (each `depWrites` store matches `s2FlatMem`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessDepFlat

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.WitnessAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessHelper
open Percolator.Verify.TypedInsResolvedExitWitnessDepPre

private theorem fastSlotByte_eq_of_pieces (spec : SerializedAccSpec) (ps1 ps2 : List BufPiece)
    (sz off : Nat) (h : 88 ≤ off → off < 88 + sz → readPieces ps1 (off - 88) = readPieces ps2 (off - 88)) :
    fastSlotByte spec ps1 sz off = fastSlotByte spec ps2 sz off := by
  unfold fastSlotByte
  by_cases h0 : spec.isDup = true
  · simp [h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (off == 0) = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (off == 1) = true
      · simp [h2]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (off == 2) = true
        · simp [h3]
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : (off == 3) = true
          · simp [h4]
          · simp only [h4, Bool.false_eq_true, ↓reduceIte]
            by_cases h5 : off < 8
            · simp [h5]
            · simp only [h5, ↓reduceIte]
              by_cases h6 : off < 40
              · simp [h6]
              · simp only [h6, ↓reduceIte]
                by_cases h7 : off < 72
                · simp [h7]
                · simp only [h7, ↓reduceIte]
                  by_cases h8 : off < 80
                  · simp [h8]
                  · simp only [h8, ↓reduceIte]
                    by_cases h9 : off < 88
                    · simp [h9]
                    · simp only [h9, ↓reduceIte]
                      by_cases h10 : off < 88 + sz
                      · simp only [h10, ↓reduceIte]
                        exact h (by omega) h10
                      · simp [h10]

theorem s2_fast_eq_flat_outside (a : Ptr) (hAcc : ACC_MEM_LO.toNat ≤ a.toNat)
    (h0 : ¬ inSpan (dataPtr (s2A 0) + InsPoolOff.totalShares) 8 a)
    (h1 : ¬ inSpan (dataPtr (s2A 1) + InsRecOff.shares) 8 a)
    (h2 : ¬ inSpan (dataPtr (s2A 1) + InsRecOff.lastDepositSlot) 8 a)
    (h3 : ¬ inSpan (dataPtr (s2A 1) + InsRecOff.lastDepositBucket) 4 a)
    (h4 : ¬ inSpan (dataPtr (s2A 1) + InsRecOff.startSlot) 8 a)
    (h5 : ¬ inSpan (dataPtr (s2A 1) + InsRecOff.minShares) 8 a) :
    s2Fast.mem a = s2FlatMem a := by
  have hS0 : ∀ k : Fin 168, ¬ (16 ≤ k.val ∧ k.val < 24) →
      readPieces (rPoolPieces 0 1 3000) k.val = readPieces (rPoolPieces 0 1 4000) k.val := by
    decide +kernel
  have hS1 : ∀ k : Fin 136, ¬ (4 ≤ k.val ∧ k.val < 8) → ¬ (8 ≤ k.val ∧ k.val < 16) →
      ¬ (80 ≤ k.val ∧ k.val < 88) → ¬ (104 ≤ k.val ∧ k.val < 112) →
      ¬ (128 ≤ k.val ∧ k.val < 136) →
      readPieces rRecB0Pieces k.val = readPieces rRecBDepPieces k.val := by decide +kernel
  unfold s2FlatMem
  simp only [hAcc, ↓reduceIte]
  change fastSerializeMem s2Dpairs 10 (totalAccsBytes s2Specs) rIxDep fModProg a =
    fastSerializeMem s2PostPreDpairs 10 (totalAccsBytes s2Specs) rIxDep fModProg a
  unfold fastSerializeMem
  simp only [show ¬ (a.toNat < ACC_MEM_LO.toNat) by omega, ↓reduceIte]
  split
  · rfl
  · split
    · unfold s2Dpairs s2PostPreDpairs fastReadAccsMem
      split
      · apply fastSlotByte_eq_of_pieces
        intro hGe hLt
        apply hS0 ⟨a.toNat - ACC_MEM_LO.toNat - 8 - 88, by omega⟩
        intro hIn
        dsimp only at hIn
        apply h0
        unfold inSpan
        have hB : (dataPtr (s2A 0) + InsPoolOff.totalShares).toNat =
            ACC_MEM_LO.toNat + 8 + 88 + 16 := by decide
        have : (8 : UInt64).toNat = 8 := rfl
        omega
      · unfold fastReadAccsMem
        split
        · apply fastSlotByte_eq_of_pieces
          intro hGe hLt
          have hSt0 : (mkSpec fInsPool fModProg false true false 168).stride.toNat =
              (s2A 1).toNat - (ACC_MEM_LO.toNat + 8) := by decide
          have hLe : ACC_MEM_LO.toNat + 8 ≤ (s2A 1).toNat := by decide
          apply hS1 ⟨_, by omega⟩
          · intro hIn
            dsimp only at hIn
            apply h3
            unfold inSpan
            have hB : (dataPtr (s2A 1) + InsRecOff.lastDepositBucket).toNat =
                (s2A 1).toNat + 88 + 4 := by decide
            have : (4 : UInt64).toNat = 4 := rfl
            omega
          · intro hIn
            dsimp only at hIn
            apply h1
            unfold inSpan
            have hB : (dataPtr (s2A 1) + InsRecOff.shares).toNat =
                (s2A 1).toNat + 88 + 8 := by decide
            have : (8 : UInt64).toNat = 8 := rfl
            omega
          · intro hIn
            dsimp only at hIn
            apply h2
            unfold inSpan
            have hB : (dataPtr (s2A 1) + InsRecOff.lastDepositSlot).toNat =
                (s2A 1).toNat + 88 + 80 := by decide
            have : (8 : UInt64).toNat = 8 := rfl
            omega
          · intro hIn
            dsimp only at hIn
            apply h4
            unfold inSpan
            have hB : (dataPtr (s2A 1) + InsRecOff.startSlot).toNat =
                (s2A 1).toNat + 88 + 104 := by decide
            have : (8 : UInt64).toNat = 8 := rfl
            omega
          · intro hIn
            dsimp only at hIn
            apply h5
            unfold inSpan
            have hB : (dataPtr (s2A 1) + InsRecOff.minShares).toNat =
                (s2A 1).toNat + 88 + 128 := by decide
            have : (8 : UInt64).toNat = 8 := rfl
            omega
        · rfl
    · rfl

def zeroSvm : SvmState := { mem := fun _ => 0, cpiHandler := fun m _ => (0, m) }

theorem wr64_span_eq (u : SvmState) (p a v : UInt64) (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hIn : inSpan p 8 a)
    (hFlat : ∀ k : Fin 8,
      (zeroSvm.writeU64 p v).mem (p + UInt64.ofNat k.val) =
        s2FlatMem (p + UInt64.ofNat k.val)) :
    (u.writeU64 p v).mem a = s2FlatMem a := by
  unfold inSpan at hIn
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hk : a.toNat - p.toNat < 8 := by omega
  have hEq : a = p + UInt64.ofNat (a.toNat - p.toNat) :=
    UInt64.toNat_inj.mp (by rw [u64_add_ofNat_toNat_noWrap (by omega)]
                            omega)
  rw [hEq, ← hFlat ⟨a.toNat - p.toNat, hk⟩]
  generalize hkVal : a.toNat - p.toNat = k at hk ⊢
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  match k, hk with
  | 0, _ =>
    simp only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat, UInt64.add_zero,
      beq_self_eq_true, ↓reduceIte]
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat,
      beq_self_eq_true, ↓reduceIte]

theorem wr32_span_eq (u : SvmState) (p a : UInt64) (v : UInt32) (hNW : p.toNat + 4 ≤ 2 ^ 64)
    (hIn : inSpan p 4 a)
    (hFlat : ∀ k : Fin 4,
      (zeroSvm.writeU32 p v).mem (p + UInt64.ofNat k.val) =
        s2FlatMem (p + UInt64.ofNat k.val)) :
    (u.writeU32 p v).mem a = s2FlatMem a := by
  unfold inSpan at hIn
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hk : a.toNat - p.toNat < 4 := by omega
  have hEq : a = p + UInt64.ofNat (a.toNat - p.toNat) :=
    UInt64.toNat_inj.mp (by rw [u64_add_ofNat_toNat_noWrap (by omega)]
                            omega)
  rw [hEq, ← hFlat ⟨a.toNat - p.toNat, hk⟩]
  generalize hkVal : a.toNat - p.toNat = k at hk ⊢
  unfold SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  match k, hk with
  | 0, _ =>
    simp only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat, UInt64.add_zero,
      beq_self_eq_true, ↓reduceIte]
  | 1, _ | 2, _ | 3, _ =>
    simp only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceOfNat,
      beq_self_eq_true, ↓reduceIte]

private def checkWr64 (p v : UInt64) : Bool :=
  (List.range 8).all fun k =>
    (zeroSvm.writeU64 p v).mem (p + UInt64.ofNat k) == s2FlatMem (p + UInt64.ofNat k)

private def checkWr32 (p : UInt64) (v : UInt32) : Bool :=
  (List.range 4).all fun k =>
    (zeroSvm.writeU32 p v).mem (p + UInt64.ofNat k) == s2FlatMem (p + UInt64.ofNat k)

private theorem checkWr64_spec {p v : UInt64} (h : checkWr64 p v = true) :
    ∀ k : Fin 8, (zeroSvm.writeU64 p v).mem (p + UInt64.ofNat k.val) = s2FlatMem (p + UInt64.ofNat k.val) :=
  fun k => eq_of_beq (List.all_eq_true.mp h k.val (List.mem_range.mpr k.isLt))

private theorem checkWr32_spec {p : UInt64} {v : UInt32} (h : checkWr32 p v = true) :
    ∀ k : Fin 4, (zeroSvm.writeU32 p v).mem (p + UInt64.ofNat k.val) = s2FlatMem (p + UInt64.ofNat k.val) :=
  fun k => eq_of_beq (List.all_eq_true.mp h k.val (List.mem_range.mpr k.isLt))

private theorem s2_wr_flat_bool :
    (checkWr64 (dataPtr (s2A 1) + InsRecOff.minShares) 1000 &&
     checkWr64 (dataPtr (s2A 1) + InsRecOff.startSlot) 2900 &&
     checkWr64 (dataPtr (s2A 1) + InsRecOff.lastDepositSlot) 2900 &&
     checkWr32 (dataPtr (s2A 1) + InsRecOff.lastDepositBucket)
       ((((2900 : UInt64) >>> 4) &&& 0xFFFFFFFF).toUInt32) &&
     checkWr64 (dataPtr (s2A 1) + InsRecOff.shares) 2000 &&
     checkWr64 (dataPtr (s2A 0) + InsPoolOff.totalShares) 4000) = true := by
  decide +kernel

theorem s2_acc6_mem_eq (sC : SvmState)
    (hMemC : ∀ a, STACK_MEM_HI.toNat ≤ a.toNat → sC.mem a = s2Fast.mem a)
    (a : Ptr) (hAcc : ACC_MEM_LO.toNat ≤ a.toNat) :
    ((((((sC.writeU64 (dataPtr (s2A 0) + InsPoolOff.totalShares) 4000).writeU64
      (dataPtr (s2A 1) + InsRecOff.shares) 2000).writeU32
      (dataPtr (s2A 1) + InsRecOff.lastDepositBucket)
      ((((2900 : UInt64) >>> 4) &&& 0xFFFFFFFF).toUInt32)).writeU64
      (dataPtr (s2A 1) + InsRecOff.lastDepositSlot) 2900).writeU64
      (dataPtr (s2A 1) + InsRecOff.startSlot) 2900).writeU64
      (dataPtr (s2A 1) + InsRecOff.minShares) 1000).mem a = s2FlatMem a := by
  have hB := s2_wr_flat_bool
  simp only [Bool.and_eq_true] at hB
  by_cases h5 : inSpan (dataPtr (s2A 1) + InsRecOff.minShares) 8 a
  · exact wr64_span_eq _ (dataPtr (s2A 1) + InsRecOff.minShares) a 1000 (by decide) h5 (checkWr64_spec hB.1.1.1.1.1)
  · rw [mem_writeU64_outside_span _ (dataPtr (s2A 1) + InsRecOff.minShares) a _ (by decide) h5]
    by_cases h4 : inSpan (dataPtr (s2A 1) + InsRecOff.startSlot) 8 a
    · exact wr64_span_eq _ (dataPtr (s2A 1) + InsRecOff.startSlot) a 2900 (by decide) h4 (checkWr64_spec hB.1.1.1.1.2)
    · rw [mem_writeU64_outside_span _ (dataPtr (s2A 1) + InsRecOff.startSlot) a _ (by decide) h4]
      by_cases h2 : inSpan (dataPtr (s2A 1) + InsRecOff.lastDepositSlot) 8 a
      · exact wr64_span_eq _ (dataPtr (s2A 1) + InsRecOff.lastDepositSlot) a 2900
          (by decide) h2 (checkWr64_spec hB.1.1.1.2)
      · rw [mem_writeU64_outside_span _ (dataPtr (s2A 1) + InsRecOff.lastDepositSlot) a _ (by decide) h2]
        by_cases h3 : inSpan (dataPtr (s2A 1) + InsRecOff.lastDepositBucket) 4 a
        · exact wr32_span_eq _ (dataPtr (s2A 1) + InsRecOff.lastDepositBucket) a
            ((((2900 : UInt64) >>> 4) &&& 0xFFFFFFFF).toUInt32) (by decide) h3 (checkWr32_spec hB.1.1.2)
        · rw [mem_writeU32_outside _ (dataPtr (s2A 1) + InsRecOff.lastDepositBucket) a _ (by decide) h3]
          by_cases h1 : inSpan (dataPtr (s2A 1) + InsRecOff.shares) 8 a
          · exact wr64_span_eq _ (dataPtr (s2A 1) + InsRecOff.shares) a 2000 (by decide) h1 (checkWr64_spec hB.1.2)
          · rw [mem_writeU64_outside_span _ (dataPtr (s2A 1) + InsRecOff.shares) a _ (by decide) h1]
            by_cases h0 : inSpan (dataPtr (s2A 0) + InsPoolOff.totalShares) 8 a
            · exact wr64_span_eq _ (dataPtr (s2A 0) + InsPoolOff.totalShares) a 4000
                (by decide) h0 (checkWr64_spec hB.2)
            · rw [mem_writeU64_outside_span _ (dataPtr (s2A 0) + InsPoolOff.totalShares) a _ (by decide) h0]
              have hGe : STACK_MEM_HI.toNat ≤ a.toNat := by
                have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
                omega
              rw [hMemC a hGe]
              exact s2_fast_eq_flat_outside a hAcc h0 h1 h2 h3 h4 h5

#print axioms s2_acc6_mem_eq

end Percolator.Verify.TypedInsResolvedExitWitnessDepFlat

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessDepFlat."
