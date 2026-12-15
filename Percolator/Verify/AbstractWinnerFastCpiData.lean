import Percolator.Verify.AbstractWinnerFastCpiTail
import LeanSVM.Verify.Hygiene

/-!
O(1) symbolic `fastSerializeMem` data-readback bridge (`fastSerialize23_dataEq`) for slots 3, 5,
and 7 of `mkDpairs23 ++ rest` (shared by Issues #172 & #173).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerFastCpiData

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WitnessAuto
open Percolator Percolator.Verify.AbstractWinnerFrontedFixture

private theorem fastRead23_slot_eq {ps : List BufPiece} {sz : Nat} {spc : SerializedAccSpec}
    (hNd : spc.isDup = false) {k : Fin sz} :
    fastSlotByte spc ps sz (88 + k.val) = readPieces ps k.val := by
  unfold fastSlotByte
  have hk := k.isLt
  simp only [hNd, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
    show ¬ (88 + k.val = 0) by omega, show ¬ (88 + k.val = 1) by omega,
    show ¬ (88 + k.val = 2) by omega, show ¬ (88 + k.val = 3) by omega,
    show ¬ (88 + k.val < 8) by omega, show ¬ (88 + k.val < 40) by omega,
    show ¬ (88 + k.val < 72) by omega, show ¬ (88 + k.val < 80) by omega,
    show ¬ (88 + k.val < 88) by omega, show 88 + k.val < 88 + sz by omega,
    Nat.add_sub_cancel_left]

theorem fastSerialize23_dataEq (dexP takerP lpP ctxP mktP : List BufPiece)
    (rest : List (List BufPiece × Nat × SerializedAccSpec)) (specsLen totAccs : Nat)
    (ix : ByteArray) (hTot : 87128 ≤ totAccs) :
    (∀ k : Fin 1856, fastSerializeMem (mkDpairs23 dexP takerP lpP ctxP mktP ++ rest) specsLen totAccs
      ix fProgId (ACC_MEM_LO + 53864 + UInt64.ofNat k.val) = readPieces ctxP k.val) ∧
    (∀ k : Fin 32, fastSerializeMem (mkDpairs23 dexP takerP lpP ctxP mktP ++ rest) specsLen totAccs
      ix fProgId (ACC_MEM_LO + 76856 + UInt64.ofNat k.val) = readPieces fFeedPieces k.val) ∧
    (∀ k : Fin 976, fastSerializeMem (mkDpairs23 dexP takerP lpP ctxP mktP ++ rest) specsLen totAccs
      ix fProgId (ACC_MEM_LO + 32216 + UInt64.ofNat k.val) = readPieces lpP k.val) := by
  have kp (ps : List BufPiece) (sz : Nat) (spc : SerializedAccSpec)
      (tl : List (List BufPiece × Nat × SerializedAccSpec)) (r : Nat) (hy : r < spc.stride.toNat) :
      fastReadAccsMem r ((ps, sz, spc) :: tl) = fastSlotByte spc ps sz r :=
    (fastReadAccsMem.eq_2 r ps sz spc tl).trans (ite_eq_left_of_eq_true _ _ (eq_true hy))
  have sk (ps : List BufPiece) (sz : Nat) (spc : SerializedAccSpec)
      (tl : List (List BufPiece × Nat × SerializedAccSpec)) (r : Nat) (hn : ¬ r < spc.stride.toNat) :
      fastReadAccsMem r ((ps, sz, spc) :: tl) = fastReadAccsMem (r - spc.stride.toNat) tl :=
    (fastReadAccsMem.eq_2 r ps sz spc tl).trans (ite_eq_right_of_eq_false _ _ (eq_false hn))
  have st0 : fSpec0.stride.toNat = 10472 := by decide
  have st1 : fSpec1.stride.toNat = 11312 := by decide
  have st2 : fSpec2.stride.toNat = 10336 := by decide
  have st3 : fSpec3.stride.toNat = 11312 := by decide
  have st4 : fSpec4.stride.toNat = 10336 := by decide
  have st5 : fSpec5.stride.toNat = 12192 := by decide
  have st6 : fSpec6.stride.toNat = 10800 := by decide
  have st7 : fSpec7.stride.toNat = 10368 := by decide
  have step (base : UInt64) (off sz : Nat) (f : Fin sz → UInt8)
      (hOff : (ACC_MEM_LO + base).toNat = ACC_MEM_LO.toNat + off + 8)
      (hNw : (ACC_MEM_LO + base).toNat + sz < 2 ^ 64 ∧ off + sz < 87128)
      (hRd : ∀ k : Fin sz, fastReadAccsMem (off + k.val)
        (mkDpairs23 dexP takerP lpP ctxP mktP ++ rest) = f k) (k : Fin sz) :
      fastSerializeMem (mkDpairs23 dexP takerP lpP ctxP mktP ++ rest) specsLen totAccs
        ix fProgId (ACC_MEM_LO + base + UInt64.ofNat k.val) = f k := by
    have hk := k.isLt
    unfold fastSerializeMem
    rw [u64_add_ofNat_toNat_noWrap (by omega), hOff]
    simp only [show ¬ (ACC_MEM_LO.toNat + off + 8 + k.val < ACC_MEM_LO.toNat) by omega, ↓reduceIte,
      show ¬ (ACC_MEM_LO.toNat + off + 8 + k.val - ACC_MEM_LO.toNat < 8) by omega,
      show ACC_MEM_LO.toNat + off + 8 + k.val - ACC_MEM_LO.toNat < 8 + totAccs by omega]
    simpa [show ACC_MEM_LO.toNat + off + 8 + k.val - ACC_MEM_LO.toNat - 8 = off + k.val by omega]
      using hRd k
  refine ⟨step 53864 53856 1856 _ (by decide) ⟨by decide, by decide⟩ (fun k => by
      have hk := k.isLt
      simp only [mkDpairs23, List.cons_append]
      rw [sk _ _ _ _ _ (by omega), st0, sk _ _ _ _ _ (by omega), st1, sk _ _ _ _ _ (by omega), st2,
        sk _ _ _ _ _ (by omega), st3, sk _ _ _ _ _ (by omega), st4, kp _ _ _ _ _ (by
          rw [st5]
          omega)]
      simpa [show 53856 + k.val - 10472 - 11312 - 10336 - 11312 - 10336 = 88 + k.val by omega] using
        fastRead23_slot_eq (ps := ctxP) (sz := 1856) (spc := fSpec5) rfl),
    step 76856 76848 32 _ (by decide) ⟨by decide, by decide⟩ (fun k => by
      have hk := k.isLt
      simp only [mkDpairs23, List.cons_append]
      rw [sk _ _ _ _ _ (by omega), st0, sk _ _ _ _ _ (by omega), st1, sk _ _ _ _ _ (by omega), st2,
        sk _ _ _ _ _ (by omega), st3, sk _ _ _ _ _ (by omega), st4, sk _ _ _ _ _ (by omega), st5,
        sk _ _ _ _ _ (by omega), st6, kp _ _ _ _ _ (by
          rw [st7]
          omega)]
      simpa [show 76848 + k.val - 10472 - 11312 - 10336 - 11312 - 10336 - 12192 - 10800 = 88 + k.val by
        omega] using fastRead23_slot_eq (ps := fFeedPieces) (sz := 32) (spc := fSpec7) rfl),
    step 32216 32208 976 _ (by decide) ⟨by decide, by decide⟩ (fun k => by
      have hk := k.isLt
      simp only [mkDpairs23, List.cons_append]
      rw [sk _ _ _ _ _ (by omega), st0, sk _ _ _ _ _ (by omega), st1, sk _ _ _ _ _ (by omega), st2,
        kp _ _ _ _ _ (by
          rw [st3]
          omega)]
      simpa [show 32208 + k.val - 10472 - 11312 - 10336 = 88 + k.val by omega] using
        fastRead23_slot_eq (ps := lpP) (sz := 976) (spc := fSpec3) rfl)⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerFastCpiData."

end Percolator.Verify.AbstractWinnerFastCpiData
