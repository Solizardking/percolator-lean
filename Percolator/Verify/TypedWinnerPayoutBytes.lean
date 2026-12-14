import Percolator.Verify.TypedDepositChain
import LeanSVM.Verify.Hygiene

/-!
Sparse `ByteArray` constructors and O(1) header/slot readback lemmas (`wSparse_read`,
`wPfl_hdr_eq`, `wPfl_flat`) for fast kernel-pure concrete fixture construction.
-/

namespace Percolator.Verify.TypedWinnerPayoutBytes

open LeanSVM LeanSVM.Verify LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs

def wSparse (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩

theorem wSparse_size (n : Nat) (cells : List (Nat × UInt8)) :
    (wSparse n cells).size = n := by
  simp [wSparse, ByteArray.size]

theorem wSparse_read (n : Nat) (cells : List (Nat × UInt8)) {i : Nat} (hi : i < n) :
    byteArrayRead (wSparse n cells) i = (cells.lookup i).getD 0 := by
  unfold byteArrayRead wSparse
  have hSz : (((List.range n).map fun k => (cells.lookup k).getD 0).toArray).size = n := by
    simp
  change (if h : i < (((List.range n).map fun k => (cells.lookup k).getD 0).toArray).size
    then (((List.range n).map fun k => (cells.lookup k).getD 0).toArray)[i]'h else 0) = _
  rw [dite_eq_left (hSz.symm ▸ hi)]
  simp [List.getElem_range]

def wU32 (off : Nat) (v : UInt32) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8),
   (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8)]

def wU64 (off : Nat) (v : UInt64) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8),
   (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8),
   (off + 4, (v >>> 32).toUInt8), (off + 5, (v >>> 40).toUInt8),
   (off + 6, (v >>> 48).toUInt8), (off + 7, (v >>> 56).toUInt8)]

def wPk (off : Nat) (k : Pubkey) : List (Nat × UInt8) :=
  wU64 off k.w0 ++ wU64 (off + 8) k.w1 ++ wU64 (off + 16) k.w2 ++ wU64 (off + 24) k.w3

theorem lookup_none_of_all_lt {cells : List (Nat × UInt8)} {k : Nat}
    (h : ∀ p ∈ cells, p.1 < k) : cells.lookup k = none := by
  induction cells with
  | nil => rfl
  | cons p rest ih =>
    have hp : p.1 < k := h p (List.mem_cons_self ..)
    have hne : (k == p.1) = false := beq_false_of_ne (Nat.ne_of_gt hp)
    simp only [List.lookup, hne]
    exact ih fun q hq => h q (List.mem_cons_of_mem p hq)

private theorem wU32_lt {off : Nat} {v : UInt32} {p : Nat × UInt8} (h : p ∈ wU32 off v) :
    p.1 < off + 4 := by
  simp only [wU32, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  all_goals omega

private theorem wU64_lt {off : Nat} {v : UInt64} {p : Nat × UInt8} (h : p ∈ wU64 off v) :
    p.1 < off + 8 := by
  simp only [wU64, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals omega

private theorem wPk_lt {off : Nat} {k : Pubkey} {p : Nat × UInt8} (h : p ∈ wPk off k) :
    p.1 < off + 32 := by
  simp only [wPk, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact Nat.lt_of_lt_of_le (wU64_lt h) (by omega)
  · exact Nat.lt_of_lt_of_le (wU64_lt h) (by omega)
  · exact Nat.lt_of_lt_of_le (wU64_lt h) (by omega)
  · exact Nat.lt_of_lt_of_le (wU64_lt h) (by omega)

def wPflCells (dexKey owner : Pubkey) (cap : UInt64) : List (Nat × UInt8) :=
  wU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
  wPk PortfolioHeader.dexOff.toNat dexKey ++
  wPk PortfolioHeader.ownerOff.toNat owner ++ wU64 PortfolioHeader.capitalOff.toNat cap

theorem wPflCells_lt (dexKey owner : Pubkey) (cap : UInt64) :
    ∀ p ∈ wPflCells dexKey owner cap, p.1 < 144 := by
  intro p hp
  simp only [wPflCells, List.mem_append] at hp
  rcases hp with ((h | h) | h) | h
  · exact Nat.lt_of_lt_of_le (wU32_lt h) (by decide)
  · exact Nat.lt_of_lt_of_le (wPk_lt h) (by decide)
  · exact Nat.lt_of_lt_of_le (wPk_lt h) (by decide)
  · exact Nat.lt_of_lt_of_le (wU64_lt h) (by decide)

theorem wByteArrayReadU32_congr {a b : ByteArray} {off : Nat}
    (h : ∀ j, j < 4 → byteArrayRead a (off + j) = byteArrayRead b (off + j)) :
    byteArrayReadU32 a off = byteArrayReadU32 b off := by
  unfold byteArrayReadU32
  have h0 : byteArrayRead a off = byteArrayRead b off := by simpa using h 0 (by decide)
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem wByteArrayReadU64_congr {a b : ByteArray} {off : Nat}
    (h : ∀ j, j < 8 → byteArrayRead a (off + j) = byteArrayRead b (off + j)) :
    byteArrayReadU64 a off = byteArrayReadU64 b off := by
  unfold byteArrayReadU64
  have w0 := wByteArrayReadU32_congr (a := a) (b := b) (off := off) fun j hj => h j (by omega)
  have w1 := wByteArrayReadU32_congr (a := a) (b := b) (off := off + 4) fun j hj =>
    Nat.add_assoc off 4 j ▸ h (4 + j) (by omega)
  rw [w0, w1]

theorem wByteArrayReadPubkey_congr {a b : ByteArray} {off : Nat}
    (h : ∀ j, j < 32 → byteArrayRead a (off + j) = byteArrayRead b (off + j)) :
    byteArrayReadPubkey a off = byteArrayReadPubkey b off := by
  unfold byteArrayReadPubkey
  have w0 := wByteArrayReadU64_congr (a := a) (b := b) (off := off) fun j hj => h j (by omega)
  have w1 := wByteArrayReadU64_congr (a := a) (b := b) (off := off + 8) fun j hj =>
    Nat.add_assoc off 8 j ▸ h (8 + j) (by omega)
  have w2 := wByteArrayReadU64_congr (a := a) (b := b) (off := off + 16) fun j hj =>
    Nat.add_assoc off 16 j ▸ h (16 + j) (by omega)
  have w3 := wByteArrayReadU64_congr (a := a) (b := b) (off := off + 24) fun j hj =>
    Nat.add_assoc off 24 j ▸ h (24 + j) (by omega)
  rw [w0, w1, w2, w3]

theorem wPfl_hdr_eq (dexKey owner : Pubkey) (cap : UInt64) :
    PortfolioHeader.readBytes (wSparse 976 (wPflCells dexKey owner cap)) =
      PortfolioHeader.readBytes (wSparse 144 (wPflCells dexKey owner cap)) := by
  have hB : ∀ off, off < 144 →
      byteArrayRead (wSparse 976 (wPflCells dexKey owner cap)) off =
      byteArrayRead (wSparse 144 (wPflCells dexKey owner cap)) off := fun off hoff => by
    rw [wSparse_read 976 _ (by omega), wSparse_read 144 _ hoff]
  have hu32 (off : Nat) (ho : off + 4 ≤ 144) :=
    wByteArrayReadU32_congr (a := wSparse 976 (wPflCells dexKey owner cap))
      (b := wSparse 144 (wPflCells dexKey owner cap)) (off := off) fun j hj => hB (off + j) (by omega)
  have hu64 (off : Nat) (ho : off + 8 ≤ 144) :=
    wByteArrayReadU64_congr (a := wSparse 976 (wPflCells dexKey owner cap))
      (b := wSparse 144 (wPflCells dexKey owner cap)) (off := off) fun j hj => hB (off + j) (by omega)
  have hpk (off : Nat) (ho : off + 32 ≤ 144) :=
    wByteArrayReadPubkey_congr (a := wSparse 976 (wPflCells dexKey owner cap))
      (b := wSparse 144 (wPflCells dexKey owner cap)) (off := off) fun j hj => hB (off + j) (by omega)
  unfold PortfolioHeader.readBytes
  rw [hu32 PortfolioHeader.magicOff.toNat (by decide), hB PortfolioHeader.legCountOff.toNat (by decide),
    hu64 PortfolioHeader.portfolioIdOff.toNat (by decide),
    hu64 PortfolioHeader.totalLockedMmOff.toNat (by decide),
    hpk PortfolioHeader.dexOff.toNat (by decide), hpk PortfolioHeader.ownerOff.toNat (by decide),
    hu64 PortfolioHeader.capitalOff.toNat (by decide), hu64 PortfolioHeader.totalMmOff.toNat (by decide),
    hu64 PortfolioHeader.totalImOff.toNat (by decide),
    hpk PortfolioHeader.matcherCtxOff.toNat (by decide)]

private theorem zeroLeg_of_replicate : Leg.readBytes (ByteArray.mk (Array.replicate 104 0)) = zeroLeg := by
  decide +kernel

theorem wPfl_flat (dexKey owner : Pubkey) (cap : UInt64) :
    ∀ j, j < 8 → portfolioLayout.readSlotBytes (wSparse 976 (wPflCells dexKey owner cap)) j = zeroLeg := by
  intro j hj
  have hSl : sliceBytes (wSparse 976 (wPflCells dexKey owner cap)) (144 + j * 104) 104 =
      ByteArray.mk (Array.replicate 104 0) := by
    apply ByteArray.ext
    apply Array.ext
    · simp [sliceBytes]
    · intro k hk1 hk2
      have hk : k < 104 := by simpa using hk2
      have hRead : byteArrayRead (wSparse 976 (wPflCells dexKey owner cap)) (144 + j * 104 + k) = 0 := by
        rw [wSparse_read 976 _ (by omega), lookup_none_of_all_lt]
        · rfl
        · intro p hp
          exact Nat.lt_of_lt_of_le (wPflCells_lt dexKey owner cap p hp) (by omega)
      simpa [sliceBytes, byteArrayRead, wSparse_size, show 144 + j * 104 + k < 976 by omega, hk] using hRead
  change Leg.readBytes (sliceBytes (wSparse 976 (wPflCells dexKey owner cap)) (144 + j * 104) 104) = zeroLeg
  rw [hSl]
  exact zeroLeg_of_replicate

#print axioms wPfl_hdr_eq
#print axioms wPfl_flat

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerPayoutBytes."

end Percolator.Verify.TypedWinnerPayoutBytes
