import Percolator.Verify.TypedWinnerPayoutBytes
import LeanSVM.Verify.Hygiene

/-!
O(1) sparse byte-array readback helpers for single-leg portfolios (`bPfl1Data`, slot 0 populated,
slots `1..7` equal to `zeroLeg`), avoiding kernel unfolding of 976-byte arrays.
-/

namespace Percolator.Verify.TypedPfl1Bytes

open LeanSVM LeanSVM.Verify LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWinnerPayoutSetup Percolator.Verify.TypedWinnerPayoutBytes

def bLegCells (base : Nat) (mkt : Pubkey) (side : UInt8)
    (rawBasis entryK lockedMm cachedMm cachedIm : UInt64) : List (Nat × UInt8) :=
  [(base, 1), (base + 1, side)] ++ wU64 (base + 8) 1 ++ wPk (base + 16) mkt ++
    wU64 (base + 48) rawBasis ++ wU64 (base + 56) entryK ++
    wU64 (base + 72) cachedMm ++ wU64 (base + 80) cachedIm ++
    wU64 (base + 88) 1 ++ wU64 (base + 96) lockedMm

def bHdrCells (dexKey owner : Pubkey) (cap locked mm im : UInt64) : List (Nat × UInt8) :=
  wU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    wU64 PortfolioHeader.totalLockedMmOff.toNat locked ++
    wPk PortfolioHeader.dexOff.toNat dexKey ++
    wPk PortfolioHeader.ownerOff.toNat owner ++ wU64 PortfolioHeader.capitalOff.toNat cap ++
    wU64 PortfolioHeader.totalMmOff.toNat mm ++ wU64 PortfolioHeader.totalImOff.toNat im

def bPfl1Data (dexKey mkt owner : Pubkey) (cap locked mm im : UInt64) (side : UInt8)
    (rawBasis entryK : UInt64) : ByteArray :=
  wSparse 976 (bHdrCells dexKey owner cap locked mm im ++
    bLegCells 144 mkt side rawBasis entryK locked mm im)

private theorem bU32_rng {off : Nat} {v : UInt32} {p : Nat × UInt8} (h : p ∈ wU32 off v) :
    off ≤ p.1 ∧ p.1 < off + 4 := by
  simp only [wU32, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  all_goals omega

private theorem bU64_rng {off : Nat} {v : UInt64} {p : Nat × UInt8} (h : p ∈ wU64 off v) :
    off ≤ p.1 ∧ p.1 < off + 8 := by
  simp only [wU64, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals omega

private theorem bPk_rng {off : Nat} {k : Pubkey} {p : Nat × UInt8} (h : p ∈ wPk off k) :
    off ≤ p.1 ∧ p.1 < off + 32 := by
  simp only [wPk, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  all_goals have := bU64_rng h
  all_goals omega

private theorem bPfl1_hdr_lt (dexKey owner : Pubkey) (cap locked mm im : UInt64) :
    ∀ p ∈ bHdrCells dexKey owner cap locked mm im, p.1 < 144 := by
  intro p hp
  simp only [bHdrCells, List.mem_append] at hp
  rcases hp with ((((((h | h) | h) | h) | h) | h) | h)
  · exact Nat.lt_of_lt_of_le (bU32_rng h).2 (by decide)
  · exact Nat.lt_of_lt_of_le (bU64_rng h).2 (by decide)
  · exact Nat.lt_of_lt_of_le (bPk_rng h).2 (by decide)
  · exact Nat.lt_of_lt_of_le (bPk_rng h).2 (by decide)
  all_goals exact Nat.lt_of_lt_of_le (bU64_rng h).2 (by decide)

private theorem bPfl1_leg_rng (mkt : Pubkey) (side : UInt8) (rawBasis entryK locked mm im : UInt64) :
    ∀ p ∈ bLegCells 144 mkt side rawBasis entryK locked mm im, 144 ≤ p.1 ∧ p.1 < 248 := by
  intro p hp
  simp only [bLegCells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (((((((((rfl | rfl) | h) | h) | h) | h) | h) | h) | h) | h)
  · omega
  · omega
  · have := bU64_rng h
    omega
  · have := bPk_rng h
    omega
  all_goals
    have := bU64_rng h
    omega

private theorem lookup_none_of_all_gt {cells : List (Nat × UInt8)} {k : Nat}
    (h : ∀ p ∈ cells, k < p.1) : cells.lookup k = none := by
  induction cells with
  | nil => rfl
  | cons p rest ih =>
    have hp : k < p.1 := h p (List.mem_cons_self ..)
    simp only [List.lookup, beq_false_of_ne (Nat.ne_of_lt hp)]
    exact ih fun q hq => h q (List.mem_cons_of_mem p hq)

theorem bPfl1_read_hdr (dexKey mkt owner : Pubkey) (cap locked mm im : UInt64) (side : UInt8)
    (rawBasis entryK : UInt64) :
    PortfolioHeader.readBytes (bPfl1Data dexKey mkt owner cap locked mm im side rawBasis entryK) =
      PortfolioHeader.readBytes (wSparse 144 (bHdrCells dexKey owner cap locked mm im)) := by
  have hB : ∀ off, off < 144 →
      byteArrayRead (bPfl1Data dexKey mkt owner cap locked mm im side rawBasis entryK) off =
      byteArrayRead (wSparse 144 (bHdrCells dexKey owner cap locked mm im)) off := by
    intro off hoff
    unfold bPfl1Data
    rw [wSparse_read 976 _ (by omega), wSparse_read 144 _ hoff]
    have hLegNone : (bLegCells 144 mkt side rawBasis entryK locked mm im).lookup off = none :=
      lookup_none_of_all_gt fun p hp =>
        Nat.lt_of_lt_of_le hoff (bPfl1_leg_rng mkt side rawBasis entryK locked mm im p hp).1
    cases hc : (bHdrCells dexKey owner cap locked mm im).lookup off with
    | some v => simp [List.lookup_append, hc]
    | none => simp [List.lookup_append, hc, hLegNone]
  have hu32 (off : Nat) (ho : off + 4 ≤ 144) :=
    byteArrayReadU32_congr (a := bPfl1Data dexKey mkt owner cap locked mm im side rawBasis entryK)
      (b := wSparse 144 (bHdrCells dexKey owner cap locked mm im)) (off := off)
      fun j hj => hB (off + j) (by omega)
  have hu64 (off : Nat) (ho : off + 8 ≤ 144) :=
    byteArrayReadU64_congr (a := bPfl1Data dexKey mkt owner cap locked mm im side rawBasis entryK)
      (b := wSparse 144 (bHdrCells dexKey owner cap locked mm im)) (off := off)
      fun j hj => hB (off + j) (by omega)
  have hpk (off : Nat) (ho : off + 32 ≤ 144) :=
    byteArrayReadPubkey_congr (a := bPfl1Data dexKey mkt owner cap locked mm im side rawBasis entryK)
      (b := wSparse 144 (bHdrCells dexKey owner cap locked mm im)) (off := off)
      fun j hj => hB (off + j) (by omega)
  unfold PortfolioHeader.readBytes
  rw [hu32 PortfolioHeader.magicOff.toNat (by decide), hB PortfolioHeader.legCountOff.toNat (by decide),
    hu64 PortfolioHeader.portfolioIdOff.toNat (by decide),
    hu64 PortfolioHeader.totalLockedMmOff.toNat (by decide),
    hpk PortfolioHeader.dexOff.toNat (by decide), hpk PortfolioHeader.ownerOff.toNat (by decide),
    hu64 PortfolioHeader.capitalOff.toNat (by decide), hu64 PortfolioHeader.totalMmOff.toNat (by decide),
    hu64 PortfolioHeader.totalImOff.toNat (by decide),
    hpk PortfolioHeader.matcherCtxOff.toNat (by decide)]

private theorem bZeroLeg_rep : Leg.readBytes (ByteArray.mk (Array.replicate 104 0)) = zeroLeg := by
  decide +kernel

theorem bPfl1_other_zero (dexKey mkt owner : Pubkey) (cap locked mm im : UInt64) (side : UInt8)
    (rawBasis entryK : UInt64) :
    ∀ j, j < 8 → j ≠ 0 →
      portfolioLayout.readSlotBytes
        (bPfl1Data dexKey mkt owner cap locked mm im side rawBasis entryK) j = zeroLeg := by
  intro j hj hne
  have hSl : sliceBytes (bPfl1Data dexKey mkt owner cap locked mm im side rawBasis entryK)
      (144 + j * 104) 104 = ByteArray.mk (Array.replicate 104 0) := by
    apply ByteArray.ext
    apply Array.ext
    · simp [sliceBytes]
    · intro k hk1 hk2
      have hk : k < 104 := by simpa using hk2
      have hRead : byteArrayRead (bPfl1Data dexKey mkt owner cap locked mm im side rawBasis entryK)
          (144 + j * 104 + k) = 0 := by
        unfold bPfl1Data
        rw [wSparse_read 976 _ (by omega), lookup_none_of_all_lt]
        · rfl
        · intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · exact Nat.lt_of_lt_of_le (bPfl1_hdr_lt dexKey owner cap locked mm im p h1) (by omega)
          · exact Nat.lt_of_lt_of_le (bPfl1_leg_rng mkt side rawBasis entryK locked mm im p h2).2
              (by omega)
      simpa [sliceBytes, byteArrayRead, bPfl1Data, wSparse_size,
        show 144 + j * 104 + k < 976 by omega, hk] using hRead
  change Leg.readBytes (sliceBytes _ (144 + j * 104) 104) = zeroLeg
  rw [hSl]
  exact bZeroLeg_rep

private theorem wU64_shift (a b : Nat) (v : UInt64) :
    wU64 (a + b) v = (wU64 b v).map fun p => (a + p.1, p.2) := by
  simp only [wU64, List.map_cons, List.map_nil, Nat.add_assoc]

private theorem wPk_shift (a b : Nat) (k : Pubkey) :
    wPk (a + b) k = (wPk b k).map fun p => (a + p.1, p.2) := by
  simp only [wPk, List.map_append, ← wU64_shift, Nat.add_assoc]

private theorem sliceBytes_getElem (b : ByteArray) (off len k : Nat) (hk : k < len)
    (hfit : off + k < b.size) :
    (sliceBytes b off len).data[k]'(by simp [sliceBytes, hk]) = byteArrayRead b (off + k) := by
  simp only [sliceBytes, byteArrayRead, hfit, ↓reduceDIte, Array.getElem_ofFn]

private theorem byteArray_getElem_eq_read (b : ByteArray) (k : Nat) (hk : k < b.size) :
    b.data[k]'hk = byteArrayRead b k := by
  simp only [byteArrayRead, hk, ↓reduceDIte]
  rfl

theorem bPfl1_slot0_eq (dexKey mkt owner : Pubkey) (cap locked mm im : UInt64) (side : UInt8)
    (rawBasis entryK : UInt64) :
    portfolioLayout.readSlotBytes
        (bPfl1Data dexKey mkt owner cap locked mm im side rawBasis entryK) 0 =
      Leg.readBytes (wSparse 104 (bLegCells 0 mkt side rawBasis entryK locked mm im)) := by
  have hSl : sliceBytes (bPfl1Data dexKey mkt owner cap locked mm im side rawBasis entryK) 144 104 =
      wSparse 104 (bLegCells 0 mkt side rawBasis entryK locked mm im) := by
    apply ByteArray.ext
    apply Array.ext
    · simp [sliceBytes, wSparse_size]
    · intro k hk1 hk2
      have hk : k < 104 := by simpa [wSparse_size] using hk2
      have hL : byteArrayRead (bPfl1Data dexKey mkt owner cap locked mm im side rawBasis entryK)
          (144 + k) =
          byteArrayRead (wSparse 104 (bLegCells 0 mkt side rawBasis entryK locked mm im)) k := by
        unfold bPfl1Data
        rw [wSparse_read 976 _ (by omega), wSparse_read 104 _ hk]
        have hHNone : (bHdrCells dexKey owner cap locked mm im).lookup (144 + k) = none :=
          lookup_none_of_all_lt fun p hp =>
            Nat.lt_of_lt_of_le (bPfl1_hdr_lt dexKey owner cap locked mm im p hp) (by omega)
        have hShift : ∀ (xs : List (Nat × UInt8)),
            (xs.map fun p => (144 + p.1, p.2)).lookup (144 + k) = xs.lookup k := by
          intro xs
          induction xs with
          | nil => rfl
          | cons p rest ih =>
            simp only [List.map_cons, List.lookup]
            have hEq : (144 + k == 144 + p.1) = (k == p.1) := by
              by_cases h : k = p.1
              · simp [h]
              · simp [beq_false_of_ne h, beq_false_of_ne (show 144 + k ≠ 144 + p.1 by omega)]
            rw [hEq]
            cases k == p.1
            · exact ih
            · rfl
        have hMap : bLegCells 144 mkt side rawBasis entryK locked mm im =
            (bLegCells 0 mkt side rawBasis entryK locked mm im).map fun p => (144 + p.1, p.2) := by
          simp only [bLegCells, List.map_append, List.map_cons, List.map_nil, Nat.add_zero,
            ← wU64_shift, ← wPk_shift]
        rw [List.lookup_append, hHNone, Option.none_or, hMap, hShift]
      have hSz1 : 144 + k < (bPfl1Data dexKey mkt owner cap locked mm im side rawBasis entryK).size := by
        rw [bPfl1Data, wSparse_size]
        omega
      have hSz2 : k < (wSparse 104 (bLegCells 0 mkt side rawBasis entryK locked mm im)).size := by
        rw [wSparse_size]
        exact hk
      exact (sliceBytes_getElem _ 144 104 k hk hSz1).trans
        (hL.trans (byteArray_getElem_eq_read _ k hSz2).symm)
  change Leg.readBytes (sliceBytes _ 144 104) = _
  rw [hSl]

#print axioms bPfl1_read_hdr
#print axioms bPfl1_other_zero
#print axioms bPfl1_slot0_eq

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedPfl1Bytes."

end Percolator.Verify.TypedPfl1Bytes
