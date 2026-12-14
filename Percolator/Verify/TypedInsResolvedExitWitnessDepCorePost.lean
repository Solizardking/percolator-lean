import Percolator.Verify.TypedInsResolvedExitWitnessDepCoreRun
import LeanSVM.Verify.Hygiene

/-!
# Stage-2 Flat Post-Core Memory Bridge (`s2Core_post_mem_eq`, Issue #163)

Bridges the constructive post-`Core.dispatch` state `u` from `s2Core_dispatch_ok` to O(1)
`s2CorePostMem` on all addresses `≥ ACC_MEM_LO`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessDepCorePost

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input
open LeanSVM.Verify.WitnessAuto
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessHelper
open Percolator.Verify.TypedInsResolvedExitWitnessDepPre
open Percolator.Verify.TypedInsResolvedExitWitnessDepMarshal
open Percolator.Verify.TypedInsResolvedExitWitnessDepCongrU
open Percolator.Verify.TypedInsResolvedExitWitnessDepCore
open Percolator.Verify.TypedInsResolvedExitWitnessDepCoreRun

def s2cPostDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rDexPieces 5520 1520 4000, 136, mkSpec fDexKey fCoreProg false true false 136),
   (rMkt2Pieces, 464, mkSpec fMktKey fCoreProg false true false 464),
   ([], 0, mkSpec fOwnerB systemProgId true false false 0),
   (rTokPieces fOwnerB 4000, 165, mkSpec fSrcB splTokenProgId false true false 165),
   (rMintPieces, 82, mkSpec fMintKey splTokenProgId false false false 82),
   (rTokPieces fVaultKey 5520, 165, mkSpec fVaultKey splTokenProgId false true false 165),
   ([], 0, mkSpec splTokenProgId systemProgId false false true 0)]

def s2CorePostMem : Ptr → UInt8 :=
  fastSerializeMem s2cPostDpairs 7 (totalAccsBytes s2cSpecs) rIxCoreDep fCoreProg

def s2CorePostCs : SvmState := { s2CoreCs with mem := s2CorePostMem }

private theorem u64_lo_hi_lo (lo hi : UInt32) :
    (lo.toUInt64 ||| hi.toUInt64 <<< 32).toUInt32 = lo := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, hb]

private theorem u64_lo_hi_hi (lo hi : UInt32) :
    ((lo.toUInt64 ||| hi.toUInt64 <<< 32) >>> 32).toUInt32 = hi := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, hb,
    show ¬ (32 + b < 32) by omega, show 32 + b < 64 by omega, show 32 + b - 32 = b by omega]

private theorem u32_pack_byte (b0 b1 b2 b3 : UInt8) (j : Nat) (hj : j < 4) :
    (((b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) >>>
      UInt32.ofNat (8 * j)).toUInt8) =
    match j with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  match j, hj with
  | 0, _ =>
    simp [UInt32.toBitVec_toUInt8, UInt8.toBitVec_toUInt32, hb]
  | 1, _ =>
    simp [UInt32.toBitVec_toUInt8, UInt8.toBitVec_toUInt32, hb,
      show 8 + b < 16 by omega, show 8 + b < 24 by omega, show 8 + b < 32 by omega,
      show ¬ (8 + b < 8) by omega, show 8 + b - 8 = b by omega]
  | 2, _ =>
    simp [UInt32.toBitVec_toUInt8, UInt8.toBitVec_toUInt32, hb,
      show 16 + b < 24 by omega, show 16 + b < 32 by omega,
      show ¬ (16 + b < 8) by omega, show ¬ (16 + b < 16) by omega,
      show 16 + b - 16 = b by omega,
      BitVec.getLsbD_of_ge b0.toBitVec (16 + b) (by omega),
      BitVec.getLsbD_of_ge b1.toBitVec (16 + b - 8) (by omega)]
  | 3, _ =>
    simp [UInt32.toBitVec_toUInt8, UInt8.toBitVec_toUInt32, hb,
      show 24 + b < 32 by omega, show ¬ (24 + b < 8) by omega, show ¬ (24 + b < 16) by omega,
      show ¬ (24 + b < 24) by omega, show 24 + b - 24 = b by omega,
      BitVec.getLsbD_of_ge b0.toBitVec (24 + b) (by omega),
      BitVec.getLsbD_of_ge b1.toBitVec (24 + b - 8) (by omega),
      BitVec.getLsbD_of_ge b2.toBitVec (24 + b - 16) (by omega)]

private theorem readU64_eq_byte {m1 m2 : Ptr → UInt8} {p : Ptr}
    (h : memReadU64 m1 p = memReadU64 m2 p) {k : Nat} (hk : k < 8) :
    m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k) := by
  have hLo : memReadU32 m1 p = memReadU32 m2 p := by
    have h1 := congrArg UInt64.toUInt32 h
    unfold memReadU64 at h1
    rw [u64_lo_hi_lo, u64_lo_hi_lo] at h1
    exact h1
  have hHi : memReadU32 m1 (p + 4) = memReadU32 m2 (p + 4) := by
    have h1 := congrArg (fun v : UInt64 => (v >>> 32).toUInt32) h
    unfold memReadU64 at h1
    rw [u64_lo_hi_hi, u64_lo_hi_hi] at h1
    exact h1
  have hB32 : ∀ (q : Ptr) (_ : memReadU32 m1 q = memReadU32 m2 q) (j : Nat) (_ : j < 4),
      m1 (q + UInt64.ofNat j) = m2 (q + UInt64.ofNat j) := by
    intro q hq j hj
    have h1 := congrArg (fun v : UInt32 => (v >>> UInt32.ofNat (8 * j)).toUInt8) hq
    unfold memReadU32 at h1
    rw [u32_pack_byte _ _ _ _ j hj, u32_pack_byte _ _ _ _ j hj] at h1
    match j, hj with
    | 0, _ => simpa [u64_add_0] using h1
    | 1, _ | 2, _ | 3, _ => exact h1
  by_cases h4 : k < 4
  · exact hB32 p hLo k h4
  · have hEq : p + UInt64.ofNat k = (p + 4) + UInt64.ofNat (k - 4) := by
      rw [u64_add_assoc]
      congr 1
      match k, hk, h4 with
      | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => rfl
    rw [hEq]
    exact hB32 (p + 4) hHi (k - 4) (by omega)

private theorem pieces_eq_outside (p1 p2 : List BufPiece) (sz : Nat) (skip : List Nat)
    (hChk : (List.range sz).all (fun k =>
      skip.any (fun s => decide (s ≤ k ∧ k < s + 8)) ||
        (readPieces p1 k == readPieces p2 k)) = true)
    (k : Nat) (hk : k < sz) (hOut : ∀ s ∈ skip, ¬ (s ≤ k ∧ k < s + 8)) :
    readPieces p1 k = readPieces p2 k := by
  have hR := List.all_eq_true.mp hChk k (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq] at hR
  rcases hR with ⟨s, hs, hIn⟩ | hEq
  · exact absurd hIn (hOut s hs)
  · exact hEq

private theorem fastSlotByte_eq_outside (spec : SerializedAccSpec) (p1 p2 : List BufPiece)
    (sz : Nat) (skip : List Nat)
    (hChk : (List.range sz).all (fun k =>
      skip.any (fun s => decide (s ≤ k ∧ k < s + 8)) ||
        (readPieces p1 k == readPieces p2 k)) = true)
    (off : Nat) (hOut : ∀ s ∈ skip, ¬ (88 + s ≤ off ∧ off < 88 + s + 8)) :
    fastSlotByte spec p1 sz off = fastSlotByte spec p2 sz off := by
  unfold fastSlotByte
  by_cases hLt : off < 88 + sz
  · by_cases h88 : off < 88
    · simp only [h88, ↓reduceIte]
    · have hEq : readPieces p1 (off - 88) = readPieces p2 (off - 88) :=
        pieces_eq_outside p1 p2 sz skip hChk (off - 88) (by omega) fun s hs hIn =>
          hOut s hs (by omega)
      rw [hEq]
  · simp only [hLt, ↓reduceIte]

private theorem s2c_mem_eq_outside (a : Ptr) (ha : ACC_MEM_LO.toNat ≤ a.toNat)
    (h0 : ¬ inSpan s2cSrc 8 a) (h1 : ¬ inSpan s2cDst 8 a) (h2 : ¬ inSpan s2cIns 8 a)
    (h3 : ¬ inSpan s2cTot 8 a) (h4 : ¬ inSpan s2cVlt 8 a) :
    s2CoreMem a = s2CorePostMem a := by
  have hD0 : (List.range 136).all (fun k =>
      [Dex.vaultBalanceOff.toNat, Dex.totalInsuranceOff.toNat].any
          (fun s => decide (s ≤ k ∧ k < s + 8)) ||
        (readPieces (rDexPieces 4520 1520 3000) k == readPieces (rDexPieces 5520 1520 4000) k)) =
      true := by decide +kernel
  have hD1 : (List.range 464).all (fun k =>
      [Market.insuranceOff.toNat].any (fun s => decide (s ≤ k ∧ k < s + 8)) ||
        (readPieces rMkt0Pieces k == readPieces rMkt2Pieces k)) = true := by decide +kernel
  have hD3 : (List.range 165).all (fun k =>
      [64].any (fun s => decide (s ≤ k ∧ k < s + 8)) ||
        (readPieces (rTokPieces fOwnerB 5000) k == readPieces (rTokPieces fOwnerB 4000) k)) =
      true := by decide +kernel
  have hD5 : (List.range 165).all (fun k =>
      [64].any (fun s => decide (s ≤ k ∧ k < s + 8)) ||
        (readPieces (rTokPieces fVaultKey 4520) k == readPieces (rTokPieces fVaultKey 5520) k)) =
      true := by decide +kernel
  have hPos :
      s2cVlt.toNat = ACC_MEM_LO.toNat + 8 + 88 + Dex.vaultBalanceOff.toNat ∧
      s2cTot.toNat = ACC_MEM_LO.toNat + 8 + 88 + Dex.totalInsuranceOff.toNat ∧
      s2cIns.toNat = ACC_MEM_LO.toNat + 8 +
        (mkSpec fDexKey fCoreProg false true false 136).stride.toNat + 88 +
        Market.insuranceOff.toNat ∧
      s2cSrc.toNat = ACC_MEM_LO.toNat + 8 +
        (mkSpec fDexKey fCoreProg false true false 136).stride.toNat +
        (mkSpec fMktKey fCoreProg false true false 464).stride.toNat +
        (mkSpec fOwnerB systemProgId true false false 0).stride.toNat + 88 + 64 ∧
      s2cDst.toNat = ACC_MEM_LO.toNat + 8 +
        (mkSpec fDexKey fCoreProg false true false 136).stride.toNat +
        (mkSpec fMktKey fCoreProg false true false 464).stride.toNat +
        (mkSpec fOwnerB systemProgId true false false 0).stride.toNat +
        (mkSpec fSrcB splTokenProgId false true false 165).stride.toNat +
        (mkSpec fMintKey splTokenProgId false false false 82).stride.toNat + 88 + 64 := by decide
  unfold inSpan at h0 h1 h2 h3 h4
  have h8 : (8 : Ptr).toNat = 8 := rfl
  unfold s2CoreMem s2CorePostMem fastSerializeMem
  split
  · rfl
  · dsimp only
    split
    · rfl
    · split
      · unfold s2cDpairs s2cPostDpairs
        unfold fastReadAccsMem
        split
        · apply fastSlotByte_eq_outside _ _ _ 136
            [Dex.vaultBalanceOff.toNat, Dex.totalInsuranceOff.toNat] hD0
          intro s hs hIn
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact h4 ⟨by omega, by omega⟩
          · exact h3 ⟨by omega, by omega⟩
        · unfold fastReadAccsMem
          split
          · apply fastSlotByte_eq_outside _ _ _ 464 [Market.insuranceOff.toNat] hD1
            intro s hs hIn
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            subst hs
            exact h2 ⟨by omega, by omega⟩
          · unfold fastReadAccsMem
            split
            · rfl
            · unfold fastReadAccsMem
              split
              · apply fastSlotByte_eq_outside _ _ _ 165 [64] hD3
                intro s hs hIn
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                subst hs
                exact h0 ⟨by omega, by omega⟩
              · unfold fastReadAccsMem
                split
                · rfl
                · unfold fastReadAccsMem
                  split
                  · apply fastSlotByte_eq_outside _ _ _ 165 [64] hD5
                    intro s hs hIn
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                    subst hs
                    exact h1 ⟨by omega, by omega⟩
                  · rfl
      · rfl

theorem s2Core_post_mem_eq {u : SvmState}
    (hV : u.readU64 s2cVlt = 5520) (hT : u.readU64 s2cTot = 4000)
    (hI : u.readU64 s2cIns = 4000) (hS : u.readU64 s2cSrc = 4000)
    (hD : u.readU64 s2cDst = 5520) (hM : MemStackOr s2CoreCs u s2CoreWrite)
    (a : Ptr) (ha : ACC_MEM_LO.toNat ≤ a.toNat) : u.mem a = s2CorePostMem a := by
  have hPostV : memReadU64 s2CorePostMem s2cVlt = 5520 := by decide +kernel
  have hPostT : memReadU64 s2CorePostMem s2cTot = 4000 := by decide +kernel
  have hPostI : memReadU64 s2CorePostMem s2cIns = 4000 := by decide +kernel
  have hPostS : memReadU64 s2CorePostMem s2cSrc = 4000 := by decide +kernel
  have hPostD : memReadU64 s2CorePostMem s2cDst = 5520 := by decide +kernel
  have hHit : ∀ (q : Ptr), memReadU64 u.mem q = memReadU64 s2CorePostMem q →
      inSpan q 8 a → u.mem a = s2CorePostMem a := fun q hEq hIn => by
    unfold inSpan at hIn
    have h8 : (8 : Ptr).toNat = 8 := rfl
    have hK : a = q + UInt64.ofNat (a.toNat - q.toNat) := by
      apply UInt64.toNat_inj.mp
      have := a.toNat_lt
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [hK]
    exact readU64_eq_byte hEq (by omega)
  by_cases h0 : inSpan s2cSrc 8 a
  · exact hHit s2cSrc (hS.trans hPostS.symm) h0
  · by_cases h1 : inSpan s2cDst 8 a
    · exact hHit s2cDst (hD.trans hPostD.symm) h1
    · by_cases h2 : inSpan s2cIns 8 a
      · exact hHit s2cIns (hI.trans hPostI.symm) h2
      · by_cases h3 : inSpan s2cTot 8 a
        · exact hHit s2cTot (hT.trans hPostT.symm) h3
        · by_cases h4 : inSpan s2cVlt 8 a
          · exact hHit s2cVlt (hV.trans hPostV.symm) h4
          · have hNotW : ¬ s2CoreWrite a := by
              rintro ⟨q, hq, hIn⟩
              simp only [s2CoreWr, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl
              · exact h0 hIn
              · exact h1 hIn
              · exact h2 hIn
              · exact h3 hIn
              · exact h4 hIn
            have hSt : ¬ a.toNat < STACK_MEM_HI.toNat := by
              have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
              omega
            exact (hM a fun h => h.elim hSt hNotW).trans
              (s2c_mem_eq_outside a ha h0 h1 h2 h3 h4)

#print axioms s2Core_post_mem_eq

end Percolator.Verify.TypedInsResolvedExitWitnessDepCorePost

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessDepCorePost."
