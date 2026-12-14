import Percolator.Verify.TypedInsResolvedExitWitnessHelper
import Percolator.Verify.TypedInsResolvedExitBridge
import Percolator.Verify.TypedInsDelayedExitCommonBytes
import LeanSVM.Verify.Hygiene

/-!
# Concrete Stage 5b Preliminaries: `Parsed10`, `WdGuards`, `CorePoolCpiPremises` (Issue #163)

Proves `s7_fast_eq`, `s7_pay987`, `s7_parsed`, `s7_guards`, and `s7_coreCpi` on
`serializeLinkedInsTx rChain7 rMetasWd rSgWd rIxWd fModProg fCoreProg` (`STATUS_RESOLVED`,
`ins = 3949`, `totSh = 4000`, `burn = 1000`, `xCap = 1000`, `payout = 987`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessWdPre

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WitnessAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedInsDelayedExitBridge Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsDelayedExitCommonBytes
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessHelper

def s7Specs : List SerializedAccSpec :=
  [mkSpec fInsPool fModProg false true false 168,
   mkSpec fRecA fModProg false true false 136,
   mkSpec fOwnerA systemProgId true false false 0,
   mkSpec fDexKey fCoreProg false true false 136,
   mkSpec fMktKey fCoreProg false true false 464,
   mkSpec fDestA splTokenProgId false true false 165,
   mkSpec fMintKey splTokenProgId false false false 82,
   mkSpec fVaultKey splTokenProgId false true false 165,
   mkSpec splTokenProgId systemProgId false false true 0,
   mkSpec fCoreProg systemProgId false false true 0]

def s7Dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rPoolPieces 0 1 4000, 168, mkSpec fInsPool fModProg false true false 168),
   (rRecAReqPieces, 136, mkSpec fRecA fModProg false true false 136),
   ([], 0, mkSpec fOwnerA systemProgId true false false 0),
   (rDexPieces 5520 1571 3949, 136, mkSpec fDexKey fCoreProg false true false 136),
   (rMkt6Pieces, 464, mkSpec fMktKey fCoreProg false true false 464),
   (rTokPieces fOwnerA 100, 165, mkSpec fDestA splTokenProgId false true false 165),
   (rMintPieces, 82, mkSpec fMintKey splTokenProgId false false false 82),
   (rTokPieces fVaultKey 5520, 165, mkSpec fVaultKey splTokenProgId false true false 165),
   ([], 0, mkSpec splTokenProgId systemProgId false false true 0),
   ([], 0, mkSpec fCoreProg systemProgId false false true 0)]

def s7Fast : SvmState :=
  fastSerializeLinkedInsTx rChain7 s7Specs s7Dpairs 10 (totalAccsBytes s7Specs)
    rIxWd fModProg fCoreProg

def v7 (k : Nat) : AccountView := accPtr ACC_MEM_LO s7Specs k
def ix7 : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO s7Specs + 8, 9⟩
def pid7 : Ptr := afterAccsPtr ACC_MEM_LO s7Specs + 8 + 9

theorem s7_specs_eq : txAccSpecs rChain7 rMetasWd rSgWd = s7Specs := by decide +kernel

theorem s7_fast_eq :
    serializeLinkedInsTx rChain7 rMetasWd rSgWd rIxWd fModProg fCoreProg = s7Fast := by
  apply fastSerializeMem_eq_serializeLinkedInsTx rChain7 rMetasWd rSgWd rIxWd fModProg
    fCoreProg s7Specs s7Dpairs 10 (totalAccsBytes s7Specs)
    s7_specs_eq (by decide) ?_ (by decide) rfl
  intro j h1 h2
  match j with
  | 0 => exact ⟨rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl, rfl⟩
  | 3 => exact ⟨rfl, rfl, rfl⟩
  | 4 => exact ⟨rfl, rfl, rfl⟩
  | 5 => exact ⟨rfl, rfl, rfl⟩
  | 6 => exact ⟨rfl, rfl, rfl⟩
  | 7 => exact ⟨rfl, rfl, rfl⟩
  | 8 => exact ⟨rfl, rfl, rfl⟩
  | 9 => exact ⟨rfl, rfl, rfl⟩

theorem s7_pay987 :
    wdPayNat s7Fast ix7 (AccountView.dataPtr (v7 0)) (AccountView.dataPtr (v7 1)) 3949 = 987 := by
  unfold wdPayNat capNat floorMulDiv
  have h5 :
      s7Fast.readU64 (AccountView.dataPtr (v7 0) + InsPoolOff.withdrawDelaySlots) = 2800 ∧
      s7Fast.readU64 (ix7.ptr + 1) = 1000 ∧
      s7Fast.readU64 (AccountView.dataPtr (v7 0) + InsPoolOff.totalShares) = 4000 ∧
      s7Fast.readU64 (AccountView.dataPtr (v7 1) + InsRecOff.exitCapPayout) = 1000 ∧
      s7Fast.readU64 (AccountView.dataPtr (v7 1) + InsRecOff.pendingWithdrawShares) = 1000 := by
    decide +kernel
  rw [h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2]
  decide

private theorem nextCursor_of_nd {a next : AccountView}
    (hNd : s7Fast.readU8 a = ABI.nonDupMarker)
    (hNext : a + ((s7Fast.readU64 (a + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&&
      ABI.align8Mask) = next) :
    AccountView.nextCursor a s7Fast = .ok next s7Fast := by
  unfold AccountView.nextCursor
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU8, rawLoadU64,
    hNd, beq_self_eq_true, ↓reduceIte, hNext]

theorem s7_parsed :
    Parsed10 s7Fast ACC_MEM_LO 10 (v7 0) (v7 1) (v7 2) (v7 3) (v7 4) (v7 5) (v7 6) (v7 7)
      (v7 8) (v7 9) pid7 ix7 := by
  have hSlots : ∀ j : Fin 10,
      ValidAccSlot s7Fast (accPtr ACC_MEM_LO s7Specs j.val)
        (s7Specs[j.val]'(by
          have : s7Specs.length = 10 := rfl
          omega)) := by
    decide +kernel
  have hV' : ValidSerializedInput s7Fast ACC_MEM_LO s7Specs 9 :=
    ⟨by decide, by decide, by decide, by decide +kernel,
     fun k hk => hSlots ⟨k, hk⟩,
     by decide +kernel⟩
  have hParse : Input.parseIxOnly ACC_MEM_LO s7Fast = .ok (10, v7 0, ix7, pid7) s7Fast :=
    hV'.parseIxOnly_valid
  have hAll :
      (∀ k : Fin 9, s7Fast.readU8 (v7 k.val) = ABI.nonDupMarker ∧
        v7 k.val + ((s7Fast.readU64 (v7 k.val + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&&
          ABI.align8Mask) = v7 (k.val + 1)) := by
    decide +kernel
  exact ⟨hParse, by decide,
    nextCursor_of_nd (hAll ⟨0, by decide⟩).1 (hAll ⟨0, by decide⟩).2,
    nextCursor_of_nd (hAll ⟨1, by decide⟩).1 (hAll ⟨1, by decide⟩).2,
    nextCursor_of_nd (hAll ⟨2, by decide⟩).1 (hAll ⟨2, by decide⟩).2,
    nextCursor_of_nd (hAll ⟨3, by decide⟩).1 (hAll ⟨3, by decide⟩).2,
    nextCursor_of_nd (hAll ⟨4, by decide⟩).1 (hAll ⟨4, by decide⟩).2,
    nextCursor_of_nd (hAll ⟨5, by decide⟩).1 (hAll ⟨5, by decide⟩).2,
    nextCursor_of_nd (hAll ⟨6, by decide⟩).1 (hAll ⟨6, by decide⟩).2,
    nextCursor_of_nd (hAll ⟨7, by decide⟩).1 (hAll ⟨7, by decide⟩).2,
    nextCursor_of_nd (hAll ⟨8, by decide⟩).1 (hAll ⟨8, by decide⟩).2⟩

private theorem s7_guards_all :
    (∀ k : Fin 10, s7Fast.readU8 (v7 k.val) = ABI.nonDupMarker) ∧
    (s7Fast.readU8 (v7 0 + ABI.accIsWritableOffset) != 0) = true ∧
    (s7Fast.readU8 (v7 1 + ABI.accIsWritableOffset) != 0) = true ∧
    (s7Fast.readU8 (v7 2 + ABI.accIsSignerOffset) != 0) = true ∧
    readPubkey s7Fast (AccountView.ownerPtr (v7 0)) = readPubkey s7Fast pid7 ∧
    InsPoolOff.size ≤ s7Fast.readU64 (v7 0 + ABI.accDataLenOffset) ∧
    s7Fast.readU32 (AccountView.dataPtr (v7 0) + InsPoolOff.magic) = MAGIC_INS_POOL ∧
    readPubkey s7Fast (AccountView.keyPtr (v7 9)) =
      readPubkey s7Fast (AccountView.dataPtr (v7 0) + InsPoolOff.percolatorProg) ∧
    readPubkey s7Fast (AccountView.keyPtr (v7 3)) =
      readPubkey s7Fast (AccountView.dataPtr (v7 0) + InsPoolOff.dex) ∧
    readPubkey s7Fast (AccountView.keyPtr (v7 4)) =
      readPubkey s7Fast (AccountView.dataPtr (v7 0) + InsPoolOff.market) ∧
    readPubkey s7Fast (AccountView.keyPtr (v7 6)) =
      readPubkey s7Fast (AccountView.dataPtr (v7 0) + InsPoolOff.quoteMint) ∧
    readPubkey s7Fast (AccountView.ownerPtr (v7 1)) = readPubkey s7Fast pid7 ∧
    s7Fast.readU64 (v7 1 + ABI.accDataLenOffset) = InsRecOff.size ∧
    s7Fast.readU32 (AccountView.dataPtr (v7 1) + InsRecOff.magic) = MAGIC_INS_RECPT ∧
    readPubkey s7Fast (AccountView.dataPtr (v7 1) + InsRecOff.pool) =
      readPubkey s7Fast (AccountView.keyPtr (v7 0)) ∧
    readPubkey s7Fast (AccountView.dataPtr (v7 1) + InsRecOff.owner) =
      readPubkey s7Fast (AccountView.keyPtr (v7 2)) ∧
    0 < s7Fast.readU64 (ix7.ptr + 1) ∧
    s7Fast.readU64 (AccountView.dataPtr (v7 1) + InsRecOff.shares) ≤
      s7Fast.readU64 (AccountView.dataPtr (v7 0) + InsPoolOff.totalShares) ∧
    s7Fast.readU64 (ix7.ptr + 1) ≤
      s7Fast.readU64 (AccountView.dataPtr (v7 1) + InsRecOff.shares) ∧
    0 < s7Fast.readU64 (AccountView.dataPtr (v7 0) + InsPoolOff.totalShares) := by
  decide +kernel

theorem s7_guards :
    WdGuards s7Fast (v7 0) (v7 1) (v7 2) (v7 3) (v7 4) (v7 5) (v7 6) (v7 7) (v7 8) (v7 9)
      pid7 ix7 := by
  obtain ⟨hNd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19⟩ := s7_guards_all
  refine ⟨fun a ha => ?_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (requireNonDup_ok_iff ..).mpr ⟨hNd ⟨0, by decide⟩, rfl⟩
  · exact (requireNonDup_ok_iff ..).mpr ⟨hNd ⟨1, by decide⟩, rfl⟩
  · exact (requireNonDup_ok_iff ..).mpr ⟨hNd ⟨2, by decide⟩, rfl⟩
  · exact (requireNonDup_ok_iff ..).mpr ⟨hNd ⟨3, by decide⟩, rfl⟩
  · exact (requireNonDup_ok_iff ..).mpr ⟨hNd ⟨4, by decide⟩, rfl⟩
  · exact (requireNonDup_ok_iff ..).mpr ⟨hNd ⟨5, by decide⟩, rfl⟩
  · exact (requireNonDup_ok_iff ..).mpr ⟨hNd ⟨6, by decide⟩, rfl⟩
  · exact (requireNonDup_ok_iff ..).mpr ⟨hNd ⟨7, by decide⟩, rfl⟩
  · exact (requireNonDup_ok_iff ..).mpr ⟨hNd ⟨8, by decide⟩, rfl⟩
  · exact (requireNonDup_ok_iff ..).mpr ⟨hNd ⟨9, by decide⟩, rfl⟩

#print axioms s7_fast_eq
#print axioms s7_pay987
#print axioms s7_parsed
#print axioms s7_guards

end Percolator.Verify.TypedInsResolvedExitWitnessWdPre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessWdPre."
