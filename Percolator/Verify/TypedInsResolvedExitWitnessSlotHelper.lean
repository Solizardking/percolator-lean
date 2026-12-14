import Percolator.Verify.TypedInsResolvedExitWitnessHelper
import LeanSVM.Verify.CommitLift
import LeanSVM.Verify.Hygiene

/-!
# Fast Direct-Memory Slot Verification Helper (Issue #163)

Verifies writable post-execution account slots directly via `s.mem` and `WitnessAuto.readPieces`,
bypassing `O(N^2)` kernel `ByteArray` reconstruction inside `decide +kernel`, then lifts to
exact `commitTx` equality.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessSlotHelper

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto
open Percolator.Verify.TypedInsResolvedExitWitnessHelper

def checkSlot (s : SvmState) (ptr : Ptr) (own : Pubkey) (lamp : UInt64)
    (pcs : List BufPiece) (n : Nat) : Bool :=
  readPubkey s (AccountView.ownerPtr ptr) == own &&
  s.readU64 (ptr + ABI.accLamportsOffset) == lamp &&
  s.readU64 (ptr + ABI.accDataLenOffset) == UInt64.ofNat n &&
  (List.range n).all (fun i => s.mem (AccountView.dataPtr ptr + UInt64.ofNat i) == readPieces pcs i)

private theorem byteArray_ext_of_read {a b : ByteArray} (hSz : a.size = b.size)
    (hRd : ∀ i, i < a.size → byteArrayRead a i = byteArrayRead b i) : a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      congr 1
      apply Array.ext
      · exact hSz
      · intro i hi1 hi2
        have h := hRd i hi1
        unfold byteArrayRead at h
        have h1 : i < (ByteArray.mk da).size := hi1
        have h2 : i < (ByteArray.mk db).size := hi2
        simp only [h1, h2, ↓reduceDIte] at h
        exact h

theorem readChainAcctFromSlot_eq_of_checkSlot {s : SvmState} {k own : Pubkey} {ptr : Ptr}
    {lamp : UInt64} {pcs : List BufPiece} {n : Nat}
    (hChk : checkSlot s ptr own lamp pcs n = true)
    (hLen : piecesLen pcs = n) (hLt : n < 2 ^ 64) :
    readChainAcctFromSlot s k ptr false = mkAcct k own lamp (baOfPieces pcs) := by
  unfold checkSlot at hChk
  simp only [Bool.and_eq_true, beq_iff_eq] at hChk
  obtain ⟨⟨⟨hOwn, hLamp⟩, hDLen⟩, hBytes⟩ := hChk
  have hToNat : (s.readU64 (ptr + ABI.accDataLenOffset)).toNat = n := by
    rw [hDLen, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt hLt
  unfold readChainAcctFromSlot mkAcct
  dsimp only
  rw [hOwn, hLamp, hToNat]
  congr 1
  apply byteArray_ext_of_read
  · rw [readByteArray_size, baOfPieces_size, hLen]
  · intro i hi
    rw [readByteArray_size] at hi
    rw [byteArrayRead_readByteArray s (AccountView.dataPtr ptr) n i hi,
        byteArrayRead_baOfPieces pcs i]
    have hMem : i ∈ List.range n := List.mem_range.mpr hi
    exact beq_iff_eq.mp (List.all_eq_true.mp hBytes i hMem)

theorem commitTx_accts_eq_go {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {s : SvmState} {specs : List SerializedAccSpec}
    (hSp : txAccSpecs c metas signers = specs) (k : Pubkey) :
    (commitTx c metas signers s).accts k =
      commitAcctsGo metas specs s 0 metas specs c.accts k := by
  unfold commitTx
  dsimp only
  rw [hSp]

#print axioms readChainAcctFromSlot_eq_of_checkSlot
#print axioms commitTx_accts_eq_go

end Percolator.Verify.TypedInsResolvedExitWitnessSlotHelper

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessSlotHelper."
