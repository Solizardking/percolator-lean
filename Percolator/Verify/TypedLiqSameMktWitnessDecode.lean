/-
  Issue #161 (Witness Initial Account Decode & Agave Bounds Transfer):
  Decodes concrete initial witness accounts (`wDecode0`) and lifts `AgaveTxBounds` across
  size-preserving chain transitions (`agaveTxBounds_of_sizes_eq`).
-/
import Percolator.Verify.TypedLiqSameMktWitnessData
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedLiqSameMktWitnessData

namespace Percolator.Verify.TypedLiqSameMktWitnessDecode

private theorem byteGet_zero_tail (pre : List UInt8) (n i : Nat) (hi : pre.length ≤ i) :
    (ByteArray.mk (Array.mk (pre ++ wZerosL n))).get! i = 0 := by
  change (Array.mk (pre ++ List.replicate n 0)).getD i 0 = 0
  unfold Array.getD
  split
  · rename_i hlt
    change (pre ++ List.replicate n 0)[i]'hlt = 0
    rw [List.getElem_append_right hi, List.getElem_replicate]
  · rfl

private theorem sliceBytes_zero (ba : ByteArray) (off n : Nat)
    (hz : ∀ k, k < n → ba.get! (off + k) = 0) :
    sliceBytes ba off n = ByteArray.mk (Array.mk (List.replicate n 0)) := by
  unfold sliceBytes
  congr 1
  apply Array.ext'
  simp only [Array.toList_ofFn]
  apply List.ext_getElem
  · simp
  · intro k hk _
    simp only [List.getElem_ofFn, List.getElem_replicate]
    exact hz k (by simpa using hk)

private theorem readSlotBytes_zero_tail (pre : List UInt8) (n j : Nat)
    (hPre : pre.length ≤ 144 + j * 104) :
    portfolioLayout.readSlotBytes (ByteArray.mk (Array.mk (pre ++ wZerosL n))) j = default := by
  have hSl : sliceBytes (ByteArray.mk (Array.mk (pre ++ wZerosL n))) (portfolioLayout.slotOffNat j)
      Leg.size.toNat = ByteArray.mk (Array.mk (List.replicate Leg.size.toNat 0)) :=
    sliceBytes_zero _ _ _ fun k _ => byteGet_zero_tail pre n (portfolioLayout.slotOffNat j + k) (by
      have : portfolioLayout.slotOffNat j = 144 + j * 104 := rfl
      omega)
  change Leg.readBytes (sliceBytes (ByteArray.mk (Array.mk (pre ++ wZerosL n)))
    (portfolioLayout.slotOffNat j) Leg.size.toNat) = default
  rw [hSl]
  decide +kernel

theorem wDecode0 :
    Dex.readBytes wDexData = wD1Val ∧
    Market.readBytes wMktData = wM1Val ∧
    PortfolioHeader.readBytes wAliceData = wA1Val ∧
    portfolioLayout.readSlotBytes wAliceData 0 = wAL1Val ∧
    PortfolioHeader.readBytes wTakerData = wT1Val ∧
    PortfolioHeader.readBytes wBobData = wB1Val ∧
    portfolioLayout.readSlotBytes wBobData 0 = wBL1Val ∧
    (∀ j : Fin 7, portfolioLayout.readSlotBytes wAliceData (j.val + 1) = default) ∧
    (∀ j : Fin 8, portfolioLayout.readSlotBytes wTakerData j.val = default) ∧
    (∀ j : Fin 7, portfolioLayout.readSlotBytes wBobData (j.val + 1) = default) := by
  have hLenA : (wWordL (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) ++
      wWordL 1 ++ wWordL 60 ++ wPubL wDexKey ++ wPubL wAliceOwn ++
      wWordL 0 ++ wWordL 81 ++ wWordL 161 ++ wZerosL 32 ++
      wLegBytesL SIDE_LONG 1000000 K_ZERO 81 161 60).length = 248 := by decide +kernel
  have hLenT : (wWordL MAGIC_PORTFOLIO.toUInt64 ++
      wWordL 2 ++ wWordL 0 ++ wPubL wDexKey ++ wPubL wTakerOwn ++
      wWordL 5000 ++ wWordL 0 ++ wWordL 0 ++ wZerosL 32).length = 144 := by decide +kernel
  have hLenB : (wWordL (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)) ++
      wWordL 3 ++ wWordL 0 ++ wPubL wDexKey ++ wPubL wBobOwn ++
      wWordL 0 ++ wWordL 20 ++ wWordL 40 ++ wZerosL 32 ++
      wLegBytesL SIDE_SHORT 200000 (K_ZERO + 500 * K_SCALE) 20 40 0).length = 248 := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · intro j
    exact readSlotBytes_zero_tail _ (7 * 104) (j.val + 1) (by omega)
  · intro j
    exact readSlotBytes_zero_tail _ (8 * 104) j.val (by omega)
  · intro j
    exact readSlotBytes_zero_tail _ (7 * 104) (j.val + 1) (by omega)

private theorem totalAccsBytes_txAccSpecsAux_eq {c1 c2 : Chain} {allMetas : List TxAccMeta}
    {sg : List Pubkey} {seenRev : List Pubkey} {ms : List TxAccMeta}
    (hSz : ∀ m ∈ ms, (c2.acctOrEmpty m.key).data.size = (c1.acctOrEmpty m.key).data.size) :
    totalAccsBytes (txAccSpecsAux c2 allMetas sg seenRev ms) =
      totalAccsBytes (txAccSpecsAux c1 allMetas sg seenRev ms) := by
  induction ms generalizing seenRev with
  | nil => rfl
  | cons m rest ih =>
    unfold totalAccsBytes txAccSpecsAux
    simp only [List.length_cons, accOffsetNat]
    have hHead := hSz m (List.mem_cons_self ..)
    have hRest := ih (seenRev := m.key :: seenRev) (fun x hx => hSz x (List.mem_cons_of_mem _ hx))
    unfold totalAccsBytes at hRest
    rw [hRest]
    congr 1
    cases findKeyIdx m.key seenRev.reverse with
    | some _ => rfl
    | none => simp only [SerializedAccSpec.stride, hHead]

theorem agaveTxBounds_of_sizes_eq {c1 c2 : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c1 metas sg ix)
    (hSz : ∀ m ∈ metas, (c2.acctOrEmpty m.key).data.size = (c1.acctOrEmpty m.key).data.size) :
    AgaveTxBounds c2 metas sg ix := by
  refine ⟨hB.1, fun m hm => ?_, ?_⟩
  · rw [hSz m hm]
    exact hB.2.1 m hm
  · unfold txAccSpecs
    rw [totalAccsBytes_txAccSpecsAux_eq hSz]
    exact hB.2.2

end Percolator.Verify.TypedLiqSameMktWitnessDecode

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktWitnessDecode."
