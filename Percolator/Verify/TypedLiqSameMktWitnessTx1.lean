/-
  Issue #161 (Constructive Tx 1 Proof for the 3-Tx Same-Market Witness, `defaultCpiHandler`):
  Proves `wStep1 = .ok () wPost1` and exact `wChain1` post-state symbolically via `TxSlotBundle`
  with ZERO `decide +kernel` on `SolanaM`/`handleLiquidate`/`serializeTxWithCpi`.
-/
import Percolator.Verify.TypedLiqSameMktWitnessTx1Step
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqSameMktWitnessTx1

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Exists Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedLiqChainCommit Percolator.Verify.TypedLiqMode1Chain
open Percolator.Verify.TypedLiquidationExists
open Percolator.Verify.TypedLiqSameMktWitnessData Percolator.Verify.TypedLiqSameMktWitnessDecode
open Percolator.Verify.TypedLiqSameMktWitnessTx1Prep Percolator.Verify.TypedLiqSameMktWitnessTx1Step

attribute [local irreducible] serializeTx

theorem wStep1_constructive :
    wStep1 = .ok () wPost1 ∧
    wChain1.accts wDexKey = wChain0.accts wDexKey ∧
    (∃ m1, wChain1.accts wMktKey = some m1 ∧ m1.owner = wProgId ∧
      m1.data.size = Market.size.toNat ∧ Market.readBytes m1.data = bumped wM1Val) ∧
    (∃ a1, wChain1.accts wAliceKey = some a1 ∧ a1.owner = wProgId ∧
      a1.data.size = portfolioLayout.totalSize.toNat ∧
      PortfolioHeader.readBytes a1.data = wA1Post ∧
      portfolioLayout.readSlotBytes a1.data 0 = wAL1Post ∧
      ∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes a1.data j = default) ∧
    (∀ k, k ≠ wMktKey → k ≠ wAliceKey → k ≠ wTakerKey → wChain1.accts k = wChain0.accts k) ∧
    (∀ m ∈ wMetas2, (wChain1.acctOrEmpty m.key).data.size = (wChain0.acctOrEmpty m.key).data.size) ∧
    (∀ m ∈ wMetas3, (wChain1.acctOrEmpty m.key).data.size = (wChain0.acctOrEmpty m.key).data.size) := by
  let b := wB1
  have nd := wB1_nonDup
  have wr := wB1_writable
  have hA := wChain0_accts_core
  have hSz0 := wSz0_data
  have am := slot_acct b (i := 1) hA.2.1
  have af := slot_acct b (i := 2) hA.2.2.1
  have ms : Market.size.toNat ≤ (b.acct 1).data.size :=
    Nat.le_of_eq (hSz0.2.1.symm.trans (congrArg (fun a => a.data.size) am).symm)
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size :=
    Nat.le_of_eq (hSz0.2.2.1.symm.trans (congrArg (fun a => a.data.size) af).symm)
  obtain ⟨hStep1Eq, writes, hMktPost, hHdrPost, hLegPost, hOthPost⟩ := wStep1_exec
  have read (j : Fin 9) (hj : j.val ∈ [0, 1, 2, 3, 5, 7]) :=
    ConstructiveChainAuto.fwd_commitTx_readback (b := b) (written := [1, 2, 7]) writes ⟨nd j, wr j hj⟩
  have frT (j : Nat) (hj : j < 8) : portfolioLayout.readSlotBytes
      (wChain1.acctOrEmpty (b.key 2)).data j = Leg.read wPost1 (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat] using!
      (TypedArrayAuto.StructArrayLens.slotReadback_codec (L := legLayout) portfolioLayout.elem
        (read 2 (by decide)) fs (by decide) hj).symm
  have untouched (k : Pubkey) (hm : k ≠ wMktKey) (hf : k ≠ wAliceKey) (hk : k ≠ wTakerKey) :
      wChain1.accts k = wChain0.accts k := by
    apply b.commitTx_untouched_of_memStackOr rfl (writes.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    · intro j _ eq mem
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
      rcases mem with e | e | e
      · exact hm (by simpa only [show j = 1 from Fin.ext e] using! eq.symm)
      · exact hf (by simpa only [show j = 2 from Fin.ext e] using! eq.symm)
      · exact hk (by simpa only [show j = 7 from Fin.ext e] using! eq.symm)
    · intro absent
      by_cases hd : k = wDexKey
      · exact (Option.some_ne_none _ (hA.1.symm.trans ((congrArg wChain0.accts hd.symm).trans absent))).elim
      · have nq : wLiqTokKey ≠ k := fun e =>
          Option.some_ne_none _ (hA.2.2.2.1.symm.trans ((congrArg wChain0.accts e).trans absent))
        have nv : wVaultKey ≠ k := fun e =>
          Option.some_ne_none _ (hA.2.2.2.2.1.symm.trans ((congrArg wChain0.accts e).trans absent))
        simp [wMetas1, metaIsWritable, beq_false_of_ne (Ne.symm hd), beq_false_of_ne hm.symm,
          beq_false_of_ne hf.symm, beq_false_of_ne hk.symm, beq_false_of_ne nq, beq_false_of_ne nv]
  have hSz1 : (wChain1.acctOrEmpty wMktKey).data.size = (wChain0.acctOrEmpty wMktKey).data.size :=
    (read 1 (by decide)).data_size_eq
  have hSz2 : (wChain1.acctOrEmpty wAliceKey).data.size = (wChain0.acctOrEmpty wAliceKey).data.size :=
    (read 2 (by decide)).data_size_eq
  have hSz7 : (wChain1.acctOrEmpty wTakerKey).data.size = (wChain0.acctOrEmpty wTakerKey).data.size :=
    (read 7 (by decide)).data_size_eq
  have hSzU {k : Pubkey} (h1 : k ≠ wMktKey) (h2 : k ≠ wAliceKey) (h3 : k ≠ wTakerKey) :
      (wChain1.acctOrEmpty k).data.size = (wChain0.acctOrEmpty k).data.size := by
    unfold Chain.acctOrEmpty
    rw [untouched k h1 h2 h3]
  refine ⟨hStep1Eq, untouched wDexKey (by decide) (by decide) (by decide),
    ⟨_, (read 1 (by decide)).lookup, (read 1 (by decide)).owner_eq.trans (by rw [am]),
      hSz1.trans (by
        rw [Chain.acctOrEmpty, hA.2.1]
        exact hSz0.2.1),
      ((read 1 (by decide)).readStruct (svm_codec Market) ms).trans hMktPost⟩,
    ⟨_, (read 2 (by decide)).lookup, (read 2 (by decide)).owner_eq.trans (by rw [af]),
      hSz2.trans (by
        rw [Chain.acctOrEmpty, hA.2.2.1]
        exact hSz0.2.2.1),
      ((read 2 (by decide)).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)).trans hHdrPost,
      (frT 0 (by decide)).trans hLegPost, fun j hj ne => ?_⟩,
    untouched, fun m hm => ?_, fun m hm => ?_⟩
  · have hj' : (UInt64.ofNat j).toNat < 8 := by simpa only [legLayout.ofNat_toNat_of_lt hj] using hj
    exact (frT j hj).trans (hOthPost (UInt64.ofNat j) hj' fun eq => ne
      ((legLayout.ofNat_toNat_of_lt hj).symm.trans (congrArg UInt64.toNat eq)))
  · simp only [wMetas2, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hSzU (by decide) (by decide) (by decide)
    · exact hSz1
    · exact hSzU (by decide) (by decide) (by decide)
    · exact hSzU (by decide) (by decide) (by decide)
    · exact hSzU (by decide) (by decide) (by decide)
    · exact hSzU (by decide) (by decide) (by decide)
    · exact hSzU (by decide) (by decide) (by decide)
  · simp only [wMetas3, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hSzU (by decide) (by decide) (by decide)
    · exact hSz1
    · exact hSz2
    · exact hSzU (by decide) (by decide) (by decide)
    · exact hSzU (by decide) (by decide) (by decide)
    · exact hSzU (by decide) (by decide) (by decide)
    · exact hSzU (by decide) (by decide) (by decide)
    · exact hSz7
    · exact hSzU (by decide) (by decide) (by decide)

end Percolator.Verify.TypedLiqSameMktWitnessTx1

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktWitnessTx1."
