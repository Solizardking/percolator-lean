/-
  Issue #161 (Constructive Tx 2 Proof for the 3-Tx Same-Market Witness, `defaultCpiHandler`):
  Proves `wStep2 = .ok () wPost2` (Bob's opposite-side mode-0 bankruptcy with active proportional
  ADL: `oiLong: 800_000 -> 600_000`, `buffer: 1000 -> 900`, `status = STATUS_ACTIVE`) and exact
  `wChain2` post-state symbolically via `TxSlotBundle` (ZERO `decide +kernel` on `SolanaM`).
-/
import Percolator.Verify.TypedLiqSameMktWitnessTx2Step
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqSameMktWitnessTx2

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Exists Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedLiqMode1StackFrame Percolator.Verify.TypedLiqChainCommit
open Percolator.Verify.TypedLiqMode1Chain Percolator.Verify.TypedLiquidationExists
open Percolator.Verify.TypedLiqSameMktWitnessData Percolator.Verify.TypedLiqSameMktWitnessDecode
open Percolator.Verify.TypedLiqSameMktWitnessTx1Prep Percolator.Verify.TypedLiqSameMktWitnessTx1
open Percolator.Verify.TypedLiqSameMktWitnessTx2Prep Percolator.Verify.TypedLiqSameMktWitnessTx2Step

private theorem commitTx_slot_eq (c : Chain) (m : List TxAccMeta) (sg : List Pubkey) (s : SvmState) :
    (commitTx c m sg s).slot = c.slot := rfl

private theorem wChain1_slot : wChain1.slot = 100 :=
  (commitTx_slot_eq wChain0 wMetas1 wSg1 wPost1).trans rfl

attribute [local irreducible] serializeTx wChain1

private theorem tx2_on_chain (c1 : Chain)
    (hB2 : AgaveTxBounds c1 wMetas2 wSg2 wIx2) (hSlot1 : c1.slot = 100)
    (hDex1 : c1.accts wDexKey = some ⟨wDexKey, wProgId, 1000000, wDexData, false⟩)
    {m1 : ChainAcct} (hm1 : c1.accts wMktKey = some m1) (hm1Own : m1.owner = wProgId)
    (hm1Sz : m1.data.size = Market.size.toNat) (hm1Rd : Market.readBytes m1.data = bumped wM1Val)
    (hBob1 : c1.accts wBobKey = some ⟨wBobKey, wProgId, 1000000, wBobData, false⟩)
    (hVault1 : c1.accts wVaultKey = some ⟨wVaultKey, splTokenProgId, 1000000, wZeros 165, false⟩)
    (hLiq1 : c1.accts wLiqTokKey = some ⟨wLiqTokKey, splTokenProgId, 1000000, wZeros 165, false⟩)
    (hMint1 : c1.accts wMintKey = some ⟨wMintKey, splTokenProgId, 1000000, wZeros 82, false⟩)
    (hSz1 : ∀ m ∈ wMetas3, (c1.acctOrEmpty m.key).data.size = (wChain0.acctOrEmpty m.key).data.size) :
    ∃ sPost,
      Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
        (serializeTxWithCpi c1 wMetas2 wSg2 wIx2 wProgId defaultCpiHandler) = .ok () sPost ∧
      (∃ d2, (commitTx c1 wMetas2 wSg2 sPost).accts wDexKey = some d2 ∧ d2.owner = wProgId ∧
        d2.data.size = Dex.size.toNat ∧ Dex.readBytes d2.data = wD2Val) ∧
      (∃ m2, (commitTx c1 wMetas2 wSg2 sPost).accts wMktKey = some m2 ∧ m2.owner = wProgId ∧
        m2.data.size = Market.size.toNat ∧ Market.readBytes m2.data = wM2Post) ∧
      (∀ k, k ≠ wDexKey → k ≠ wMktKey → k ≠ wBobKey →
        (commitTx c1 wMetas2 wSg2 sPost).accts k = c1.accts k) ∧
      (∀ m ∈ wMetas3,
        ((commitTx c1 wMetas2 wSg2 sPost).acctOrEmpty m.key).data.size = (wChain0.acctOrEmpty m.key).data.size) := by
  let b := mkB2 c1 hB2
  have nd := mkB2_nonDup c1 hB2
  have wr := mkB2_writable c1 hB2
  have ad := slot_acct b (i := 0) hDex1
  have am := slot_acct b (i := 1) hm1
  have hSz0 : wDexData.size = Dex.size.toNat ∧ wBobData.size = portfolioLayout.totalSize.toNat :=
    ⟨by decide +kernel, by decide +kernel⟩
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := by
    rw [ad, hSz0.1]
    exact Nat.le_refl _
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := by
    rw [am, hm1Sz]
    exact Nat.le_refl _
  obtain ⟨sPost, hStep2Eq, writes, hDexPost, hMktPost⟩ :=
    tx2_exec_on_chain c1 hB2 hSlot1 hDex1 hm1 hm1Own hm1Sz hm1Rd hBob1 hVault1 hMint1
  have read (j : Fin 7) (hj : j.val ∈ [0, 1, 2, 3, 5]) :=
    ConstructiveChainAuto.fwd_commitTx_readback (b := b) (written := [0, 1, 2]) writes ⟨nd j, wr j hj⟩
  have untouched (k : Pubkey) (hd : k ≠ wDexKey) (hm : k ≠ wMktKey) (hb : k ≠ wBobKey) :
      (commitTx c1 wMetas2 wSg2 sPost).accts k = c1.accts k := by
    apply b.commitTx_untouched_of_memStackOr rfl (writes.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    · intro j _ eq mem
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
      rcases mem with e | e | e
      · exact hd (by simpa only [show j = 0 from Fin.ext e] using! eq.symm)
      · exact hm (by simpa only [show j = 1 from Fin.ext e] using! eq.symm)
      · exact hb (by simpa only [show j = 2 from Fin.ext e] using! eq.symm)
    · intro absent
      have nq : wLiqTokKey ≠ k := fun e =>
        Option.some_ne_none _ (hLiq1.symm.trans ((congrArg c1.accts e).trans absent))
      have nv : wVaultKey ≠ k := fun e =>
        Option.some_ne_none _ (hVault1.symm.trans ((congrArg c1.accts e).trans absent))
      simp [wMetas2, metaIsWritable, beq_false_of_ne hd.symm, beq_false_of_ne hm.symm,
        beq_false_of_ne hb.symm, beq_false_of_ne nq, beq_false_of_ne nv]
  have hSz0' : ((commitTx c1 wMetas2 wSg2 sPost).acctOrEmpty wDexKey).data.size =
      (wChain0.acctOrEmpty wDexKey).data.size :=
    (read 0 (by decide)).data_size_eq.trans (hSz1 ⟨wDexKey, true⟩ (by decide))
  have hSz1' : ((commitTx c1 wMetas2 wSg2 sPost).acctOrEmpty wMktKey).data.size =
      (wChain0.acctOrEmpty wMktKey).data.size :=
    (read 1 (by decide)).data_size_eq.trans (hSz1 ⟨wMktKey, true⟩ (by decide))
  have hSzU {k : Pubkey} (h0 : k ≠ wDexKey) (h1' : k ≠ wMktKey) (h2 : k ≠ wBobKey)
      (hm : ⟨k, true⟩ ∈ wMetas3 ∨ ⟨k, false⟩ ∈ wMetas3) :
      ((commitTx c1 wMetas2 wSg2 sPost).acctOrEmpty k).data.size = (wChain0.acctOrEmpty k).data.size := by
    have hEq : ((commitTx c1 wMetas2 wSg2 sPost).acctOrEmpty k).data.size = (c1.acctOrEmpty k).data.size := by
      unfold Chain.acctOrEmpty
      rw [untouched k h0 h1' h2]
    rcases hm with hm | hm
    · exact hEq.trans (hSz1 ⟨k, true⟩ hm)
    · exact hEq.trans (hSz1 ⟨k, false⟩ hm)
  refine ⟨sPost, hStep2Eq,
    ⟨_, (read 0 (by decide)).lookup, (read 0 (by decide)).owner_eq.trans (by rw [ad]),
      (read 0 (by decide)).data_size_eq.trans (by
        rw [ad]
        exact hSz0.1),
      ((read 0 (by decide)).readStruct (svm_codec Dex) ds).trans hDexPost⟩,
    ⟨_, (read 1 (by decide)).lookup, (read 1 (by decide)).owner_eq.trans (by
      rw [am]
      exact hm1Own),
      (read 1 (by decide)).data_size_eq.trans (by
        rw [am]
        exact hm1Sz),
      ((read 1 (by decide)).readStruct (svm_codec Market) ms).trans hMktPost⟩,
    untouched, fun m hm => ?_⟩
  simp only [wMetas3, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hSz0'
  · exact hSz1'
  · exact hSzU (by decide) (by decide) (by decide) (Or.inl (by decide))
  · exact hSzU (by decide) (by decide) (by decide) (Or.inl (by decide))
  · exact hSzU (by decide) (by decide) (by decide) (Or.inr (by decide))
  · exact hSzU (by decide) (by decide) (by decide) (Or.inl (by decide))
  · exact hSzU (by decide) (by decide) (by decide) (Or.inr (by decide))
  · exact hSzU (by decide) (by decide) (by decide) (Or.inl (by decide))
  · exact hSzU (by decide) (by decide) (by decide) (Or.inr (by decide))

theorem wStep2_constructive :
    wStep2 = .ok () wPost2 ∧
    (∃ d2, wChain2.accts wDexKey = some d2 ∧ d2.owner = wProgId ∧
      d2.data.size = Dex.size.toNat ∧ Dex.readBytes d2.data = wD2Val) ∧
    (∃ m2, wChain2.accts wMktKey = some m2 ∧ m2.owner = wProgId ∧
      m2.data.size = Market.size.toNat ∧ Market.readBytes m2.data = wM2Post) ∧
    (∀ k, k ≠ wDexKey → k ≠ wMktKey → k ≠ wBobKey → wChain2.accts k = wChain1.accts k) ∧
    (∀ m ∈ wMetas3, (wChain2.acctOrEmpty m.key).data.size = (wChain0.acctOrEmpty m.key).data.size) := by
  have h1 := wStep1_constructive
  have hA := wChain0_accts_core
  obtain ⟨m1, hm1, hm1Own, hm1Sz, hm1Rd⟩ := h1.2.2.1
  have hB2 := agaveTxBounds_of_sizes_eq wBounds0.2.1 h1.2.2.2.2.2.1
  obtain ⟨sPost, hEq, hD2, hM2, hUnt, hSz⟩ := tx2_on_chain wChain1
    hB2
    wChain1_slot
    (h1.2.1.trans hA.1) hm1 hm1Own hm1Sz hm1Rd
    ((h1.2.2.2.2.1 wBobKey (by decide) (by decide) (by decide)).trans hA.2.2.2.2.2.2.1)
    ((h1.2.2.2.2.1 wVaultKey (by decide) (by decide) (by decide)).trans hA.2.2.2.2.1)
    ((h1.2.2.2.2.1 wLiqTokKey (by decide) (by decide) (by decide)).trans hA.2.2.2.1)
    ((h1.2.2.2.2.1 wMintKey (by decide) (by decide) (by decide)).trans hA.2.2.2.2.2.2.2.1)
    h1.2.2.2.2.2.2
  have hEq' : wStep2 = .ok () sPost :=
    (dispatch_eq_handleLiquidate hB2 (by decide) (by decide)).trans hEq
  have hp2 : wPost2 = sPost := stepState_ok hEq'
  have hc2 : wChain2 = commitTx wChain1 wMetas2 wSg2 sPost := congrArg (commitTx wChain1 wMetas2 wSg2) hp2
  rw [hp2, hc2]
  exact ⟨hEq', hD2, hM2, hUnt, hSz⟩

end Percolator.Verify.TypedLiqSameMktWitnessTx2

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktWitnessTx2."
