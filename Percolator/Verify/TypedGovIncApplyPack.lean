import Percolator.Verify.TypedGovIncApplyCommit
import Percolator.Verify.TypedGovPropAuthStepB4

/-!
# Op-4 (`ApplyGovProposal`) `ApplyGeometry` & `commitTx` Pack Helper

Packages `ApplyGeometry` construction and `commitTx` post-state readbacks for slots `0` (`cfg`),
`2` (`applied`), and `3` (`target`, when `actionKind ∈ {0, 1}`) so `TypedGovPropAuthTrace` stays
compact.
-/

namespace Percolator.Verify.TypedGovIncApplyPack

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovernanceSpecs Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovPropAuthStepB4 Percolator.Verify.TypedGovIncApplyCommit

/-- Discharges `ApplyGeometry` for slots `0, 2, 3` of a valid Agave transaction. -/
theorem applyGov_geometry {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    (h0lt : 0 < metas.length) (h2lt : 2 < metas.length) (h3lt : 3 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ h2lt)).isDup = false)
    (hnd3 : ((txAccSpecs c metas sg)[3]'((txAccSpecs_length c metas sg).symm ▸ h3lt)).isDup = false) :
    ApplyGeometry (slotOf c metas sg 0) (slotOf c metas sg 2) (slotOf c metas sg 3) := by
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h208 : IncentiveConfig.size.toNat = 208 := rfl
  have h80 : AppliedProposal.size.toNat = 80 := rfl
  have h144 : IncentiveTarget.size.toNat = 144 := rfl
  exact ⟨slot_dataSpan_valid (pid := pid) hB h0lt hnd0 (by omega),
    slot_dataSpan_valid (pid := pid) hB h2lt hnd2 (by omega),
    slot_dataSpan_valid (pid := pid) hB h3lt hnd3 (by omega),
    slots_dataSpan_disj (pid := pid) hB h2lt h0lt (by decide) hnd2 hnd0 (by omega) (by omega),
    slots_dataSpan_disj (pid := pid) hB h2lt h3lt (by decide) hnd2 hnd3 (by omega) (by omega),
    slots_dataSpan_disj (pid := pid) hB h3lt h0lt (by decide) hnd3 hnd0 (by omega) (by omega)⟩

/-- Lifts `IncentiveConfig` (slot 0), `AppliedProposal` (slot 2), and (for `actionKind ∈ {0, 1}`)
    `IncentiveTarget` (slot 3) reads between `sPre`/`sPost` and `c`/`commitTx c metas sg sPost`. -/
theorem applyGov_commit_pack {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (h0lt : 0 < metas.length) (h1lt : 1 < metas.length)
    (h2lt : 2 < metas.length) (h3lt : 3 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ h2lt)).isDup = false)
    (hnd3 : ((txAccSpecs c metas sg)[3]'((txAccSpecs_length c metas sg).symm ▸ h3lt)).isDup = false)
    (hWr0 : metaIsWritable metas (metas[0]'h0lt).key = true)
    (hWr2 : metaIsWritable metas (metas[2]'h2lt).key = true)
    (hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = IncentiveConfig.size.toNat)
    (hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = AppliedProposal.size.toNat)
    (hLen0 : (serializeTx c metas sg ix pid).readU64 (slotOf c metas sg 0 + ABI.accDataLenOffset) =
      IncentiveConfig.size)
    (hLen2 : (serializeTx c metas sg ix pid).readU64 (slotOf c metas sg 2 + ABI.accDataLenOffset) =
      AppliedProposal.size)
    (hApply : handleApplyGovProposal ACC_MEM_LO (serializeTx c metas sg ix pid) = .ok () sPost)
    (hWr : WritesOnly (serializeTx c metas sg ix pid) sPost
      [(AccountView.dataPtr (slotOf c metas sg 0), IncentiveConfig.size),
       (AccountView.dataPtr (slotOf c metas sg 2), AppliedProposal.size),
       (AccountView.dataPtr (slotOf c metas sg 3), IncentiveTarget.size)]) :
    let c' := commitTx c metas sg sPost
    IncentiveConfig.readBytes (c'.acctOrEmpty (metas[0]'h0lt).key).data =
      IncentiveConfig.read sPost (AccountView.dataPtr (slotOf c metas sg 0)) ∧
    AppliedProposal.readBytes (c'.acctOrEmpty (metas[2]'h2lt).key).data =
      AppliedProposal.read sPost (AccountView.dataPtr (slotOf c metas sg 2)) ∧
    ((GovProposal.read (serializeTx c metas sg ix pid)
          (AccountView.dataPtr (slotOf c metas sg 1))).actionKind = 0 ∨
        (GovProposal.read (serializeTx c metas sg ix pid)
          (AccountView.dataPtr (slotOf c metas sg 1))).actionKind = 1 →
      IncentiveTarget.readBytes (c'.acctOrEmpty (metas[3]'h3lt).key).data =
        IncentiveTarget.read sPost (AccountView.dataPtr (slotOf c metas sg 3)) ∧
      IncentiveTarget.read (serializeTx c metas sg ix pid) (AccountView.dataPtr (slotOf c metas sg 3)) =
        IncentiveTarget.readBytes (c.acctOrEmpty (metas[3]'h3lt).key).data) := by
  have hPostCfg := commitTx_slot_readStruct (svm_codec IncentiveConfig) (pid := pid) hB h0lt hnd0
    hWr0 hSz0 ((applyGov_slot_dataLen_preserved hB h0lt h2lt h3lt hnd0 hnd2 hnd3 hSz0 hSz2 h0lt hnd0
      hWr (fun h => absurd h (by decide))).trans hLen0)
  have hPostApp := commitTx_slot_readStruct (svm_codec AppliedProposal) (pid := pid) hB h2lt hnd2
    hWr2 hSz2 ((applyGov_slot_dataLen_preserved hB h0lt h2lt h3lt hnd0 hnd2 hnd3 hSz0 hSz2 h2lt hnd2
      hWr (fun h => absurd h (by decide))).trans hLen2)
  refine ⟨hPostCfg, hPostApp, fun hK01 => ?_⟩
  obtain ⟨hWr3, hSz3⟩ := applyGov_target_wrt_and_size hB h1lt h3lt hnd3 hApply hK01
  have hInfo3 := serializeTx_slot_info c metas sg ix pid hB h3lt hnd3
  have hLen3 : (serializeTx c metas sg ix pid).readU64 (slotOf c metas sg 3 + ABI.accDataLenOffset) =
      IncentiveTarget.size := by
    change (serializeTx c metas sg ix pid).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3 + ABI.accDataLenOffset) = IncentiveTarget.size
    rw [hInfo3.2.2.2.2.2.2.1, hSz3]
    rfl
  have hPostT := commitTx_slot_readStruct (svm_codec IncentiveTarget) (pid := pid) hB h3lt hnd3 hWr3 hSz3
    ((applyGov_slot_dataLen_preserved hB h0lt h2lt h3lt hnd0 hnd2 hnd3 hSz0 hSz2 h3lt hnd3 hWr
      (fun _ => Nat.le_of_eq hSz3.symm)).trans hLen3)
  let tCodec : TypedStructCodec IncentiveTarget := svm_codec IncentiveTarget
  have hSp3 : SpanValid (AccountView.dataPtr (slotOf c metas sg 3)) IncentiveTarget.size :=
    slot_dataSpan_valid (pid := pid) hB h3lt hnd3 (by
      have : IncentiveTarget.size.toNat = 144 := rfl
      have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      omega)
  have hPreT : IncentiveTarget.read (serializeTx c metas sg ix pid)
      (AccountView.dataPtr (slotOf c metas sg 3)) =
      IncentiveTarget.readBytes (c.acctOrEmpty (metas[3]'h3lt).key).data :=
    (tCodec.readBytes_eq (ba := (c.acctOrEmpty (metas[3]'h3lt).key).data) hSp3
      fun idx hidx => (hInfo3.2.2.2.2.2.2.2.2.2 idx (by
        have : tCodec.size.toNat = 144 := rfl
        have : IncentiveTarget.size.toNat = 144 := rfl
        omega)).symm).symm
  exact ⟨hPostT, hPreT⟩

/-- Reads pre-state `IncentiveConfig` at non-dup slot `0` as `IncentiveConfig.readBytes`. -/
theorem applyGov_preCfg {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    (h0lt : 0 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    (hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = IncentiveConfig.size.toNat) :
    IncentiveConfig.read (serializeTx c metas sg ix pid) (AccountView.dataPtr (slotOf c metas sg 0)) =
      IncentiveConfig.readBytes (c.acctOrEmpty (metas[0]'h0lt).key).data := by
  have hInfo0 := serializeTx_slot_info c metas sg ix pid hB h0lt hnd0
  have hSP0 : SpanValid (AccountView.dataPtr (slotOf c metas sg 0)) IncentiveConfig.size :=
    slot_dataSpan_valid (pid := pid) hB h0lt hnd0 (by
      have : IncentiveConfig.size.toNat = 208 := rfl
      have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      omega)
  let cCodec : TypedStructCodec IncentiveConfig := svm_codec IncentiveConfig
  exact (cCodec.readBytes_eq (ba := (c.acctOrEmpty (metas[0]'h0lt).key).data) hSP0
    fun idx hidx => (hInfo0.2.2.2.2.2.2.2.2.2 idx (by
      have : cCodec.size.toNat = 208 := rfl
      have : IncentiveConfig.size.toNat = 208 := rfl
      omega)).symm).symm

end Percolator.Verify.TypedGovIncApplyPack

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovIncApplyPack."
