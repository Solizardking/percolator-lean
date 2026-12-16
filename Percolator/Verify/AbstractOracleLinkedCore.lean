import Percolator.Verify.AbstractOracleLinkedCoreOp
import Percolator.Verify.AbstractCoreAdminOps
import LeanSVM.Verify.Hygiene

/-!
Callee side of the linked Core `UpdateOracle` CPI (Issue #176).

`orc_callee_refines`: a clock-carrying callee run of `Core.dispatch` on a marshaled state that is
`CoreVaultStateEq` to the top-level `serializeTx c cpiMetas cpiSg cpiIx coreId` state and carries the
`UpdateOracle` opcode replays as the top-level compiled `handleUpdateOracle` on `c`. The replayed post-state
has the callee's memory, its commit refines the exact abstract `UpdateOracle` step
(`AbstractCoreAdminOps.compiled_op3_refines_abstract`), the data length word of callee slot 0 is the
market account size on `c`, and the market account is owned by Core before and after.
-/
namespace Percolator.Verify.AbstractOracleLinkedCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractOracleLinkedCoreOp
open Percolator.Verify.AbstractCoreAdminOps Percolator.Verify.AbstractSimpleSpecs

theorem orc_callee_refines {coreId : Pubkey} {c : AccountDb} {w : AbstractWorld} {cpiMetas : List TxAccMeta}
    {cpiSg : List Pubkey} {cpiIx : ByteArray} {cs cs' : SvmState} (hR : AbsRel coreId c w)
    (hAgB : AgaveTxBounds c cpiMetas cpiSg cpiIx)
    (hEq : CoreVaultStateEq cs (serializeTx c cpiMetas cpiSg cpiIx coreId))
    (hv : ValidSerializedInput cs ACC_MEM_LO (txAccSpecs c cpiMetas cpiSg) 18)
    (hOp : cs.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c cpiMetas cpiSg) + 8) = IxOp.updateOracle)
    (hDisp : coreDispatchClock c ACC_MEM_LO cs = .ok () cs') :
    ∃ t2 w', t2.mem = cs'.mem ∧ AbsRel coreId (commitTx c cpiMetas cpiSg t2) w' ∧ AbstractAdminStep w w' ∧
      ∃ h0 : 0 < cpiMetas.length,
        (t2.readU64 (accPtr ACC_MEM_LO (txAccSpecs c cpiMetas cpiSg) 0 + ABI.accDataLenOffset)).toNat =
          (c.acctOrEmpty (cpiMetas[0]'h0).key).data.size ∧
        (c.acctOrEmpty (cpiMetas[0]'h0).key).data.size = Market.size.toNat ∧
        (c.acctOrEmpty (cpiMetas[0]'h0).key).owner = coreId ∧
        ∀ a, (commitTx c cpiMetas cpiSg t2).accts (cpiMetas[0]'h0).key = some a → a.owner = coreId := by
  have hRunC := dispatch_updateOracle hv (by decide) hOp hDisp
  obtain ⟨t2, hRun2, hE⟩ := cr_handleUpdateOracle.replay _ _ _ _
    (⟨hEq, rfl, rfl, rfl, rfl, rfl, rfl⟩ : ClockStateEq (withChainClock c cs)
      (serializeTx c cpiMetas cpiSg cpiIx coreId)) hRunC
  obtain ⟨w', hR', hStep⟩ := compiled_op3_refines_abstract hR hAgB hRun2
  obtain ⟨⟨b, old, hOld, _⟩, hAll⟩ := oracle_effect hAgB hRun2
  obtain ⟨hOwnOld, hSz, _, hWrt, _, hFr⟩ := hAll b old hOld
  have h0 : 0 < cpiMetas.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) b.tx.hLen
  have hNd0 : ((txAccSpecs c cpiMetas cpiSg)[0]'(txAccSpecs_length c cpiMetas cpiSg ▸ h0)).isDup = false :=
    b.tx.hNonDup 0 (b.allNonDup 0)
  have hvC := serializeTx_valid_input_of_bounds c cpiMetas cpiSg cpiIx coreId hAgB
  have hKey : b.mktKey = (cpiMetas[0]'h0).key := rfl
  have hOE : c.acctOrEmpty (cpiMetas[0]'h0).key = old := AgaveAuto.acctOrEmpty_eq_of_lookup (hKey ▸ hOld)
  have hSzM : (c.acctOrEmpty (cpiMetas[0]'h0).key).data.size = Market.size.toNat := hOE ▸ hSz
  obtain ⟨h1, h2, h3, _, h5, h6⟩ := nonDup_slot_bounds hvC (k := 0) (txAccSpecs_length c cpiMetas cpiSg ▸ h0) hNd0
  have hF := (txAccSpecs_nonDup_fields c cpiMetas cpiSg h0 hNd0).2.2.2.2.2.2
  have hStH : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have n80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n88 : ABI.accDataOffset.toNat = 88 := rfl
  have hMS : Market.size.toNat = 464 := by decide
  have hDl : ((txAccSpecs c cpiMetas cpiSg)[0]'(txAccSpecs_length c cpiMetas cpiSg ▸ h0)).dataLen.toNat =
      Market.size.toNat := by
    rw [hF, hSzM]
    decide
  rw [h3, hDl] at h5
  have e80 : (accPtr ACC_MEM_LO (txAccSpecs c cpiMetas cpiSg) 0 + ABI.accDataLenOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c cpiMetas cpiSg) 0).toNat + 80 := u64_add_toNat_noWrap (by omega)
  have eD : b.mktData.toNat = (accPtr ACC_MEM_LO (txAccSpecs c cpiMetas cpiSg) 0).toNat + 88 := by
    change (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c cpiMetas cpiSg) 0)).toNat = _
    rw [AccountView.dataPtr]
    exact u64_add_toNat_noWrap (by omega)
  have hRd : t2.readU64 (accPtr ACC_MEM_LO (txAccSpecs c cpiMetas cpiSg) 0 + ABI.accDataLenOffset) =
      (serializeTx c cpiMetas cpiSg cpiIx coreId).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c cpiMetas cpiSg) 0 + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => hFr x (by
      unfold inSpan at hx
      rintro (hlt | hin)
      · omega
      · unfold inSpan at hin
        omega)
  have hOwnPre : (c.acctOrEmpty (cpiMetas[0]'h0).key).owner = coreId := hOE ▸ hOwnOld
  refine ⟨t2, w', hE.1.1.symm, hR', hStep, h0, ?_, hSzM, hOwnPre, fun a ha => ?_⟩
  · rw [hRd, h3, hDl, hSzM]
  · rw [commitTx_writable_at_slot c cpiMetas cpiSg t2 (hKey ▸ hWrt) (j := 0) h0 rfl hNd0] at ha
    cases ha
    have n40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have n32 : (32 : UInt64).toNat = 32 := rfl
    have eO : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c cpiMetas cpiSg) 0)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c cpiMetas cpiSg) 0).toNat + 40 := u64_add_toNat_noWrap (by omega)
    have hRdO : readPubkey t2 (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c cpiMetas cpiSg) 0)) =
        readPubkey (serializeTx c cpiMetas cpiSg cpiIx coreId)
          (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c cpiMetas cpiSg) 0)) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx => hFr x (by
        unfold inSpan at hx
        rintro (hlt | hin)
        · omega
        · unfold inSpan at hin
          omega)
    have hSlot0 := hvC.slotsValid 0 (txAccSpecs_length c cpiMetas cpiSg ▸ h0)
    simp only [ValidAccSlot, hNd0, Bool.false_eq_true, ↓reduceIte] at hSlot0
    exact hRdO.trans (hSlot0.2.2.2.2.2.1.trans ((txAccSpecs_nonDup_fields c cpiMetas cpiSg h0 hNd0).2.1.trans hOwnPre))

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedCore."
end Percolator.Verify.AbstractOracleLinkedCore
