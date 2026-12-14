import Percolator.Verify.TypedRewardLinkedKeySafe
import Percolator.Verify.TypedRewardDbOp3Pres

/-!
Bidirectional handler-stripping equivalence for `RewardModule` Op 3 (`handleSettleEpoch`),
yielding `SucceedsLinked ↔ Succeeds`, `CompleteRewardDbInv` preservation under `rewardLinkedCpi`,
and SPL-burn liveness transfer.
-/
namespace Percolator.Verify.TypedRewardLinkedOp3

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.TypedRewardDbOp3Pres
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardLinkedStrip
open Percolator.Verify.TypedRewardLinkedStripCpi
open Percolator.Verify.TypedRewardLinkedCpiEq
open Percolator.Verify.TypedRewardLinkedCpiEq2
open Percolator.Verify.TypedRewardLinkedOp02
open Percolator.Verify.TypedRewardLinkedKeySafe

private theorem agnostic_op3_tail (cData eData : Ptr)
    (qPot virtBids totBids epId quotePaid : UInt64) :
    Agnostic (do
      let rollover ← checkedSub64 qPot quotePaid Err.arithmeticOverflow
      let prevRate ← loadU64 cData RewOff.reserveRateE6
      let nextRate ← nextReserveRateU64 prevRate qPot totBids virtBids
      storeU8 eData EpochOff.settled 1
      storeU64 eData EpochOff.quotePaid quotePaid
      storeU64 cData RewOff.activeQuote 0
      let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) rollover
      let newPend ← checkedAdd64 (← loadU64 cData RewOff.pendingClaims) quotePaid
      let newTotQ := RewardModule.satAdd64 (← loadU64 cData RewOff.totalQuoteSpent) quotePaid
      let newTotB := RewardModule.satAdd64 (← loadU64 cData RewOff.totalTargetBurned) totBids
      storeU64 cData RewOff.rolloverQuote newRoll
      storeU64 cData RewOff.pendingClaims newPend
      storeU64 cData RewOff.totalQuoteSpent newTotQ
      storeU64 cData RewOff.totalTargetBurned newTotB
      storeU64 cData RewOff.reserveRateE6 nextRate
      log64 EVT_SETTLE_EPOCH epId quotePaid totBids nextRate) :=
  agnostic_bind (agnostic_checkedSub64 _ _ _) fun _ =>
  agnostic_bind (agnostic_loadU64 _ _) fun _ =>
  agnostic_bind (agnostic_nextReserveRateU64 _ _ _ _) fun _ =>
  agnostic_bind (agnostic_storeU8 _ _ _) fun _ =>
  agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
  agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
  agnostic_bind (agnostic_loadU64 _ _) fun _ =>
  agnostic_bind (agnostic_checkedAdd64 _ _) fun _ =>
  agnostic_bind (agnostic_loadU64 _ _) fun _ =>
  agnostic_bind (agnostic_checkedAdd64 _ _) fun _ =>
  agnostic_bind (agnostic_loadU64 _ _) fun _ =>
  agnostic_bind (agnostic_loadU64 _ _) fun _ =>
  agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
  agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
  agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
  agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
  agnostic_bind (agnostic_storeU64 _ _ _) fun _ => agnostic_log64 _ _ _ _ _

private theorem handleSettleEpoch_link_eq {a : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c : AccountDb} {t : RewardDbTxn}
    (inv : CompleteRewardDbInv a L c) (hDist : CoreProgramIdsDistinct L coreProgId)
    (hb : t.Bound L c) :
    handleSettleEpoch ACC_MEM_LO (addLink coreProgId (t.serialize L c)) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (handleSettleEpoch ACC_MEM_LO (t.serialize L c)) := by
  unfold handleSettleEpoch
  refine step_pure (agnostic_parseIxOnly _) (pureM_parseIxOnly _) fun tup hP => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ hReqN => ?_
  have hLen6 : 6 ≤ t.metas.length :=
    slot_len_ge hb hP (by decide) (of_decide_eq_true (require_ok_elim hReqN).1)
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  have hCfg0 : tup.2.1 = V t c 0 :=
    congrArg (fun x => x.2.1) (SvmStep.ok.inj (hP.symm.trans hv.parseIxOnly_valid)).1
  rw [hCfg0]
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun ep hC1 => ?_
  have h1 : ep = V t c 1 := (SvmStep.ok.inj (hC1.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h1]
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun au hC2 => ?_
  have h2 : au = V t c 2 := (SvmStep.ok.inj (hC2.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h2]
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun esc hC3 => ?_
  have h3 : esc = V t c 3 := (SvmStep.ok.inj (hC3.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h3]
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun tm hC4 => ?_
  have h4 : tm = V t c 4 := (SvmStep.ok.inj (hC4.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h4]
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun tp hC5 => ?_
  have h5 : tp = V t c 5 := (SvmStep.ok.inj (hC5.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h5]
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ hNd0 => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ _ => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ _ => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ _ => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ _ => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ hNd5 => ?_
  refine step_pure (agnostic_isWritable _) (PureM.isWritable _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_isWritable _) (PureM.isWritable _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_checkRewardCfg _ _) (pureM_checkRewardCfg _ _) fun _ hCfgOk => ?_
  refine step_pure (agnostic_checkEpochAcc _ _ _) (pureM_checkEpochAcc _ _ _) fun _ _ => ?_
  refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_loadU8 _ _) (PureM.loadU8 _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  have hCfgLen := checkRewardCfg_len hCfgOk
  have hKS0 := keySafe_init L c t (V t c 5) (minSp := 497) (by decide)
  refine step_link agnostic_getSlot fun _ s1 hSlot => ?_
  have hSlotProps := getSlot_props ⟨Nat.le_trans (by decide : 41 ≤ 497) hKS0.2.2.1, hKS0.2.2.2.1⟩ hSlot
  refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun eqTp hEqTp => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ hReqTp => ?_
  have hEqTp' : pubkeyEq (V t c 5).keyPtr ((V t c 0).dataPtr + RewOff.targetTokProg) s1 =
      .ok true s1 := by
    have hT := (require_ok_elim hReqTp).1
    subst hT
    exact hEqTp
  obtain ⟨hNe0, hLo5, hNW5⟩ := tp_ne_core_after_getSlot inv hDist hb (by omega) (by omega)
    hNd0 hNd5 hCfgLen hSlotProps.2.2 hEqTp'
  have hKS1 := keySafe_getSlot hLo5 hNW5 hKS0 hSlot
  refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun qPot _ => ?_
  refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun virtBids _ => ?_
  refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun totBids _ => ?_
  refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun epId _ => ?_
  refine step_pure (agnostic_loadU8 _ _) (PureM.loadU8 _ _) fun bump _ => ?_
  refine step_pure (agnostic_loadU8 _ _) (PureM.loadU8 _ _) fun burnMode _ => ?_
  by_cases hPos : (totBids > 0)
  · simp only [hPos, ↓reduceIte]
    refine step_pure (agnostic_checkedAdd64 _ _) (PureM.checkedAdd64 _ _) fun denom _ => ?_
    refine step_link (agnostic_mulDiv64 _ _ _) fun qPaid s2 hMd => ?_
    have hKS2 := keySafe_mulDiv64 hLo5 hNW5 hKS1 hMd
    have hNe2 : accKey s2 (V t c 5) ≠ coreProgId := by
      rw [keySafe_accKey hNW5 hKS2]
      exact hNe0
    by_cases hBm : (burnMode == 0) = true
    · simp only [hBm, ↓reduceIte]
      have hSpLo : 344 ≤ s2.stackSp.toNat := Nat.le_trans (by decide : 344 ≤ 448) hKS2.2.2.1
      exact step_tail
        (tokenBurnSigned_link_eq hKS2.1 hKS2.2.1 hSpLo hKS2.2.2.2.1 hLo5 hNW5 hNe2)
        (fun _ => agnostic_op3_tail (V t c 0).dataPtr (V t c 1).dataPtr qPot virtBids totBids epId qPaid)
    · simp only [hBm]
      refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
      refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun sink _ => ?_
      refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ _ => ?_
      refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
      refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
      refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
      refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
      refine step_pure (agnostic_loadU8 _ _) (PureM.loadU8 _ _) fun tDec _ => ?_
      exact step_tail
        (tokenTransferCheckedSigned_link_eq hKS2.1 hKS2.2.1 hKS2.2.2.1 hKS2.2.2.2.1 hLo5 hNW5 hNe2)
        (fun _ => agnostic_op3_tail (V t c 0).dataPtr (V t c 1).dataPtr qPot virtBids totBids epId qPaid)
  · simp only [hPos, ↓reduceIte]
    exact agnostic_op3_tail (V t c 0).dataPtr (V t c 1).dataPtr qPot virtBids totBids epId 0 s1 _ _

theorem dispatch_linked_eq_op3 {a : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c : AccountDb} {t : RewardDbTxn}
    (inv : CompleteRewardDbInv a L c) (hDist : CoreProgramIdsDistinct L coreProgId)
    (hb : t.Bound L c) (hop : byteArrayRead t.ix 0 = 3) :
    RewardModule.dispatch ACC_MEM_LO (serializeLinked t L coreProgId c) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (RewardModule.dispatch ACC_MEM_LO (t.serialize L c)) :=
  dispatch_op_link_eq hb hop (handleSettleEpoch_link_eq inv hDist hb)

theorem succeedsLinked_iff_op3 {a : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c d : AccountDb} {t : RewardDbTxn}
    (inv : CompleteRewardDbInv a L c) (hDist : CoreProgramIdsDistinct L coreProgId)
    (hb : t.Bound L c) (hop : byteArrayRead t.ix 0 = 3) :
    SucceedsLinked t L coreProgId c d ↔ t.Succeeds L c d :=
  succeedsLinked_iff_of_dispatch_eq (dispatch_linked_eq_op3 inv hDist hb hop)

theorem op3_linked_preserves_inv {a e : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c d : AccountDb} {t : RewardDbTxn}
    (inv : CompleteRewardDbInv a L c) (hDist : CoreProgramIdsDistinct L coreProgId)
    (unsigned : a ∉ t.signers) (hb : t.Bound L c) (hop : byteArrayRead t.ix 0 = 3)
    (act : L.activeEpoch? = some e) (ep : AtKey t 1 e)
    (run : SucceedsLinked t L coreProgId c d) :
    CompleteRewardDbInv a (L.settle e) d :=
  op3 ⟨inv, unsigned, hop, hb, (succeedsLinked_iff_op3 inv hDist hb hop).mp run⟩ act ep

end Percolator.Verify.TypedRewardLinkedOp3

#print axioms Percolator.Verify.TypedRewardLinkedOp3.dispatch_linked_eq_op3
#print axioms Percolator.Verify.TypedRewardLinkedOp3.op3_linked_preserves_inv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedOp3."
