import Percolator.Verify.AbstractRewardOpenKeySafe
import Percolator.Verify.AbstractRewardDbOp3

/-!
Op 0 impossibility under `CompleteRewardDbInv` (`op0_linked_impossible`) and bidirectional
handler-stripping equivalence for Op 3 (`handleSettleEpoch`), yielding `SucceedsLinked ↔ Succeeds`
and `CompleteRewardDbInv` preservation under `rewardLinkedCpi`.
-/
namespace Percolator.Verify.AbstractRewardOpenOp3

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.SymExec LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountOpStart Percolator.Verify.AbstractRewardAccountOpBid
open Percolator.Verify.AbstractRewardAccountOpSettle Percolator.Verify.AbstractRewardAccountOpClaim
open Percolator.Verify.AbstractRewardAccountVerifiedTrace Percolator.Verify.AbstractRewardAccountLiveness
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.AbstractRewardFullTrace Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardDbSlots Percolator.Verify.AbstractRewardDbOp3
open Percolator.Verify.AbstractRewardOpenDefs Percolator.Verify.AbstractRewardOpenStrip
open Percolator.Verify.AbstractRewardOpenCpiEq2 Percolator.Verify.AbstractRewardOpenOpHelpers
open Percolator.Verify.AbstractRewardOpenKeySafe

theorem op0_linked_impossible {a : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c d : AccountDb} {t : RewardDbTxn}
    (hi : CompleteRewardDbInv a L c) (hb : t.Bound L c) (ho : byteArrayRead t.ix 0 = 0)
    (hOk : SucceedsLinked t L coreProgId c d) : False := by
  obtain ⟨_, u, ok, _⟩ := hOk
  obtain ⟨j⟩ := entryLinked hb ho ok
  have g := (compiled_init_iff j).mp ok
  unfold handleInitReward at g
  svm_symexec g 31
  cases j.parse.symm.trans hparse
  clear g
  have hv := validInput_linked (coreProgId := coreProgId) hb
  obtain ⟨m, hk, hm⟩ := Option.map_eq_some_iff.mp hb.cfg
  obtain ⟨hj, eq⟩ := List.getElem?_eq_some_iff.mp hk
  have nd := nonDup_of_marker_on_validInput hv (k := 0) (txAccSpecs_length c t.metas t.signers ▸ hj)
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp hrequireNonDup).1
  have hSer : (serializeLinked t L coreProgId c).mem = (serializeTx c t.metas t.signers t.ix L.progId).mem := by
    funext x
    rw [serializeLinked_mem]
    exact congrArg (fun st => st.mem x) (serializeTxWithCpi_default c t.metas t.signers t.ix L.progId)
  have hLenEq : (serializeLinked t L coreProgId c).readU64 (V t c 0 + ABI.accDataLenOffset) =
      (serializeTx c t.metas t.signers t.ix L.progId).readU64 (V t c 0 + ABI.accDataLenOffset) := by
    unfold SvmState.readU64 SvmState.readU32
    rw [hSer]
  have len := ChainLiveness.serializeTx_slot_accDataLen c t.metas t.signers t.ix L.progId hb.bounds hj nd
  have sz : 4 ≤ (c.acctOrEmpty t.metas[0].key).data.size := by
    have hn : UInt64.ofNat (c.acctOrEmpty t.metas[0].key).data.size = RewOff.size :=
      len.symm.trans (hLenEq.symm.trans hreq_4)
    have mm := congrArg UInt64.toNat hn
    rw [UInt64.toNat_ofNat'] at mm
    have h4 : 4 ≤ (c.acctOrEmpty t.metas[0].key).data.size % 2 ^ 64 := by
      rw [mm]
      decide
    exact Nat.le_trans h4 (Nat.mod_le _ _)
  have rd := serializeTx_slot_readU32 c t.metas t.signers t.ix L.progId hb.bounds hj nd 0 sz
  rw [eq, hm] at rd
  have hRdEq : (serializeLinked t L coreProgId c).readU32 ((V t c 0).dataPtr + 0) =
      (serializeTx c t.metas t.signers t.ix L.progId).readU32 ((V t c 0).dataPtr + 0) := by
    unfold SvmState.readU32
    rw [hSer]
  have mg : byteArrayReadU32 (dbData c L.cfgKey) 0 = MAGIC_REWARD := by
    have h := hi.epochs.cfgMagic
    change (byteArrayReadU64 _ 0).toUInt32 = _ at h
    unfold byteArrayReadU64 at h
    have shift (v : UInt64) : (v <<< 32).toUInt32 = 0 := by
      apply UInt32.toBitVec_inj.mp
      simp [UInt64.toBitVec_toUInt32]
    rwa [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64, shift, UInt32.or_zero] at h
  exact (by decide : (0 : UInt32) ≠ MAGIC_REWARD) ((hRdEq.symm.trans hreq_5).symm.trans (rd.trans mg))

private theorem swapCpiFree_op3_tail (cData eData : Ptr) (qPot virtBids totBids epId quotePaid : UInt64) :
    SwapCpiFree (do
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
  SwapCpiFree.bind (SwapCpiFree.checkedSub64 _ _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
  SwapCpiFree.bind (swapCpiFree_nextReserveRateU64 _ _ _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.storeU8 _ _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.checkedAdd64 _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.checkedAdd64 _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => swapCpiFree_log64 _ _ _ _ _

private theorem handleSettleEpoch_link_eq {a : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c : AccountDb} {t : RewardDbTxn} (inv : CompleteRewardDbInv a L c)
    (hDist : CoreProgramIdsDistinct L coreProgId) (hb : t.Bound L c) :
    handleSettleEpoch ACC_MEM_LO (addLink coreProgId (t.serialize L c)) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (handleSettleEpoch ACC_MEM_LO (t.serialize L c)) := by
  unfold handleSettleEpoch
  refine step_pure' (SwapCpiFree.parseIxOnly _) (pureM_parseIxOnly _) fun tup hP => ?_
  refine step_pure' (SwapCpiFree.require _ _) (PureM.require _ _) fun _ hReqN => ?_
  have hLen6 : 6 ≤ t.metas.length :=
    slot_len_ge hb hP (by decide) (of_decide_eq_true (require_ok_elim hReqN).1)
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  have hCfg0 : tup.2.1 = V t c 0 :=
    congrArg (fun x => x.2.1) (SvmStep.ok.inj (hP.symm.trans hv.parseIxOnly_valid)).1
  rw [hCfg0]
  iterate 5 (refine step_cursor hb (by omega) ?_)
  refine step_pure' (swapCpiFree_requireNonDup _) (pureM_requireNonDup _) fun _ hNd0 => ?_
  iterate 4 peel1_link
  refine step_pure' (swapCpiFree_requireNonDup _) (pureM_requireNonDup _) fun _ hNd5 => ?_
  iterate 4 peel1_link
  refine step_pure' (swapCpiFree_checkRewardCfg _ _) (pureM_checkRewardCfg _ _) fun _ hCfgOk => ?_
  refine step_pure' (swapCpiFree_checkEpochAcc _ _ _) (pureM_checkEpochAcc _ _ _) fun _ _ => ?_
  iterate 6 peel1_link
  have hCfgLen := checkRewardCfg_len hCfgOk
  have hKS0 := keySafe_init L c t (V t c 5) (minSp := 497) (by decide)
  refine step_link swapCpiFree_getSlot fun _ s1 hSlot => ?_
  have hSlotProps := getSlot_props ⟨Nat.le_trans (by decide : 41 ≤ 497) hKS0.2.2.1, hKS0.2.2.2.1⟩ hSlot
  iterate 6 peel1_link
  refine step_pure' (SwapCpiFree.pubkeyEq _ _) (PureM.pubkeyEq _ _) fun eqTp hEqTp => ?_
  refine step_pure' (SwapCpiFree.require _ _) (PureM.require _ _) fun _ hReqTp => ?_
  have hEqTp' : pubkeyEq (V t c 5).keyPtr ((V t c 0).dataPtr + RewOff.targetTokProg) s1 = .ok true s1 := by
    have hT := (require_ok_elim hReqTp).1
    subst hT
    exact hEqTp
  obtain ⟨hNe0, hLo5, hNW5⟩ := tp_ne_core_after_getSlot inv hDist hb (by omega) (by omega)
    hNd0 hNd5 hCfgLen hSlotProps.2.2 hEqTp'
  have hKS1 := keySafe_getSlot hLo5 hNW5 hKS0 hSlot
  refine step_pure' (SwapCpiFree.loadU64 _ _) (PureM.loadU64 _ _) fun qPot _ => ?_
  refine step_pure' (SwapCpiFree.loadU64 _ _) (PureM.loadU64 _ _) fun virtBids _ => ?_
  refine step_pure' (SwapCpiFree.loadU64 _ _) (PureM.loadU64 _ _) fun totBids _ => ?_
  refine step_pure' (SwapCpiFree.loadU64 _ _) (PureM.loadU64 _ _) fun epId _ => ?_
  refine step_pure' (SwapCpiFree.loadU8 _ _) (PureM.loadU8 _ _) fun bump _ => ?_
  refine step_pure' (SwapCpiFree.loadU8 _ _) (PureM.loadU8 _ _) fun burnMode _ => ?_
  by_cases hPos : (totBids > 0)
  · simp only [hPos, ↓reduceIte]
    refine step_pure' (SwapCpiFree.checkedAdd64 _ _) (PureM.checkedAdd64 _ _) fun denom _ => ?_
    refine step_link (SwapCpiFree.mulDiv64 _ _ _) fun qPaid s2 hMd => ?_
    have hKS2 := keySafe_mulDiv64 hLo5 hNW5 hKS1 hMd
    have hNe2 : accKey s2 (V t c 5) ≠ coreProgId := by
      rw [keySafe_accKey hNW5 hKS2]
      exact hNe0
    by_cases hBm : (burnMode == 0) = true
    · simp only [hBm, ↓reduceIte]
      have hSpLo : 344 ≤ s2.stackSp.toNat := Nat.le_trans (by decide : 344 ≤ 448) hKS2.2.2.1
      exact step_tail (tokenBurnSigned_link_eq hKS2.1 hKS2.2.1 hSpLo hKS2.2.2.2.1 hLo5 hNW5 hNe2)
        fun _ => swapCpiFree_op3_tail (V t c 0).dataPtr (V t c 1).dataPtr qPot virtBids totBids epId qPaid
    · simp only [hBm]
      refine step_pure' (SwapCpiFree.require _ _) (PureM.require _ _) fun _ _ => ?_
      refine step_pure' (SwapCpiFree.nextCursor _) (PureM.nextCursor _) fun sink _ => ?_
      refine step_pure' (swapCpiFree_requireNonDup _) (pureM_requireNonDup _) fun _ _ => ?_
      refine step_pure' (SwapCpiFree.pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
      refine step_pure' (SwapCpiFree.require _ _) (PureM.require _ _) fun _ _ => ?_
      refine step_pure' (SwapCpiFree.pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
      refine step_pure' (SwapCpiFree.require _ _) (PureM.require _ _) fun _ _ => ?_
      refine step_pure' (SwapCpiFree.loadU8 _ _) (PureM.loadU8 _ _) fun tDec _ => ?_
      exact step_tail (tokenTransferCheckedSigned_link_eq hKS2.1 hKS2.2.1 hKS2.2.2.1 hKS2.2.2.2.1 hLo5 hNW5 hNe2)
        fun _ => swapCpiFree_op3_tail (V t c 0).dataPtr (V t c 1).dataPtr qPot virtBids totBids epId qPaid
  · simp only [hPos, ↓reduceIte]
    exact swapCpiFree_mapLink (swapCpiFree_op3_tail _ _ qPot virtBids totBids epId 0) _ _ s1

theorem dispatch_linked_eq_op3 {a : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c : AccountDb} {t : RewardDbTxn} (inv : CompleteRewardDbInv a L c)
    (hDist : CoreProgramIdsDistinct L coreProgId) (hb : t.Bound L c) (hop : byteArrayRead t.ix 0 = 3) :
    RewardModule.dispatch ACC_MEM_LO (serializeLinked t L coreProgId c) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (RewardModule.dispatch ACC_MEM_LO (t.serialize L c)) :=
  dispatch_op_link_eq hb hop (handleSettleEpoch_link_eq inv hDist hb)

theorem succeedsLinked_iff_op3 {a : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c d : AccountDb} {t : RewardDbTxn} (inv : CompleteRewardDbInv a L c)
    (hDist : CoreProgramIdsDistinct L coreProgId) (hb : t.Bound L c) (hop : byteArrayRead t.ix 0 = 3) :
    SucceedsLinked t L coreProgId c d ↔ t.Succeeds L c d :=
  succeedsLinked_iff_of_dispatch_eq (dispatch_linked_eq_op3 inv hDist hb hop)

theorem op3_linked_preserves_inv {a e : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c d : AccountDb} {t : RewardDbTxn} (inv : CompleteRewardDbInv a L c)
    (hDist : CoreProgramIdsDistinct L coreProgId) (unsigned : a ∉ t.signers)
    (hb : t.Bound L c) (hop : byteArrayRead t.ix 0 = 3) (act : L.activeEpoch? = some e)
    (ep : AtKey t 1 e) (run : SucceedsLinked t L coreProgId c d) :
    CompleteRewardDbInv a (L.settle e) d :=
  op3 ⟨inv, unsigned, hop, hb, (succeedsLinked_iff_op3 inv hDist hb hop).mp run⟩ act ep

end Percolator.Verify.AbstractRewardOpenOp3

#print axioms Percolator.Verify.AbstractRewardOpenOp3.op0_linked_impossible
#print axioms Percolator.Verify.AbstractRewardOpenOp3.op3_linked_preserves_inv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenOp3."
