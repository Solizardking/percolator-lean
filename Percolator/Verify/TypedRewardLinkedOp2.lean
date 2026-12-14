import Percolator.Verify.TypedRewardLinkedKeySafe

/-!
Bidirectional handler-stripping equivalence for `RewardModule` Op 2 (`handleSubmitBid`), yielding
`SucceedsLinked ↔ Succeeds` and `CompleteRewardDbInv` preservation under `rewardLinkedCpi`.
-/
namespace Percolator.Verify.TypedRewardLinkedOp2

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.TypedRewardDbOp2Pres
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardLinkedStrip
open Percolator.Verify.TypedRewardLinkedStripCpi
open Percolator.Verify.TypedRewardLinkedCpiEq
open Percolator.Verify.TypedRewardLinkedOp02
open Percolator.Verify.TypedRewardLinkedKeySafe

private theorem agnostic_op2_tail (eData rData : Ptr) (targetEscrow : AccountView)
    (epId preBal : UInt64) :
    Agnostic (do
      let postBal ← loadU64 (AccountView.dataPtr targetEscrow) 64
      let received ← checkedSub64 postBal preBal Err.arithmeticOverflow
      SolanaM.require (received > 0) PErr.invalidParams
      let newTotBids ← checkedAdd64 (← loadU64 eData EpochOff.totalBids) received
      let virtBids ← loadU64 eData EpochOff.virtBids
      let _ ← checkedAdd64 newTotBids virtBids
      let newRecAmt ← checkedAdd64 (← loadU64 rData BidOff.amount) received
      storeU64 eData EpochOff.totalBids newTotBids
      storeU64 rData BidOff.amount newRecAmt
      log64 EVT_SUBMIT_BID epId received newRecAmt newTotBids) :=
  agnostic_bind (agnostic_loadU64 _ _) fun _ =>
  agnostic_bind (agnostic_checkedSub64 _ _ _) fun _ =>
  agnostic_bind (agnostic_require _ _) fun _ =>
  agnostic_bind (agnostic_loadU64 _ _) fun _ =>
  agnostic_bind (agnostic_checkedAdd64 _ _) fun _ =>
  agnostic_bind (agnostic_loadU64 _ _) fun _ =>
  agnostic_bind (agnostic_checkedAdd64 _ _) fun _ =>
  agnostic_bind (agnostic_loadU64 _ _) fun _ =>
  agnostic_bind (agnostic_checkedAdd64 _ _) fun _ =>
  agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
  agnostic_bind (agnostic_storeU64 _ _ _) fun _ => agnostic_log64 _ _ _ _ _

private theorem handleSubmitBid_link_eq {a : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c : AccountDb} {t : RewardDbTxn}
    (inv : CompleteRewardDbInv a L c) (hDist : CoreProgramIdsDistinct L coreProgId)
    (hb : t.Bound L c) :
    handleSubmitBid ACC_MEM_LO (addLink coreProgId (t.serialize L c)) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (handleSubmitBid ACC_MEM_LO (t.serialize L c)) := by
  unfold handleSubmitBid
  refine step_pure (agnostic_parseIxOnly _) (pureM_parseIxOnly _) fun tup hP => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ hReqN => ?_
  have hLen8 : 8 ≤ t.metas.length := by
    have hGe : (8 : UInt64) ≤ tup.1 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (require_ok_elim hReqN).1).1
    exact slot_len_ge hb hP (by decide) hGe
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  have hCfg0 : tup.2.1 = V t c 0 :=
    congrArg (fun x => x.2.1) (SvmStep.ok.inj (hP.symm.trans hv.parseIxOnly_valid)).1
  rw [hCfg0]
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun ep hC1 => ?_
  have h1 : ep = V t c 1 := (SvmStep.ok.inj (hC1.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h1]
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun rc hC2 => ?_
  have h2 : rc = V t c 2 := (SvmStep.ok.inj (hC2.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h2]
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun bd hC3 => ?_
  have h3 : bd = V t c 3 := (SvmStep.ok.inj (hC3.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h3]
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun bTok hC4 => ?_
  have h4 : bTok = V t c 4 := (SvmStep.ok.inj (hC4.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h4]
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun esc hC5 => ?_
  have h5 : esc = V t c 5 := (SvmStep.ok.inj (hC5.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h5]
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun tm hC6 => ?_
  have h6 : tm = V t c 6 := (SvmStep.ok.inj (hC6.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h6]
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun tp hC7 => ?_
  have h7 : tp = V t c 7 := (SvmStep.ok.inj (hC7.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h7]
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ hNd0 => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ _ => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ hNd2 => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ _ => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ _ => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ _ => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ _ => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ hNd7 => ?_
  refine step_pure (agnostic_isSigner _) (PureM.isSigner _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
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
  have hKS0 := keySafe_init L c t (V t c 7) (minSp := 489) (by decide)
  refine step_link agnostic_getSlot fun _ s1 hSlot => ?_
  have hSlotProps := getSlot_props ⟨Nat.le_trans (by decide : 41 ≤ 489) hKS0.2.2.1, hKS0.2.2.2.1⟩ hSlot
  have hnd2 := nonDup_of_marker_on_validInput hv (k := 2)
    (txAccSpecs_length c t.metas t.signers ▸ by omega)
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp hNd2).1
  obtain ⟨lo2, hi2, _⟩ := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds
    (by omega) hnd2
  refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun eqTp hEqTp => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ hReqTp => ?_
  have hEqTp' : pubkeyEq (V t c 7).keyPtr ((V t c 0).dataPtr + RewOff.targetTokProg) s1 =
      .ok true s1 := by
    have hT := (require_ok_elim hReqTp).1
    subst hT
    exact hEqTp
  obtain ⟨hNe0, hLo7, hNW7⟩ := tp_ne_core_after_getSlot inv hDist hb (by omega) (by omega)
    hNd0 hNd7 hCfgLen hSlotProps.2.2 hEqTp'
  have hKS1 := keySafe_getSlot hLo7 hNW7 hKS0 hSlot
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun amount _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_dataLen _) (PureM.dataLen _) fun rLen hRLen => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ hReqRLen => ?_
  have hSz2 : (dbData c (t.metas[2]'(by omega)).key).size = 120 := by
    have hRL0 : (t.serialize L c).readU64 (V t c 2 + ABI.accDataLenOffset) = BidOff.size := by
      have hEqL : rLen = BidOff.size := beq_iff_eq.mp (require_ok_elim hReqRLen).1
      have hRd1 : s1.readU64 (V t c 2 + ABI.accDataLenOffset) = rLen := by
        unfold AccountView.dataLen rawLoadU64 at hRLen
        cases hRLen
        rfl
      have hV2Lo : ACC_MEM_LO.toNat ≤ (V t c 2).toNat := by
        unfold V
        exact lo2
      have hV2Hi : (V t c 2).toNat + 88 < 2 ^ 64 := by
        unfold V
        omega
      have hP2 : (V t c 2 + ABI.accDataLenOffset).toNat = (V t c 2).toNat + 80 :=
        add_nat_of 80 (by omega)
      have hU := u64_eq_abv (V t c 2 + ABI.accDataLenOffset) (by omega) (by omega) hSlotProps.2.2
      exact (hU.symm.trans hRd1).trans hEqL
    exact slot_size_eq hb (by omega) hnd2 hRL0
  refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun epId _ => ?_
  refine step_pure (agnostic_loadU32 _ _) (PureM.loadU32 _ _) fun rMagic _ => ?_
  let tail : SolanaM Unit := do
    let preBal ← loadU64 (V t c 5).dataPtr 64
    let tDec ← loadU8 (V t c 0).dataPtr RewOff.targetDecimals
    tokenTransferChecked (V t c 7) (V t c 4) (V t c 6) (V t c 5) (V t c 3) amount tDec
    let postBal ← loadU64 (V t c 5).dataPtr 64
    let received ← checkedSub64 postBal preBal Err.arithmeticOverflow
    SolanaM.require (received > 0) PErr.invalidParams
    let newTotBids ← checkedAdd64 (← loadU64 (V t c 1).dataPtr EpochOff.totalBids) received
    let virtBids ← loadU64 (V t c 1).dataPtr EpochOff.virtBids
    let _ ← checkedAdd64 newTotBids virtBids
    let newRecAmt ← checkedAdd64 (← loadU64 (V t c 2).dataPtr BidOff.amount) received
    storeU64 (V t c 1).dataPtr EpochOff.totalBids newTotBids
    storeU64 (V t c 2).dataPtr BidOff.amount newRecAmt
    log64 EVT_SUBMIT_BID epId received newRecAmt newTotBids
  have hFinish : ∀ s2, KeySafe (t.serialize L c) s2 (V t c 7) 448 →
      tail (addLink coreProgId s2) =
        mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] (tail s2) := by
    intro s2 hKS2
    dsimp only [tail]
    refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun preBal _ => ?_
    refine step_pure (agnostic_loadU8 _ _) (PureM.loadU8 _ _) fun tDec _ => ?_
    have hNe2 : accKey s2 (V t c 7) ≠ coreProgId := by
      rw [keySafe_accKey hNW7 hKS2]
      exact hNe0
    have hSpLo2 : 376 ≤ s2.stackSp.toNat := Nat.le_trans (by decide : 376 ≤ 448) hKS2.2.2.1
    exact step_tail
      (tokenTransferChecked_link_eq hKS2.1 hKS2.2.1 hSpLo2 hKS2.2.2.2.1 hLo7 hNW7 hNe2)
      (fun _ => agnostic_op2_tail (V t c 1).dataPtr (V t c 2).dataPtr (V t c 5) epId preBal)
  by_cases hM0 : (rMagic == 0) = true
  · simp only [hM0, ↓reduceIte]
    have hDisj27 := slot_disj_key hb (by omega) (by omega) (by decide) hNd2 hNd7
    rw [hSz2] at hDisj27
    have hV2Hi : (V t c 2).toNat + 88 + 120 < 2 ^ 64 := by
      unfold V
      unfold dbData at hSz2
      omega
    have hRD2 : (V t c 2).dataPtr.toNat = (V t c 2).toNat + 88 := add_nat_of 88 (by omega)
    have hD2 : ∀ x, inSpan (V t c 7).keyPtr 32 x →
        ¬ ((V t c 2).dataPtr.toNat ≤ x.toNat ∧ x.toNat < (V t c 2).dataPtr.toNat + 120) := by
      intro x hx hin
      unfold inSpan at hx
      have : (32 : UInt64).toNat = 32 := rfl
      omega
    refine step_pure (agnostic_isSigner _) (PureM.isSigner _) fun _ _ => ?_
    refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
    refine step_link (agnostic_zeroWords _ _ _) fun _ sa hZw => ?_
    have hKa := keySafe_zeroWords
      (by
        change (V t c 2).dataPtr.toNat + 0 + 8 * 15 < 2 ^ 64
        omega)
      (fun x hx hin => hD2 x hx (by
        change _ + 0 ≤ _ ∧ _ < _ + 0 + 8 * 15 at hin
        omega))
      hKS1 hZw
    refine step_link (agnostic_storeU32 _ _ _) fun _ sb hW0 => ?_
    have hP0 : ((V t c 2).dataPtr + BidOff.magic).toNat = (V t c 2).dataPtr.toNat := by
      rw [show BidOff.magic = 0 from rfl, u64_add_0]
    have hKb := keySafe_storeU32 (by omega) (fun x hx hin => hD2 x hx (by
      unfold inSpan at hin
      have : (4 : UInt64).toNat = 4 := rfl
      omega)) hKa hW0
    refine step_link (agnostic_pubkeyCopy _ _) fun _ sc hC0 => ?_
    have hP8 : ((V t c 2).dataPtr + BidOff.cfg).toNat = (V t c 2).dataPtr.toNat + 8 :=
      add_nat_of 8 (by omega)
    have hKc := keySafe_pubkeyCopy (by omega) (fun x hx hin => hD2 x hx (by
      unfold inSpanNat at hin
      omega)) hKb hC0
    refine step_link (agnostic_pubkeyCopy _ _) fun _ sd hC1 => ?_
    have hP40 : ((V t c 2).dataPtr + BidOff.epochAcc).toNat = (V t c 2).dataPtr.toNat + 40 :=
      add_nat_of 40 (by omega)
    have hKd := keySafe_pubkeyCopy (by omega) (fun x hx hin => hD2 x hx (by
      unfold inSpanNat at hin
      omega)) hKc hC1
    refine step_link (agnostic_pubkeyCopy _ _) fun _ se hC2 => ?_
    have hP72 : ((V t c 2).dataPtr + BidOff.bidder).toNat = (V t c 2).dataPtr.toNat + 72 :=
      add_nat_of 72 (by omega)
    have hKe := keySafe_pubkeyCopy (by omega) (fun x hx hin => hD2 x hx (by
      unfold inSpanNat at hin
      omega)) hKd hC2
    refine step_link (agnostic_storeU64 _ _ _) fun _ s2 hW1 => ?_
    have hP104 : ((V t c 2).dataPtr + BidOff.epochId).toNat = (V t c 2).dataPtr.toNat + 104 :=
      add_nat_of 104 (by omega)
    have hKS2 := keySafe_storeU64 (by omega) (fun x hx hin => hD2 x hx (by
      unfold inSpan at hin
      have : (8 : UInt64).toNat = 8 := rfl
      omega)) hKe hW1
    exact hFinish s2 hKS2
  · simp only [hM0]
    refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
    refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
    refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
    refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
    refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
    refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
    refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
    refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun _ _ => ?_
    refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
    exact hFinish s1 hKS1

theorem dispatch_linked_eq_op2 {a : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c : AccountDb} {t : RewardDbTxn}
    (inv : CompleteRewardDbInv a L c) (hDist : CoreProgramIdsDistinct L coreProgId)
    (hb : t.Bound L c) (hop : byteArrayRead t.ix 0 = 2) :
    RewardModule.dispatch ACC_MEM_LO (serializeLinked t L coreProgId c) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (RewardModule.dispatch ACC_MEM_LO (t.serialize L c)) :=
  dispatch_op_link_eq hb hop (handleSubmitBid_link_eq inv hDist hb)

theorem succeedsLinked_iff_op2 {a : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c d : AccountDb} {t : RewardDbTxn}
    (inv : CompleteRewardDbInv a L c) (hDist : CoreProgramIdsDistinct L coreProgId)
    (hb : t.Bound L c) (hop : byteArrayRead t.ix 0 = 2) :
    SucceedsLinked t L coreProgId c d ↔ t.Succeeds L c d :=
  succeedsLinked_iff_of_dispatch_eq (dispatch_linked_eq_op2 inv hDist hb hop)

theorem op2_linked_preserves_inv {a e r : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c d : AccountDb} {t : RewardDbTxn}
    (inv : CompleteRewardDbInv a L c) (hDist : CoreProgramIdsDistinct L coreProgId)
    (unsigned : a ∉ t.signers) (hb : t.Bound L c) (hop : byteArrayRead t.ix 0 = 2)
    (act : L.activeEpoch? = some e) (ep : AtKey t 1 e) (rc : AtKey t 2 r)
    (run : SucceedsLinked t L coreProgId c d) :
    CompleteRewardDbInv a (L.bid r) d :=
  op2 ⟨inv, unsigned, hop, hb, (succeedsLinked_iff_op2 inv hDist hb hop).mp run⟩ act ep rc

end Percolator.Verify.TypedRewardLinkedOp2

#print axioms Percolator.Verify.TypedRewardLinkedOp2.dispatch_linked_eq_op2
#print axioms Percolator.Verify.TypedRewardLinkedOp2.op2_linked_preserves_inv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedOp2."
