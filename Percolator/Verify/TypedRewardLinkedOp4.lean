import Percolator.Verify.TypedRewardLinkedOp4Tail
import Percolator.Verify.TypedRewardDbOp4Pres

/-!
Bidirectional handler-stripping equivalence for `RewardModule` Op 4 (`handleClaimQuote`),
yielding `SucceedsLinked ↔ Succeeds`, `CompleteRewardDbInv` preservation under `rewardLinkedCpi`,
and `ClaimQuote` liveness transfer.
-/
namespace Percolator.Verify.TypedRewardLinkedOp4

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.Token2022Specs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.TypedRewardDbOp4Pres
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardLinkedStrip
open Percolator.Verify.TypedRewardLinkedStripCpi
open Percolator.Verify.TypedRewardLinkedCpiEq
open Percolator.Verify.TypedRewardLinkedOp02
open Percolator.Verify.TypedRewardLinkedKeySafe
open Percolator.Verify.TypedRewardLinkedOp4Tail

private theorem pureM_checkTokenOr2022 (v : AccountView) (e : UInt64) :
    PureM (LeanSVM.Token2022.checkTokenOr2022ProgWithErr v e) := by
  intro s a s' h
  exact (checkTokenOr2022ProgWithErr_ok_iff v e s s').mp h |>.1

private theorem checkEpochAcc_len {ep cfg : AccountView} {pid : Ptr} {s : SvmState}
    (h : checkEpochAcc ep cfg pid s = .ok () s) :
    s.readU64 (ep + ABI.accDataLenOffset) = EpochOff.size := by
  unfold checkEpochAcc at h
  svm_symexec h 8
  exact hreq_1

private theorem handleClaimQuote_link_eq {L : RewardDbLayout} {coreProgId : Pubkey}
    {c : AccountDb} {t : RewardDbTxn}
    (hDist : CoreProgramIdsDistinct L coreProgId) (hb : t.Bound L c) :
    handleClaimQuote ACC_MEM_LO (addLink coreProgId (t.serialize L c)) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (handleClaimQuote ACC_MEM_LO (t.serialize L c)) := by
  unfold handleClaimQuote
  refine step_pure (agnostic_parseIxOnly _) (pureM_parseIxOnly _) fun tup hP => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ hReqN => ?_
  have hLen9 : 9 ≤ t.metas.length :=
    slot_len_ge hb hP (by decide) (of_decide_eq_true (require_ok_elim hReqN).1)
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
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun au hC4 => ?_
  have h4 : au = V t c 4 := (SvmStep.ok.inj (hC4.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h4]
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun qv hC5 => ?_
  have h5 : qv = V t c 5 := (SvmStep.ok.inj (hC5.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h5]
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun bq hC6 => ?_
  have h6 : bq = V t c 6 := (SvmStep.ok.inj (hC6.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h6]
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun qm hC7 => ?_
  have h7 : qm = V t c 7 := (SvmStep.ok.inj (hC7.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h7]
  refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun tp hC8 => ?_
  have h8 : tp = V t c 8 := (SvmStep.ok.inj (hC8.symm.trans (slot_nextCursor hb (by omega)))).1
  rw [h8]
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ hNd0 => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ hNd1 => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ hNd2 => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ hNd3 => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ _ => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ _ => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ _ => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ _ => ?_
  refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ hNd8 => ?_
  refine step_pure (agnostic_isSigner _) (PureM.isSigner _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_isWritable _) (PureM.isWritable _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_isWritable _) (PureM.isWritable _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_isWritable _) (PureM.isWritable _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_isWritable _) (PureM.isWritable _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_checkRewardCfg _ _) (pureM_checkRewardCfg _ _) fun _ hCfgOk => ?_
  refine step_pure (agnostic_checkEpochAcc _ _ _) (pureM_checkEpochAcc _ _ _) fun _ hEpOk => ?_
  refine step_pure (agnostic_loadU8 _ _) (PureM.loadU8 _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_dataLen _) (PureM.dataLen _) fun rLen hRLen => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ hReqRLen => ?_
  refine step_pure (agnostic_loadU32 _ _) (PureM.loadU32 _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun epId _ => ?_
  refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
  refine step_pure (agnostic_checkTokenOr2022 _ _) (pureM_checkTokenOr2022 _ _) fun _ hTokOk => ?_
  refine step_pure (agnostic_requireKeyEq _ _ _) (PureM.requireKeyEq _ _ _) fun _ _ => ?_
  refine step_pure (agnostic_requireKeyEq _ _ _) (PureM.requireKeyEq _ _ _) fun _ _ => ?_
  refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun qPot _ => ?_
  refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun virtBids _ => ?_
  refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun totBids _ => ?_
  refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun bidAmt _ => ?_
  have hNe0 : accKey (t.serialize L c) (V t c 8) ≠ coreProgId := by
    rcases ((checkTokenOr2022ProgWithErr_ok_iff _ _ _ _).mp hTokOk).2 with hSpl | h22
    · rw [hSpl]
      exact Ne.symm hDist.2.1
    · rw [h22]
      exact Ne.symm hDist.2.2
  have hnd (k : Nat) (hk : k < t.metas.length)
      (h : RewardModule.requireNonDup (V t c k) (t.serialize L c) = .ok () (t.serialize L c)) :
      ((txAccSpecs c t.metas t.signers)[k]'(txAccSpecs_length c t.metas t.signers ▸ hk)).isDup =
        false :=
    nonDup_of_marker_on_validInput hv (k := k) (txAccSpecs_length c t.metas t.signers ▸ hk)
      ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp h).1
  obtain ⟨_, hi0, _⟩ := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds
    (by omega) (hnd 0 (by omega) hNd0)
  obtain ⟨_, hi1, _⟩ := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds
    (by omega) (hnd 1 (by omega) hNd1)
  obtain ⟨_, hi2, _⟩ := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds
    (by omega) (hnd 2 (by omega) hNd2)
  obtain ⟨_, hi3, _⟩ := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds
    (by omega) (hnd 3 (by omega) hNd3)
  obtain ⟨lo8, hi8, _⟩ := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds
    (by omega) (hnd 8 (by omega) hNd8)
  have hLo8 : ACC_MEM_LO.toNat ≤ (V t c 8).toNat := by
    unfold V
    exact lo8
  have hNW8 : (V t c 8).toNat + 88 < 2 ^ 64 := by
    unfold V
    omega
  have hSz0 : (dbData c (t.metas[0]'(by omega)).key).size = 400 :=
    slot_size_eq hb (by omega) (hnd 0 (by omega) hNd0) (checkRewardCfg_len hCfgOk)
  have hSz1 : (dbData c (t.metas[1]'(by omega)).key).size = 112 :=
    slot_size_eq hb (by omega) (hnd 1 (by omega) hNd1) (checkEpochAcc_len hEpOk)
  have hSz2 : (dbData c (t.metas[2]'(by omega)).key).size = 120 := by
    have hEqL : rLen = BidOff.size := beq_iff_eq.mp (require_ok_elim hReqRLen).1
    have hRd : (t.serialize L c).readU64 (V t c 2 + ABI.accDataLenOffset) = BidOff.size := by
      unfold AccountView.dataLen rawLoadU64 at hRLen
      cases hRLen
      exact hEqL
    exact slot_size_eq hb (by omega) (hnd 2 (by omega) hNd2) hRd
  have hDisj0 := slot_disj_key hb (by omega) (by omega) (by decide) hNd0 hNd8
  have hDisj1 := slot_disj_key hb (by omega) (by omega) (by decide) hNd1 hNd8
  have hDisj2 := slot_disj_key hb (by omega) (by omega) (by decide) hNd2 hNd8
  have hDisj3 := slot_disj_key hb (by omega) (by omega) (by decide) hNd3 hNd8
  rw [hSz0] at hDisj0
  rw [hSz1] at hDisj1
  rw [hSz2] at hDisj2
  have hNW0 : (V t c 0).toNat + 88 + 400 < 2 ^ 64 := by
    unfold V
    unfold dbData at hSz0
    omega
  have hNW1 : (V t c 1).toNat + 88 + 112 < 2 ^ 64 := by
    unfold V
    unfold dbData at hSz1
    omega
  have hNW2 : (V t c 2).toNat + 88 + 120 < 2 ^ 64 := by
    unfold V
    unfold dbData at hSz2
    omega
  have hNW3 : (V t c 3).toNat + 88 + (dbData c (t.metas[3]'(by omega)).key).size < 2 ^ 64 := by
    unfold V dbData
    omega
  have hKS0 := keySafe_init L c t (V t c 8) (minSp := 456) (by decide)
  by_cases hBT : (decide (bidAmt > 0) && decide (totBids > 0)) = true
  · simp only [hBT, ↓reduceIte]
    refine step_pure (agnostic_checkedAdd64 _ _) (PureM.checkedAdd64 _ _) fun denom _ => ?_
    refine step_link (agnostic_mulDiv64 _ _ _) fun payout s1 hMd => ?_
    exact claimAfterPayout_link_eq hLo8 hNW8 hNe0 hNW0 hNW1 hNW2 hNW3
      hDisj0 hDisj1 hDisj2 hDisj3 (keySafe_mulDiv64 hLo8 hNW8 hKS0 hMd)
  · simp only [hBT]
    exact claimAfterPayout_link_eq hLo8 hNW8 hNe0 hNW0 hNW1 hNW2 hNW3
      hDisj0 hDisj1 hDisj2 hDisj3 (keySafe_mono hKS0 (by decide))

theorem dispatch_linked_eq_op4 {L : RewardDbLayout} {coreProgId : Pubkey}
    {c : AccountDb} {t : RewardDbTxn}
    (hDist : CoreProgramIdsDistinct L coreProgId) (hb : t.Bound L c)
    (hop : byteArrayRead t.ix 0 = 4) :
    RewardModule.dispatch ACC_MEM_LO (serializeLinked t L coreProgId c) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (RewardModule.dispatch ACC_MEM_LO (t.serialize L c)) :=
  dispatch_op_link_eq hb hop (handleClaimQuote_link_eq hDist hb)

theorem succeedsLinked_iff_op4 {L : RewardDbLayout} {coreProgId : Pubkey}
    {c d : AccountDb} {t : RewardDbTxn}
    (hDist : CoreProgramIdsDistinct L coreProgId) (hb : t.Bound L c)
    (hop : byteArrayRead t.ix 0 = 4) :
    SucceedsLinked t L coreProgId c d ↔ t.Succeeds L c d :=
  succeedsLinked_iff_of_dispatch_eq (dispatch_linked_eq_op4 hDist hb hop)

theorem op4_linked_preserves_inv {a e r : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c d : AccountDb} {t : RewardDbTxn} {b f : Rows} {p q : List Pubkey}
    (inv : CompleteRewardDbInv a L c) (hDist : CoreProgramIdsDistinct L coreProgId)
    (unsigned : a ∉ t.signers) (hb : t.Bound L c) (hop : byteArrayRead t.ix 0 = 4)
    (sp : Split L e r b f p q) (ep : AtKey t 1 e) (rc : AtKey t 2 r)
    (run : SucceedsLinked t L coreProgId c d) :
    CompleteRewardDbInv a (cut L e b f p q) d :=
  op4 ⟨inv, unsigned, hop, hb, (succeedsLinked_iff_op4 hDist hb hop).mp run⟩ sp ep rc

end Percolator.Verify.TypedRewardLinkedOp4

#print axioms Percolator.Verify.TypedRewardLinkedOp4.dispatch_linked_eq_op4
#print axioms Percolator.Verify.TypedRewardLinkedOp4.op4_linked_preserves_inv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedOp4."
