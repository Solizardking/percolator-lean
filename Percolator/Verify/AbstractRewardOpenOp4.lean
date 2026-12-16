import Percolator.Verify.AbstractRewardOpenOp4Tail
import Percolator.Verify.AbstractRewardDbOp4

/-!
Bidirectional handler-stripping equivalence for `RewardModule` Op 4 (`handleClaimQuote`),
yielding `SucceedsLinked ↔ Succeeds`, `CompleteRewardDbInv` preservation under `rewardLinkedCpi`,
and `ClaimQuote` liveness transfer.
-/
namespace Percolator.Verify.AbstractRewardOpenOp4

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.Token2022Specs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountOpStart Percolator.Verify.AbstractRewardAccountOpBid
open Percolator.Verify.AbstractRewardAccountOpSettle Percolator.Verify.AbstractRewardAccountOpClaim
open Percolator.Verify.AbstractRewardAccountVerifiedTrace Percolator.Verify.AbstractRewardAccountLiveness
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.AbstractRewardFullTrace Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardDbSlots Percolator.Verify.AbstractRewardDbOp4
open Percolator.Verify.AbstractRewardOpenDefs Percolator.Verify.AbstractRewardOpenStrip
open Percolator.Verify.AbstractRewardOpenCpiEq2 Percolator.Verify.AbstractRewardOpenOpHelpers
open Percolator.Verify.AbstractRewardOpenKeySafe Percolator.Verify.AbstractRewardOpenOp4Tail

private theorem handleClaimQuote_link_eq {L : RewardDbLayout} {coreProgId : Pubkey}
    {c : AccountDb} {t : RewardDbTxn} (hDist : CoreProgramIdsDistinct L coreProgId) (hb : t.Bound L c) :
    handleClaimQuote ACC_MEM_LO (addLink coreProgId (t.serialize L c)) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (handleClaimQuote ACC_MEM_LO (t.serialize L c)) := by
  unfold handleClaimQuote
  refine step_pure' (SwapCpiFree.parseIxOnly _) (pureM_parseIxOnly _) fun tup hP => ?_
  refine step_pure' (SwapCpiFree.require _ _) (PureM.require _ _) fun _ hReqN => ?_
  have hLen9 : 9 ≤ t.metas.length :=
    slot_len_ge hb hP (by decide) (of_decide_eq_true (require_ok_elim hReqN).1)
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  have hCfg0 : tup.2.1 = V t c 0 :=
    congrArg (fun x => x.2.1) (SvmStep.ok.inj (hP.symm.trans hv.parseIxOnly_valid)).1
  rw [hCfg0]
  iterate 8 (refine step_cursor hb (by omega) ?_)
  refine step_pure' (swapCpiFree_requireNonDup _) (pureM_requireNonDup _) fun _ hNd0 => ?_
  refine step_pure' (swapCpiFree_requireNonDup _) (pureM_requireNonDup _) fun _ hNd1 => ?_
  refine step_pure' (swapCpiFree_requireNonDup _) (pureM_requireNonDup _) fun _ hNd2 => ?_
  refine step_pure' (swapCpiFree_requireNonDup _) (pureM_requireNonDup _) fun _ hNd3 => ?_
  iterate 4 peel1_link
  refine step_pure' (swapCpiFree_requireNonDup _) (pureM_requireNonDup _) fun _ hNd8 => ?_
  iterate 12 peel1_link
  refine step_pure' (swapCpiFree_checkRewardCfg _ _) (pureM_checkRewardCfg _ _) fun _ hCfgOk => ?_
  refine step_pure' (swapCpiFree_checkEpochAcc _ _ _) (pureM_checkEpochAcc _ _ _) fun _ hEpOk => ?_
  iterate 4 peel1_link
  refine step_pure' (SwapCpiFree.dataLen _) (PureM.dataLen _) fun rLen hRLen => ?_
  refine step_pure' (SwapCpiFree.require _ _) (PureM.require _ _) fun _ hReqRLen => ?_
  iterate 8 peel1_link
  refine step_pure' (SwapCpiFree.loadU64 _ _) (PureM.loadU64 _ _) fun epId _ => ?_
  iterate 8 peel1_link
  refine step_pure' (swapCpiFree_checkTokenOr2022 _ _) (pureM_checkTokenOr2022 _ _) fun _ hTokOk => ?_
  iterate 2 peel1_link
  refine step_pure' (SwapCpiFree.loadU64 _ _) (PureM.loadU64 _ _) fun qPot _ => ?_
  refine step_pure' (SwapCpiFree.loadU64 _ _) (PureM.loadU64 _ _) fun virtBids _ => ?_
  refine step_pure' (SwapCpiFree.loadU64 _ _) (PureM.loadU64 _ _) fun totBids _ => ?_
  refine step_pure' (SwapCpiFree.loadU64 _ _) (PureM.loadU64 _ _) fun bidAmt _ => ?_
  have hNe0 : accKey (t.serialize L c) (V t c 8) ≠ coreProgId := by
    rcases ((checkTokenOr2022ProgWithErr_ok_iff _ _ _ _).mp hTokOk).2 with hSpl | h22
    · rw [hSpl]
      exact Ne.symm hDist.2.1
    · rw [h22]
      exact Ne.symm hDist.2.2
  have hnd (k : Nat) (hk : k < t.metas.length)
      (h : RewardModule.requireNonDup (V t c k) (t.serialize L c) = .ok () (t.serialize L c)) :
      ((txAccSpecs c t.metas t.signers)[k]'(txAccSpecs_length c t.metas t.signers ▸ hk)).isDup = false :=
    nonDup_of_marker_on_validInput hv (k := k) (txAccSpecs_length c t.metas t.signers ▸ hk)
      ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp h).1
  obtain ⟨_, hi0, _⟩ :=
    serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds (by omega) (hnd 0 (by omega) hNd0)
  obtain ⟨_, hi1, _⟩ :=
    serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds (by omega) (hnd 1 (by omega) hNd1)
  obtain ⟨_, hi2, _⟩ :=
    serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds (by omega) (hnd 2 (by omega) hNd2)
  obtain ⟨_, hi3, _⟩ :=
    serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds (by omega) (hnd 3 (by omega) hNd3)
  obtain ⟨lo8, hi8, _⟩ :=
    serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds (by omega) (hnd 8 (by omega) hNd8)
  have hLo8 : ACC_MEM_LO.toNat ≤ (V t c 8).toNat := lo8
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
    refine step_pure' (SwapCpiFree.checkedAdd64 _ _) (PureM.checkedAdd64 _ _) fun denom _ => ?_
    refine step_link (SwapCpiFree.mulDiv64 _ _ _) fun payout s1 hMd => ?_
    exact claimAfterPayout_link_eq hLo8 hNW8 hNe0 hNW0 hNW1 hNW2 hNW3
      hDisj0 hDisj1 hDisj2 hDisj3 (keySafe_mulDiv64 hLo8 hNW8 hKS0 hMd)
  · simp only [hBT]
    exact claimAfterPayout_link_eq hLo8 hNW8 hNe0 hNW0 hNW1 hNW2 hNW3
      hDisj0 hDisj1 hDisj2 hDisj3 (keySafe_mono hKS0 (by decide))

theorem dispatch_linked_eq_op4 {L : RewardDbLayout} {coreProgId : Pubkey}
    {c : AccountDb} {t : RewardDbTxn} (hDist : CoreProgramIdsDistinct L coreProgId)
    (hb : t.Bound L c) (hop : byteArrayRead t.ix 0 = 4) :
    RewardModule.dispatch ACC_MEM_LO (serializeLinked t L coreProgId c) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (RewardModule.dispatch ACC_MEM_LO (t.serialize L c)) :=
  dispatch_op_link_eq hb hop (handleClaimQuote_link_eq hDist hb)

theorem succeedsLinked_iff_op4 {L : RewardDbLayout} {coreProgId : Pubkey}
    {c d : AccountDb} {t : RewardDbTxn} (hDist : CoreProgramIdsDistinct L coreProgId)
    (hb : t.Bound L c) (hop : byteArrayRead t.ix 0 = 4) :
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

end Percolator.Verify.AbstractRewardOpenOp4

#print axioms Percolator.Verify.AbstractRewardOpenOp4.dispatch_linked_eq_op4
#print axioms Percolator.Verify.AbstractRewardOpenOp4.op4_linked_preserves_inv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenOp4."
