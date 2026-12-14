import Percolator.Verify.TypedInsDelayedExitWitnessCancel
import Percolator.Verify.TypedInsDelayedExitStepsBBytes
import LeanSVM.Verify.Hygiene

/-!
# Concrete Op 4 (`RequestWithdraw`) Hypotheses on `fChain0` & `fChainAfterCancel` (Issue #148)

Proves `InsReqPrep`, `pend0 = 0`, `reqLive = true`, `peekPoolKind = .ok 0`, and dispatch premises
algebraically via `ChainLiveness.serializeTx_slot_*` (zero `decide +kernel` on `serializeMem`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitWitnessReq

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedInsRequestCloseExists
  Percolator.Verify.TypedCancelRequeue Percolator.Verify.TypedInsDelayedExitFixture
  Percolator.Verify.TypedInsDelayedExitStepsA Percolator.Verify.TypedInsDelayedExitTxGeom
  Percolator.Verify.TypedInsDelayedExitCommonBytes
  Percolator.Verify.TypedInsDelayedExitCommonSlots
  Percolator.Verify.TypedInsDelayedExitWitnessHyps
  Percolator.Verify.TypedInsDelayedExitWitnessCancel
  Percolator.Verify.TypedInsDelayedExitStepsBBytes

/-- Algebraic `InsReqPrep` + `pend0 = 0` + dispatch premises on `fChain0` and `fChainAfterCancel`. -/
theorem fChain_reqPrep {rA : ByteArray} (hR : rA = fRecA0Data ∨ rA = fRecACancData) :
    let c := fChainOf 2900 rA fRecB0Data 4000 2000 4000 6000 5000 10000
    let sR := serializeTxWithCpi c fMetasR fSgR fIxR fModProg defaultCpiHandler
    let specs := txAccSpecs c fMetasR fSgR
    let v := accPtr ACC_MEM_LO specs
    let ixS : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
    let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + 9
    InsReqPrep sR 0 ACC_MEM_LO (v 0) (v 1) (v 2) (v 3) ixS pid ∧
    sR.readU64 (AccountView.dataPtr (v 1) + InsRecOff.pendingWithdrawShares) = 0 ∧
    reqLive sR (v 0) (v 3) = true ∧
    peekPoolKind ACC_MEM_LO sR = .ok 0 sR ∧
    Input.parseIxOnly ACC_MEM_LO sR = .ok (4, v 0, ixS, pid) sR ∧
    decide (ixS.len ≥ 1) = true ∧
    sR.readU8 (ixS.ptr + 0) = 4 ∧
    sR.readU64 (ixS.ptr + 1) = 400 ∧
    sR.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.withdrawDelaySlots) = 2800 := by
  let c := fChainOf 2900 rA fRecB0Data 4000 2000 4000 6000 5000 10000
  let sR := serializeTxWithCpi c fMetasR fSgR fIxR fModProg defaultCpiHandler
  have hB : AgaveTxBounds c fMetasR fSgR fIxR := by
    rcases hR with rfl | rfl
    · exact boundsR0
    · exact boundsRC
  have hV := serializeTxWithCpi_valid_input_of_bounds c fMetasR fSgR fIxR fModProg
    defaultCpiHandler hB
  have hCh := DispatchAuto.AccountCursorChain.of_valid hV
  have hNd : ∀ (k : Nat) (hk : k < 4), ((txAccSpecs c fMetasR fSgR)[k]'(by
      rw [txAccSpecs_length]
      exact hk)).isDup = false :=
    fun k hk => txAccSpecs_nd_of_nodup (metas := fMetasR) (by decide +kernel) k hk
  have hA0 : c.accts fInsPool = some (wAcct fInsPool fModProg (fPoolData 0 1 2000)) := by
    unfold c fChainOf fAcctsOf
    dsimp only
    rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos
  have hA1 : c.accts fRecA = some (wAcct fRecA fModProg rA) := by
    unfold c fChainOf fAcctsOf
    dsimp only
    repeat rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos
  have hA3 : c.accts fMktKey = some (wAcct fMktKey fCoreProg (fMktData 4000)) := by
    unfold c fChainOf fAcctsOf
    dsimp only
    exact find_wAcct_pos
  have hPF := fPoolData_fields (Or.inl rfl)
  have hRF := fRecAPrep_fields hR
  have hMF := fMktData_fields (Or.inl rfl)
  have hIxF := fIxR_fields
  have hParse4 := req_parse4 hB
  have hPid : readPubkey sR (afterAccsPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) + 8 + 9) =
      fModProg := serializeTx_progId_eq c fMetasR fSgR fIxR fModProg hB
  have hK0 : accKey sR (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 0) = fInsPool :=
    serializeTx_slot_accKey c fMetasR fSgR fIxR fModProg hB (j := 0) (by decide) (hNd 0 (by decide))
  have hK2 : accKey sR (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 2) = fOwnerA :=
    serializeTx_slot_accKey c fMetasR fSgR fIxR fModProg hB (j := 2) (by decide) (hNd 2 (by decide))
  have hK3 : accKey sR (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 3) = fMktKey :=
    serializeTx_slot_accKey c fMetasR fSgR fIxR fModProg hB (j := 3) (by decide) (hNd 3 (by decide))
  have hM0 := req_slot_meta hB 0 (by decide) hA0
  have hM1 := req_slot_meta hB 1 (by decide) hA1
  have hM3 := req_slot_meta hB 3 (by decide) hA3
  have hO0 : accOwner sR (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 0) = fModProg := hM0.1
  have hO1 : accOwner sR (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 1) = fModProg := hM1.1
  have hO3 : accOwner sR (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 3) = fCoreProg := hM3.1
  have hL0 : sR.readU64 (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 0 + ABI.accDataLenOffset) =
      168 := hM0.2.trans (congrArg UInt64.ofNat hPF.1)
  have hL1 : sR.readU64 (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 1 + ABI.accDataLenOffset) =
      136 := hM1.2.trans (congrArg UInt64.ofNat hRF.1)
  have hL3 : sR.readU64 (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 3 + ABI.accDataLenOffset) =
      464 := hM3.2.trans (congrArg UInt64.ofNat hMF.1)
  have hPSz : (wAcct fInsPool fModProg (fPoolData 0 1 2000)).data.size = 168 := hPF.1
  have hRSz : (wAcct fRecA fModProg rA).data.size = 136 := hRF.1
  have hMSz : (wAcct fMktKey fCoreProg (fMktData 4000)).data.size = 464 := hMF.1
  have hReq400 : sR.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) + 8 + 1) = 400 := by
    have h := serializeTx_ix_readU64 (progId := fModProg) hB (fun _ _ => rfl) (off := 1) (by omega)
    change sR.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) + 8 + 1) = _ at h
    exact h.trans hIxF.2.2
  have hTot2000 : sR.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 0) +
      InsPoolOff.totalShares) = 2000 :=
    (req_readU64 hB 0 (by decide) hA0 InsPoolOff.totalShares (hPSz.symm ▸ by decide)).trans
      hPF.2.2.2.2.2.1
  have hDl2800 : sR.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 0) +
      InsPoolOff.withdrawDelaySlots) = 2800 :=
    (req_readU64 hB 0 (by decide) hA0 InsPoolOff.withdrawDelaySlots (hPSz.symm ▸ by decide)).trans
      hPF.2.2.2.2.2.2.2.2.2.2.1
  have hIns4000 : sR.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 3) +
      MktOff.insurance) = 4000 :=
    (req_readU64 hB 3 (by decide) hA3 MktOff.insurance (hMSz.symm ▸ by decide)).trans hMF.2.2.2.2.1
  have hFront0 : sR.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 3) +
      MktOff.insFronted) = 0 :=
    (req_readU64 hB 3 (by decide) hA3 MktOff.insFronted (hMSz.symm ▸ by decide)).trans
      fMkt_diff_lpB.2.2.1
  have hLive : reqLive sR (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 0)
      (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 3) = true := by
    have hPProg := (req_readPk hB 0 (by decide) hA0 InsPoolOff.percolatorProg
      (hPSz.symm ▸ by decide)).trans hPF.2.2.2.2.2.2.1
    have hMMag := (req_readU32 hB 3 (by decide) hA3 MktOff.magic
      (hMSz.symm ▸ by decide)).trans hMF.2.1
    have hMId := (req_readU64 hB 3 (by decide) hA3 MktOff.marketId
      (hMSz.symm ▸ by decide)).trans hMF.2.2.1
    have hPId := (req_readU64 hB 0 (by decide) hA0 InsPoolOff.marketId
      (hPSz.symm ▸ by decide)).trans hPF.2.2.2.2.2.2.2.2.2.2.2
    unfold reqLive
    unfold accOwner at hO3
    dsimp only [sR] at hO3 hL3 ⊢
    rw [hO3, hPProg, hL3, hMMag, hMId, hPId]
    decide
  have hIn0 := slot_inAccMem_and_len (progId := fModProg) hB (j := 0) (by decide)
    (hNd 0 (by decide)) (by
      change (c.acctOrEmpty fInsPool).data.size ≤ 10485760
      rw [wd_acctOrEmpty hA0]
      omega)
  have hIn1 := slot_inAccMem_and_len (progId := fModProg) hB (j := 1) (by decide)
    (hNd 1 (by decide)) (by
      change (c.acctOrEmpty fRecA).data.size ≤ 10485760
      rw [wd_acctOrEmpty hA1]
      omega)
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 0) hIn0.1.2
  have hD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 1) hIn1.1.2
  have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h168 : (168 : UInt64).toNat = 168 := rfl
  have h136 : (136 : UInt64).toNat = 136 := rfl
  have hTotPtr : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 0) +
      InsPoolOff.totalShares).toNat = (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 0).toNat + 104 := by
    have hL := hIn0.2.1
    change (AccountView.dataPtr _).toNat + (sR.readU64 _).toNat + _ < 2 ^ 64 at hL
    rw [hL0] at hL
    have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
    rw [u64_add_toNat_noWrap (by omega), hD0, h16]
  have hKind0 : sR.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c fMetasR fSgR) 0) +
      InsPoolOff.poolKind) = 0 :=
    (serializeTx_slot_readU8_at c fMetasR fSgR fIxR fModProg hB (j := 0) (by decide)
      (hNd 0 (by decide)) hA0 InsPoolOff.poolKind (hPSz.symm ▸ by decide)).trans hPF.2.2.1
  refine ⟨
    { parsed := hParse4
      ixLen := by
        change ((9 : UInt64) >= 9) = true
        decide
      wRec := bne_iff_ne.mpr ((serializeTx_slot_accIsWritable c fMetasR fSgR fIxR fModProg hB
        (j := 1) (by decide) (hNd 1 (by decide))).mpr (by decide +kernel))
      signer := bne_iff_ne.mpr ((serializeTx_slot_accIsSigner c fMetasR fSgR fIxR fModProg hB
        (j := 2) (by decide) (hNd 2 (by decide))).mpr (by simp [fMetasR, fSgR]))
      ownPool := by
        change decide (accOwner sR _ = _) = true
        rw [hO0, hPid]
        decide
      lenPool := hL0.symm ▸ by decide
      magPool := by
        have h := (req_readU32 hB 0 (by decide) hA0 InsPoolOff.magic
          (hPSz.symm ▸ by decide)).trans hPF.2.2.2.1
        change (sR.readU32 _ == _) = true
        rw [h]
        rfl
      ownRec := by
        change decide (accOwner sR _ = _) = true
        rw [hO1, hPid]
        decide
      lenRec := hL1.symm ▸ rfl
      magRec := by
        have h := (req_readU32 hB 1 (by decide) hA1 InsRecOff.magic
          (hRSz.symm ▸ by decide)).trans hRF.2.1
        change (sR.readU32 _ == _) = true
        rw [h]
        rfl
      poolKey := by
        have h := (req_readPk hB 1 (by decide) hA1 InsRecOff.pool
          (hRSz.symm ▸ by decide)).trans hRF.2.2.1
        change decide (readPubkey sR _ = accKey sR _) = true
        rw [h, hK0]
        decide
      ownKey := by
        have h := (req_readPk hB 1 (by decide) hA1 InsRecOff.owner
          (hRSz.symm ▸ by decide)).trans hRF.2.2.2.1
        change decide (readPubkey sR _ = accKey sR _) = true
        rw [h, hK2]
        decide
      reqPos := by
        rw [hReq400]
        decide
      delayPos := by
        rw [hDl2800]
        decide
      mktKey := by
        have h := (req_readPk hB 0 (by decide) hA0 InsPoolOff.market
          (hPSz.symm ▸ by decide)).trans hPF.2.2.2.2.2.2.2.2.1
        change decide (accKey sR _ = _) = true
        rw [hK3, h]
        decide
      totPos := by
        rw [hTot2000]
        decide
      reqLe := by
        have h := (req_readU64 hB 1 (by decide) hA1 InsRecOff.shares
          (hRSz.symm ▸ by decide)).trans hRF.2.2.2.2.1
        rw [hReq400, h]
        decide
      fitNav := fun _ _ => by
        rw [hIns4000, hFront0]
        decide
      fitCap := by
        unfold reqNav
        rw [hLive]
        simp only [↓reduceIte, beq_self_eq_true]
        rw [hReq400, hIns4000, hFront0, hTot2000]
        decide
      fitUnlock := by
        rw [hDl2800]
        change (2900 : UInt64).toNat + (2800 : UInt64).toNat < 2 ^ 64
        decide
      room := ⟨by
        change 49 ≤ STACK_MEM_HI.toNat
        decide, by
        change STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
        decide⟩
      align := by
        change STACK_MEM_HI.toNat % 8 = 0
        decide
      layRec := by
        have hL := hIn1.2.1
        change (AccountView.dataPtr _).toNat + (sR.readU64 _).toNat + _ < 2 ^ 64 at hL
        rw [hL1] at hL
        have hLo := hIn1.1.1
        dsimp only [c] at hD1 hL hLo ⊢
        exact ⟨by omega, by omega⟩
      layTot := by
        have hL := hIn0.2.1
        change (AccountView.dataPtr _).toNat + (sR.readU64 _).toNat + _ < 2 ^ 64 at hL
        rw [hL0] at hL
        have hLo := hIn0.1.1
        dsimp only [c] at hD0 hTotPtr hL hLo ⊢
        exact ⟨by omega, by omega⟩
      disjTot := by
        have hDisj := slot_disj_10240 (progId := fModProg) hB (i := 0) (j := 1) (by decide)
          (by decide) (by decide) (hNd 0 (by decide)) (hNd 1 (by decide))
        change (AccountView.dataPtr _).toNat + (sR.readU64 _).toNat + _ ≤ _ ∨
          (AccountView.dataPtr _).toNat + (sR.readU64 _).toNat + _ ≤ _ at hDisj
        rw [hL0, hL1] at hDisj
        dsimp only [c] at hD0 hD1 hTotPtr hDisj ⊢
        exact hDisj.imp (fun hl => by omega) (fun hr => by omega) },
    (req_readU64 hB 1 (by decide) hA1 InsRecOff.pendingWithdrawShares
      (hRSz.symm ▸ by decide)).trans hRF.2.2.2.2.2,
    hLive,
    by
      unfold peekPoolKind
      dsimp only [sR] at hL0 hKind0 ⊢
      rw [bind_run hCh.parse]
      have hN4 : UInt64.ofNat (txAccSpecs c fMetasR fSgR).length = 4 := by
        rw [txAccSpecs_length]
        rfl
      simp only [AccountView.dataLen, rawLoadU64, Bind.bind, SolanaM.bind, hL0, hN4]
      rw [show (decide ((4 : UInt64) ≥ 1) && decide ((168 : UInt64) > InsPoolOff.poolKind)) =
        true by decide]
      simp only [↓reduceIte, loadU8, rawLoadU8, hKind0]
      rfl,
    hCh.parse,
    by
      change decide ((9 : UInt64) ≥ 1) = true
      decide,
    (ix_readU8_of_memEq (c := c) (metas := fMetasR) (sg := fSgR) (ix := fIxR) (progId := fModProg)
      (s := sR) hB rfl (off := 0) (by omega)).trans hIxF.2.1,
    hReq400, hDl2800⟩

#print axioms fChain_reqPrep

end Percolator.Verify.TypedInsDelayedExitWitnessReq

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitWitnessReq."
