import Percolator.Verify.TypedBufDelayedExitWdCore
import Percolator.Verify.TypedInsDelayedExitBridge
import LeanSVM.Verify.Hygiene

/-!
# Shared Buffer Withdraw Hypotheses Part 2B: `EndToEndPoolHyps 1` (Issue #167)

Assembles `EndToEndPoolHyps 1` on `serializeLinkedInsTx c metas sg ix fModProg fCoreProg`
directly from `BufWdInputs` (working on BOTH `bChain1` and `s3.chain`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedBufDelayedExitWdEnd

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.ChainLiveness
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsWithdrawExists
  Percolator.Verify.TypedCoreCpiDischarge Percolator.Verify.TypedInsDelayedExitBridge
  Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitTxGeom
  Percolator.Verify.TypedBufDelayedExitFixture Percolator.Verify.TypedBufDelayedExitWdSlots
  Percolator.Verify.TypedBufDelayedExitWdHyps1 Percolator.Verify.TypedBufDelayedExitWdCore

theorem bufWd_endToEnd {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {recKey ownerKey destKey : Pubkey}
    {bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay : UInt64}
    (I : BufWdInputs c metas sg ix recKey ownerKey destKey
      bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay) :
    let sW := serializeLinkedInsTx c metas sg ix fModProg fCoreProg
    let specs := txAccSpecs c metas sg
    let v := accPtr ACC_MEM_LO specs
    let ixS : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
    let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + 9
    EndToEndPoolHyps 1 sW ACC_MEM_LO 10 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
      (v 9) pid ixS bufCash ∧
    sW.readU8 (ixS.ptr + 0) = 2 ∧
    sW.readU8 (AccountView.dataPtr (v 0) + InsPoolOff.poolKind) = 1 ∧
    sW.readU64 (ixS.ptr + 1) = burn ∧
    wdPayNat sW ixS (AccountView.dataPtr (v 0)) (AccountView.dataPtr (v 1)) bufCash = pay.toNat ∧
    splBalance sW (v 7) = vltSplBal := by
  intro sW specs v ixS pid
  obtain ⟨hP10, hGd, hSc, hCall, hW3, hW4, hW5, hW7, hCW3, hCW4, hCW5, hCW7, hPda, hOff⟩ :=
    bufWd_part1 I (s := sW) rfl rfl rfl
  obtain ⟨hOp2, hBurnRd, hKind1, hCd0, hDl2800, hTotRd, hPendRd, hUnlRd, hCapRd, hMIdEq, hBufRd,
    hMMag, hMOwn, hMLen4, hK9, hK0⟩ := hSc
  have hC := bufWd_coreCpi I (s := sW) rfl rfl
  have hIn (j : Nat) (hj : j < 10) := bwd_inAcc I (s := sW) rfl j hj
  have hD (j : Nat) (hj : j < 10) := dataPtr_toNat_of_lt (a := v j) (hIn j hj).1.2
  have hMLen := bwd_metasLen I
  have hA0 : c.accts (metas[0]'(by omega)).key = some I.p0 := by simp only [I.metasEq]
                                                                 exact I.a0
  have hA1 : c.accts (metas[1]'(by omega)).key = some I.p1 := by simp only [I.metasEq]
                                                                 exact I.a1
  have hA4 : c.accts (metas[4]'(by omega)).key = some I.p4 := by simp only [I.metasEq]
                                                                 exact I.a4
  have hA7 : c.accts (metas[7]'(by omega)).key = some I.p7 := by simp only [I.metasEq]
                                                                 exact I.a7
  have hL0 : sW.readU64 (v 0 + ABI.accDataLenOffset) = 168 := by
    rw [bwd_slotLen I (s := sW) rfl 0 (by decide), bAcctOrEmpty hA0, I.p0Sz]
    rfl
  have hL1 : sW.readU64 (v 1 + ABI.accDataLenOffset) = 136 := by
    rw [bwd_slotLen I (s := sW) rfl 1 (by decide), bAcctOrEmpty hA1, I.p1Sz]
    rfl
  have hL4 : sW.readU64 (v 4 + ABI.accDataLenOffset) = 464 := by
    rw [bwd_slotLen I (s := sW) rfl 4 (by decide), bAcctOrEmpty hA4, I.p4Sz]
    rfl
  have hPay : wdPayNat sW ixS (AccountView.dataPtr (v 0)) (AccountView.dataPtr (v 1)) bufCash =
      pay.toNat := by
    unfold wdPayNat capNat
    rw [hDl2800, hBurnRd, hTotRd, hPendRd, hCapRd]
    simp only [show (2800 : UInt64) > 0 by decide, ↓reduceIte]
    exact I.payEq.symm
  have hVBal7 : splBalance sW (v 7) = vltSplBal :=
    (bwd_rd64 I (s := sW) rfl 7 (by decide) hA7 64 (I.p7Sz.symm ▸ by decide)).trans I.p7Bal
  have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h168 : (168 : UInt64).toNat = 168 := rfl
  have h136 : (136 : UInt64).toNat = 136 := rfl
  have h464 : (464 : UInt64).toNat = 464 := rfl
  have hMSz : MktOff.size.toNat = 464 := rfl
  have hMSz88 : (88 + MktOff.size).toNat = 552 := rfl
  have hPSz88 : (88 + InsPoolOff.size).toNat = 256 := rfl
  have hR1Out (j : Nat) (hj : j < 10) (hne : 1 ≠ j) :
      (AccountView.dataPtr (v 1)).toNat + 136 ≤ (v j).toNat ∨
      (AccountView.dataPtr (v j)).toNat + (sW.readU64 (v j + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ (AccountView.dataPtr (v 1)).toNat := by
    have hDj := bwd_disj I (s := sW) rfl 1 j (by decide) hj hne
    dsimp only [v, specs] at hDj ⊢
    have hD1 := hD 1 (by decide)
    dsimp only [v, specs] at hD1
    have hL1' : sW.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset) = 136 :=
      hL1
    rw [hL1'] at hDj
    exact hDj.imp (fun hl => by omega) (fun hr => by omega)
  have hTotPtr : (AccountView.dataPtr (v 0) + InsPoolOff.totalShares).toNat = (v 0).toNat + 104 := by
    have hL := (hIn 0 (by decide)).2.1
    have hD0 := hD 0 (by decide)
    dsimp only [v, specs] at hL hD0 ⊢
    have hL0' : sW.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0 + ABI.accDataLenOffset) = 168 := hL0
    rw [hL0'] at hL
    have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
    rw [u64_add_toNat_noWrap (by omega), hD0, h16]
  have hP0Out (j : Nat) (hj : j < 10) (hne : 0 ≠ j) :
      (AccountView.dataPtr (v 0) + InsPoolOff.totalShares).toNat + 8 ≤ (v j).toNat ∨
      (AccountView.dataPtr (v j)).toNat + (sW.readU64 (v j + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤
        (AccountView.dataPtr (v 0) + InsPoolOff.totalShares).toNat := by
    have hDj := bwd_disj I (s := sW) rfl 0 j (by decide) hj hne
    have hTp := hTotPtr
    dsimp only [v, specs] at hDj hTp ⊢
    have hD0 := hD 0 (by decide)
    dsimp only [v, specs] at hD0
    have hL0' : sW.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0 + ABI.accDataLenOffset) = 168 := hL0
    rw [hL0'] at hDj
    exact hDj.imp (fun hl => by omega) (fun hr => by omega)
  refine ⟨
    { parsed := hP10
      guards := hGd
      minOk := by change 0 ≤ _
                  exact Nat.zero_le _
      room := ⟨by change 96 + 56 + 736 + 1 ≤ STACK_MEM_HI.toNat
                  decide, by change STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
                             decide⟩
      align := by change STACK_MEM_HI.toNat % 8 = 0
                  decide
      receiptMem := ⟨by have hLo := (hIn 1 (by decide)).1.1
                        have hD1 := hD 1 (by decide)
                        dsimp only [v, specs] at hLo hD1 ⊢
                        omega,
                     by have hUp := (hIn 1 (by decide)).2.1
                        change (AccountView.dataPtr (v 1)).toNat +
                          (sW.readU64 (v 1 + ABI.accDataLenOffset)).toNat +
                          MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 at hUp
                        rw [hL1] at hUp
                        omega⟩
      poolHdr := (hIn 0 (by decide)).1
      poolMem := ⟨by have hLo := (hIn 0 (by decide)).1.1
                     have hD0 := hD 0 (by decide)
                     dsimp only [v, specs] at hLo hD0 ⊢
                     omega,
                  by have hUp := (hIn 0 (by decide)).2.1
                     change (AccountView.dataPtr (v 0)).toNat +
                       (sW.readU64 (v 0 + ABI.accDataLenOffset)).toNat +
                       MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 at hUp
                     rw [hL0] at hUp
                     omega⟩
      cooled := fun h => by
        rw [hCd0] at h
        exact (UInt64.not_lt_zero h).elim
      delayed := fun _ => ⟨by rw [hPendRd]
                              exact I.pendPos,
                           by rw [hBurnRd, hPendRd]
                              exact I.burnLePend,
                           by rw [hUnlRd, serializeLinkedInsTx_slot]
                              exact I.matured⟩
      mktHdr := (hIn 4 (by decide)).1
      mktMem := ⟨by have hLo := (hIn 4 (by decide)).1.1
                    have hD4 := hD 4 (by decide)
                    dsimp only [v, specs] at hLo hD4 ⊢
                    omega,
                 by have hUp := (hIn 4 (by decide)).2.1
                    change (AccountView.dataPtr (v 4)).toNat +
                      (sW.readU64 (v 4 + ABI.accDataLenOffset)).toNat +
                      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 at hUp
                    rw [hL4] at hUp
                    omega⟩
      mktPoolDisj := by
        have hDj := bwd_disj I (s := sW) rfl 4 0 (by decide) (by decide) (by decide)
        dsimp only [v, specs] at hDj ⊢
        have hD4 := hD 4 (by decide)
        have hD0 := hD 0 (by decide)
        dsimp only [v, specs] at hD4 hD0
        have hL4' : sW.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4 + ABI.accDataLenOffset) =
            464 := hL4
        have hL0' : sW.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0 + ABI.accDataLenOffset) =
            168 := hL0
        rw [hL4', hL0'] at hDj
        exact hDj.imp (fun hl => by omega) (fun hr => by omega)
      mktOwn := hMOwn
      mktLen := hMLen4
      mktMagic := hMMag
      mktId := hMIdEq
      mktCash := hBufRd
      percMem := (hIn 9 (by decide)).1
      handler := ⟨defaultCpiHandler, by
        change calleeLinkedProgramCpiHandler fCoreProg Core.dispatch defaultCpiHandler =
          calleeLinkedProgramCpiHandler (accKey sW (v 9)) Core.dispatch defaultCpiHandler
        rw [hK9]⟩
      link := by
        change ([pubkeyToBytes fCoreProg]).contains (pubkeyToBytes (accKey sW (v 9))) = true
        rw [hK9]
        simp
      callerLen := by change (pubkeyToBytes fModProg).length = 32
                      decide +kernel
      noBase := rfl
      callerSlots := hCall
      wDex := hW3
      wMkt := hW4
      wDest := hW5
      wVault := hW7
      wCallerDex := hCW3
      wCallerMkt := hCW4
      wCallerDest := hCW5
      wCallerVault := hCW7
      poolPda := hPda
      poolOffCurve := hOff
      recOut := by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hR1Out 3 (by decide) (by decide)
        · exact hR1Out 4 (by decide) (by decide)
        · exact hR1Out 0 (by decide) (by decide)
        · exact hR1Out 5 (by decide) (by decide)
        · exact hR1Out 6 (by decide) (by decide)
        · exact hR1Out 7 (by decide) (by decide)
        · exact hR1Out 8 (by decide) (by decide)
      poolOut := by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hP0Out 3 (by decide) (by decide)
        · exact hP0Out 4 (by decide) (by decide)
        · exact hP0Out 5 (by decide) (by decide)
        · exact hP0Out 6 (by decide) (by decide)
        · exact hP0Out 7 (by decide) (by decide)
        · exact hP0Out 8 (by decide) (by decide)
      percClear := by
        have h19 := bwd_disj I (s := sW) rfl 1 9 (by decide) (by decide) (by decide)
        have h09 := bwd_disj I (s := sW) rfl 0 9 (by decide) (by decide) (by decide)
        have hTp := hTotPtr
        dsimp only [v, specs] at h19 h09 hTp ⊢
        have hD1 := hD 1 (by decide)
        have hD0 := hD 0 (by decide)
        have hD9 := hD 9 (by decide)
        have hK9p : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9)).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9).toNat + 8 := by
          have hUp := (hIn 9 (by decide)).1.2
          have h8 : ABI.accKeyOffset.toNat = 8 := rfl
          unfold AccountView.keyPtr
          rw [u64_add_toNat_noWrap (by omega), h8]
        dsimp only [v, specs] at hD1 hD0 hD9
        have hL1' : sW.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset) =
            136 := hL1
        have hL0' : sW.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0 + ABI.accDataLenOffset) =
            168 := hL0
        rw [hL1'] at h19
        rw [hL0'] at h09
        exact ⟨h19.imp (fun hl => by omega) (fun hr => by omega),
          h09.imp (fun hl => by omega) (fun hr => by omega)⟩
      coreCpi := fun p0 hp0 _ => by
        have hpEq : p0 = pay := UInt64.toNat_inj.mp (hp0.trans hPay)
        exact hpEq.symm ▸ hC },
    hOp2, hKind1, hBurnRd, hPay, hVBal7⟩

#print axioms bufWd_endToEnd

end Percolator.Verify.TypedBufDelayedExitWdEnd

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBufDelayedExitWdEnd."
