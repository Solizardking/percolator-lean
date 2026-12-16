import Percolator.Verify.AbstractAuthenticModuleSlotRead

/-! `CpiCallsWithin WellFormedCorePoolCpi (handleWithdraw ACC_MEM_LO)` and `InsWithdrawLayoutOk`. -/
namespace Percolator.Verify.AbstractAuthenticModuleWithdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto Percolator
  Percolator.InsuranceModule Percolator.Verify.AbstractAuthenticCorePoolFrame
  Percolator.Verify.AbstractAuthenticCorePoolCpi
  Percolator.Verify.AbstractAuthenticModuleCpiStage Percolator.Verify.AbstractAuthenticModuleCpiWithdraw
  Percolator.Verify.AbstractAuthenticModuleLayout Percolator.Verify.AbstractAuthenticModuleWithdrawStage
  Percolator.Verify.AbstractAuthenticModuleWithdrawFrame Percolator.Verify.AbstractAuthenticModuleSlotRead
  Percolator.Verify.AbstractCorePoolHistory Percolator.Verify.AbstractGovernanceSpecs
  Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
  Percolator.Verify.AbstractShareLedgerIns

theorem cpiCallsWithin_handleWithdraw {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {modId : Pubkey} {hCpi : VerifyCpiHandler} {t : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (hRun : handleWithdraw ACC_MEM_LO (serializeTxWithCpi c metas sg ix modId hCpi) = .ok () t) :
    let s := serializeTxWithCpi c metas sg ix modId hCpi
    CpiCallsWithin WellFormedCorePoolCpi (handleWithdraw ACC_MEM_LO) s t ∧ ∃ a : InsLiquidityAccounts,
      a.Parsed ACC_MEM_LO s ∧ (MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat →
        modId ≠ accKey s a.core →
        InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault
          a.tokenProgram a.core) := by
  intro s
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix modId hCpi bounds
  unfold handleWithdraw at hRun ⊢
  obtain ⟨kind, uP, hPeek, hRunK⟩ := (bind_ok_iff ..).mp hRun
  have hPeekS : uP = s := peekPoolKind_ro hPeek
  subst hPeekS
  rw [handleWithdrawK_eq_stages] at hRunK
  obtain ⟨⟨a, bSh, curSh, totSh, delay, capLim, ins, pay, newTot⟩, pre, hPre, hRest1⟩ := (bind_ok_iff ..).mp hRunK
  obtain ⟨⟨⟩, written, hWr, hRest2⟩ := (bind_ok_iff ..).mp hRest1
  obtain ⟨⟨⟩, cpiEnd, hBr, hLogRun⟩ := (bind_ok_iff ..).mp hRest2
  have hR889 : StackRoom s 889 := ⟨show 889 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  obtain ⟨hAdm, hRecSz, hStPre, hFrPre⟩ :=
    wdPreWrites_facts ⟨Nat.le_trans (by decide : 120 ≤ 889) hR889.1, hR889.2⟩ hPre
  obtain ⟨b, hNdB, ep0, ep1, _, ep3, ep4, ep5, ep6, ep7, ep8, ep9, epP⟩ := deposit_bundle bounds hAdm
  dsimp only [TxSlotBundle.slotPtr, TxSlotBundle.progIdPtr, TxSlotBundle.specs]
    at ep0 ep1 ep3 ep4 ep5 ep6 ep7 ep8 ep9 epP
  have hLen10 : 10 ≤ metas.length := b.hLen
  have hSL : 10 ≤ (txAccSpecs c metas sg).length := (txAccSpecs_length c metas sg).symm ▸ hLen10
  have hNd : ∀ k : Fin 10, ((txAccSpecs c metas sg)[k.val]'(by omega)).isDup = false := fun k => b.hNonDup k (hNdB k)
  have hDl0 (k : Nat) (hk : k < 10) : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + ABI.accDataLenOffset) =
      ((txAccSpecs c metas sg)[k]'(by omega)).dataLen := (nonDup_slot_bounds hv (by omega) (hNd ⟨k, hk⟩)).2.2.1
  have hSz0 : InsPoolOff.size.toNat ≤ ((txAccSpecs c metas sg)[0]'(by omega)).dataLen.toNat := by
    simpa only [ep0, hDl0 0 (by decide)] using UInt64.le_iff_toNat_le.mp hAdm.poolSize
  have hSz1 : InsRecOff.size.toNat ≤ ((txAccSpecs c metas sg)[1]'(by omega)).dataLen.toNat := by
    rw [ep1, hDl0 1 (by decide)] at hRecSz
    exact Nat.le_of_eq (congrArg UInt64.toNat hRecSz).symm
  have hSlotV (k : Nat) (hk : k < 10) (off w0 : UInt64)
      (hf : off.toNat + w0.toNat ≤ 88 + ((txAccSpecs c metas sg)[k]'(by omega)).dataLen.toNat) :=
    slot_subspan_valid (k := k) bounds (by omega) (hNd ⟨k, hk⟩) (off := off) (w0 := w0) hf
  have hC : ABI.accDataOffset.toNat = 88 ∧ 56 + 96 ≤ STACK_MEM_HI.toNat ∧
      736 + 56 + 96 + 1 ≤ STACK_MEM_HI.toNat ∧ (736 : UInt64).toNat = 736 := by decide
  obtain ⟨hWrSp, hWrFr⟩ := wdBurnWrites_frame (ep0 ▸ hSlotV 0 (by decide) ABI.accDataOffset InsPoolOff.size (by omega))
    (ep1 ▸ hSlotV 1 (by decide) ABI.accDataOffset InsRecOff.size (by omega)) hWr
  have hFrWr : MemStackOr s written
      (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨ inSpan a.receipt.dataPtr InsRecOff.size x) :=
    ((show MemStackOr s pre (fun _ => False) from fun x hx =>
      hFrPre.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt (Nat.le_refl _)) id)).weaken
      fun _ hf => False.elim hf).trans_same hWrFr
  have hBrCalls : CpiCallsWithin WellFormedCorePoolCpi (if pay > 0 then wdCpiPrep a >>= fun p =>
      cpiWithdrawInsurance a.core p.1 pay (AccountView.keyPtr a.market)
        (AccountView.dataPtr a.pool + InsPoolOff.cooldownSlots)
        (AccountView.dataPtr a.pool + InsPoolOff.withdrawDelaySlots) p.2 (poolWithdrawOp kind) (poolTag kind)
      else pure ()) written cpiEnd := by
    by_cases hPay : pay > 0
    · simp only [hPay, ↓reduceIte] at hBr ⊢
      obtain ⟨⟨accs7, bump⟩, cpiStart, hPrep, hCpiRun⟩ := (bind_ok_iff ..).mp hBr
      have hWrHi : written.stackSp.toNat ≤ STACK_MEM_HI.toNat := hWrSp ▸ hStPre.2
      have hWrRoom : 56 ≤ written.stackSp.toNat := by
        have _ := hStPre.1
        have _ := hR889.1
        rw [hWrSp]
        omega
      obtain ⟨hPrepSt, hPrepFr, hTblA⟩ := wdCpiPrep_frame hWrRoom hWrHi hPrep
      rw [ep3, ep4, ep0, ep5, ep6, ep7, ep8] at hTblA
      have hFrAll := hFrWr.trans_same (hPrepFr.weaken fun _ hf => False.elim hf)
      have hDlCpi (k : Fin 10) :
          cpiStart.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k.val + ABI.accDataLenOffset) =
            ((txAccSpecs c metas sg)[k.val]'(by omega)).dataLen :=
        (memStackOr_readU64_outside hFrAll
          (hSlotV k.val k.isLt ABI.accDataLenOffset 8 (Nat.le_trans (by decide) (Nat.le_add_right 88 _))).1
          (Nat.le_of_lt
            (hSlotV k.val k.isLt ABI.accDataLenOffset 8 (Nat.le_trans (by decide) (Nat.le_add_right 88 _))).2)
          fun y hy => ep0 ▸ ep1 ▸ slot_hdr_disj_pool_rec hv hSL hNd hSz0 hSz1 k.isLt (by decide) y hy).trans
          (hDl0 k.val k.isLt)
      have hKeyCpi (k : Nat) (hk : k < 10) :
          readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k)) =
            ((txAccSpecs c metas sg)[k]'(by omega)).key := by
        have hSp := hSlotV k hk ABI.accKeyOffset 32 (Nat.le_trans (by decide) (Nat.le_add_right 88 _))
        rw [AccountView.keyPtr]
        refine (memStackOr_readPubkey_outside hFrAll hSp.1 (Nat.le_of_lt hSp.2) fun y hy =>
          ep0 ▸ ep1 ▸ slot_hdr_disj_pool_rec hv hSL hNd hSz0 hSz1 hk (by decide) y hy).trans ?_
        have hs := hv.slotsValid k (by omega)
        simp only [ValidAccSlot, hNd ⟨k, hk⟩, Bool.false_eq_true, ↓reduceIte] at hs
        exact hs.2.2.2.2.1
      have hCpiRoom : StackRoom cpiStart 736 ∧ (736 : UInt64) < cpiStart.stackSp := by
        have _ := hStPre.1
        have hSt2 := hWrSp ▸ hPrepSt.1
        have _ := hR889.1
        exact ⟨⟨by omega, Nat.le_trans hPrepSt.2 hWrHi⟩, UInt64.lt_iff_toNat_lt.mpr (by omega)⟩
      exact cpiRunWithin_free_bind (cpiFree_wdCpiPrep _) hPrep (cpiHandler_eq_of_free (cpiFree_wdCpiPrep _) hPrep)
        (cpiCallsWithin_cpiWithdrawInsurance hv hSL hNd
          (nonDup_keys_ne (by omega) (by omega) (by decide) (hNd 3) (hNd 4))
          hDlCpi (hKeyCpi 3 (by decide)) (hKeyCpi 4 (by decide)) hCpiRoom.1 hCpiRoom.2 hTblA hCpiRun)
    · simp only [hPay, ↓reduceIte] at hBr ⊢
      exact .free (by cpi_free) hBr (cpiHandler_eq_of_free (by cpi_free) hBr)
  refine ⟨cpiRunWithin_free_bind (by cpi_free) hPeek rfl ?_, ⟨a, hAdm.parsed, fun hMktSz hModNe => ⟨?_, ?_⟩⟩⟩
  · rw [handleWithdrawK_eq_stages]
    exact cpiRunWithin_free_bind (cpiFree_wdPreWrites _ _) hPre (cpiHandler_eq_of_free (cpiFree_wdPreWrites _ _) hPre)
      (cpiRunWithin_free_bind (cpiFree_wdBurnWrites _ _ _ _ _ _) hWr
        (cpiHandler_eq_of_free (cpiFree_wdBurnWrites _ _ _ _ _ _) hWr)
        (.bind hBrCalls (.free (cpiFree_log64 _ _ _ _ _) hLogRun
          (cpiHandler_eq_of_free (cpiFree_log64 _ _ _ _ _) hLogRun))))
  · rw [ep0, ep1, ep3, ep4, ep5, ep6, ep7, ep8, ep9]
    exact liquidityLayout_of_ten_slots (modId := modId) (hCpi := hCpi) bounds hLen10 hNd hSz0 hSz1
      (by
        rw [ep4, hDl0 4 (by decide)] at hMktSz
        exact hMktSz)
      (pIdx := [3, 4, 5, 6, 7, 8]) (rIdx := [3, 4, 0, 5, 6, 7, 8]) (by decide) (by decide)
  · rw [hAdm.poolOwner, epP]
    change readPubkey (serializeTx c metas sg ix modId)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size) ≠ accKey s a.core
    rw [serializeTx_progId_eq c metas sg ix modId bounds]
    exact hModNe
end Percolator.Verify.AbstractAuthenticModuleWithdraw
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticModuleWithdraw."
