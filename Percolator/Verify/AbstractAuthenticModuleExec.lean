import Percolator.Verify.AbstractAuthenticModuleDepositExec

/-! End-to-end `.committed`-mode withdraw & 4-op pool step theorems for `InsuranceModule.dispatch`. -/
namespace Percolator.Verify.AbstractAuthenticModuleExec
open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto Percolator
  Percolator.InsuranceModule Percolator.Verify.TypedChainComposition Percolator.Verify.TypedAuthenticCorePoolFrame
  Percolator.Verify.TypedAuthenticCoreReplayPrims Percolator.Verify.AbstractAuthenticModuleLayout
  Percolator.Verify.AbstractAuthenticModuleWithdrawStage Percolator.Verify.AbstractAuthenticModuleWithdrawFrame
  Percolator.Verify.AbstractAuthenticModuleDepExtract Percolator.Verify.AbstractAuthenticLinkedStage
  Percolator.Verify.AbstractAuthenticLinkedCpiPost Percolator.Verify.AbstractAuthenticLinkedMidInv
  Percolator.Verify.AbstractAuthenticLinkedMetaPres Percolator.Verify.AbstractAuthenticModuleSlotRead
  Percolator.Verify.AbstractAuthenticModulePoolHelpers Percolator.Verify.AbstractAuthenticModulePoolNav
  Percolator.Verify.AbstractAuthenticModulePoolWorld Percolator.Verify.AbstractAuthenticModuleDepositExec
  Percolator.Verify.AbstractShareLedgerIns Percolator.Verify.TypedCorePoolHistoryProjection
  Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.TypedInsuranceSpecs
  Percolator.Verify.TypedBufferNavAndBounty Percolator.Verify.TypedCorePoolNavComplete

abbrev LinkedPoolResult {w : TypedWorld} (t : Tracking w) (s1 : Snapshot t) (metas : List TxAccMeta)
    (sg : List Pubkey) (post : SvmState) : Prop :=
  let c' := commitTx s1.chain metas sg post
  w.Inv c' ∧ w.Frozen s1.chain c' ∧ ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
    s2.nav.Good ∧ PoolNavEdgeFacts t.cap s1.nav s2.nav

theorem authentic_linked_withdraw_step {w : TypedWorld} {t : Tracking w} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState} (isBuf : Bool)
    (s1 : Snapshot t) (env : ModuleEnv w t) (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey)
    (hGood : s1.nav.Good) (bounds : AgaveTxBounds s1.chain metas sg ix) (hAuth : AuthenticCpi w hCpi)
    (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hPool0 : metas.head?.map TxAccMeta.key = some (if isBuf then t.bufPool else t.insPool))
    (hRetain : ∀ p, s1.chain.accts (if isBuf then t.bufPool else t.insPool) = some p →
      (byteArrayReadU64 ix 1).toNat < (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    let c' := commitTx s1.chain metas sg post
    w.Inv c' ∧ w.Frozen s1.chain c' ∧ ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ WdPostFacts isBuf s1 s2 := by
  intro c'
  have hRun := (dispatch_linked_op_run bounds hLen hOp hDisp).2 rfl
  unfold handleWithdraw at hRun
  obtain ⟨kind, uP, hPeek, hRunK⟩ := (bind_ok_iff ..).mp hRun
  have hUP : uP = serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi := peekPoolKind_ro hPeek
  subst hUP
  rw [handleWithdrawK_eq_stages] at hRunK
  obtain ⟨⟨a, bSh, curSh, totSh, delay, capLim, ins, pay, newTot⟩, pre, hPre, hRest1⟩ := (bind_ok_iff ..).mp hRunK
  obtain ⟨⟨⟩, written, hWr, hRest2⟩ := (bind_ok_iff ..).mp hRest1
  obtain ⟨⟨⟩, cpiEnd, hBr, hLogRun⟩ := (bind_ok_iff ..).mp hRest2
  dsimp only at hWr hBr hLogRun
  rw [show c' = commitTx s1.chain metas sg cpiEnd from commitTx_eq_of_mem_eq s1.chain metas sg (log64_mem_eq hLogRun)]
  have hR889 : StackRoom (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) 889 :=
    ⟨show 889 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  obtain ⟨hAdm, hRecSzPre, hStPre, hFrPre, hMK, hRecOwnEq, hBShEq, hTotShEq, _, hBLeT, hNewTotEq,
      sCap, hFrCap, hPayLe, hInsDisj⟩ := wdPreWrites_spec ⟨Nat.le_trans (by decide : 120 ≤ 889) hR889.1, hR889.2⟩ hPre
  have hS := linked_adm_mkt_setup isBuf s1 bounds hPool0 hPeek hAdm ⟨_, .refl _ _, hRecSzPre, hRecOwnEq⟩ hMK
  have hLen10 := hS.hLen10
  have hSL := hS.hSL
  obtain ⟨ep0, ep1, _, ep3, ep4, ep5, ep6, ep7, ep8, ep9, _⟩ := hS.ep
  obtain ⟨hSz0, hSz1, _, hSp0, hSp1, hTotSp, hSepPR⟩ := hS.spans
  dsimp only at ep0 ep1 ep3 ep4 ep5 ep6 ep7 ep8 ep9 hSp0 hSp1 hTotSp hSepPR
  have hC : ABI.accDataOffset.toNat = 88 ∧ MktOff.size.toNat = 464 ∧ (8 : UInt64).toNat = 8 ∧
      56 + 96 ≤ STACK_MEM_HI.toNat ∧ 736 + 56 + 96 + 1 ≤ STACK_MEM_HI.toNat ∧
      (736 : UInt64).toNat = 736 ∧ (0 : UInt64).toNat = 0 := by decide
  have hSlotV (k : Nat) (hk : k < 10) (off w0 : UInt64)
      (hf : off.toNat + w0.toNat ≤ 88 + ((txAccSpecs s1.chain metas sg)[k]'(by omega)).dataLen.toNat) :=
    slot_subspan_valid (k := k) bounds (by omega) (hS.hNd ⟨k, hk⟩) (off := off) (w0 := w0) hf
  have hMktOwnSp := hSlotV 4 (by decide) ABI.accOwnerOffset 32 (Nat.le_trans (by decide) (Nat.le_add_right 88 _))
  have hCoreKSp := hSlotV 9 (by decide) ABI.accKeyOffset 32 (Nat.le_trans (by decide) (Nat.le_add_right 88 _))
  have hCashSp0 : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) 4) +
      poolCashOff (if isBuf then 1 else 0)).toNat ∧
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) 4) +
        poolCashOff (if isBuf then 1 else 0)).toNat + 8 ≤ 2 ^ 64 := by
    have _ := poolCashOff_fit (if isBuf then 1 else 0)
    have hS0 := hSlotV 4 (by decide) (ABI.accDataOffset + poolCashOff (if isBuf then 1 else 0)) 8
      (by have _ := u64_add_toNat_noWrap (a := ABI.accDataOffset) (b := poolCashOff (if isBuf then 1 else 0)) (by omega)
          omega)
    rw [AccountView.dataPtr, u64_add_assoc]
    exact ⟨hS0.1, Nat.le_of_lt hS0.2⟩
  have hFrM : MemStackOr (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) sCap (fun _ => False) :=
    fun x hx => hFrCap.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt hR889.2) id)
  have hMO := memStackOr_readPubkey_outside hFrM hMktOwnSp.1 (Nat.le_of_lt hMktOwnSp.2) fun _ _ => id
  have hCK := memStackOr_readPubkey_outside hFrM hCoreKSp.1 (Nat.le_of_lt hCoreKSp.2) fun _ _ => id
  have hCa := memStackOr_readU64_outside hFrM hCashSp0.1 hCashSp0.2 fun _ _ => id
  have hInsLeCash : ins.toNat ≤ ((serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi).readU64
      (a.market.dataPtr + poolCashOff (if isBuf then 1 else 0))).toNat :=
    (hS.kindEq ▸ hInsDisj).elim (fun ⟨_, hC⟩ => (hC.trans (ep4 ▸ hCa)) ▸ Nat.le_refl _) (fun h0 => h0 ▸ Nat.zero_le _)
  obtain ⟨p0, hp0, _, hP0Sh, hTotRd0⟩ := hS.hTot0
  have hTotRd0' : totSh.toNat = (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) :=
    hTotShEq ▸ hTotRd0.symm ▸ hP0Sh ▸ rfl
  have hBurnLt : bSh.toNat < (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) := by
    rw [hBShEq, hS.hIxEq, linked_ix_readU64_at1 bounds hS.hIx9, ← hP0Sh]
    exact hRetain p0 hp0
  have hNewTotNat : newTot.toNat = (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) - bSh.toNat :=
    hNewTotEq ▸ (UInt64.toNat_sub_of_le _ _ hBLeT).symm ▸ hTotRd0'.symm ▸ rfl
  have hCashRd : ((serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi).readU64
        (a.market.dataPtr + poolCashOff (if isBuf then 1 else 0))).toNat =
      if isBuf then (acctMktBuffer s1.nav.market).toNat else (acctMktInsurance s1.nav.market).toNat := by
    rw [ep4, linked_slot_readU64 (coreId := w.progId) (modId := t.moduleId) (hCpi := hCpi)
      (k := 4) (off := poolCashOff (if isBuf then 1 else 0)) bounds (by omega) (hS.hNd ⟨4, by decide⟩)
      (hS.hK4.symm ▸ s1.bound.market) (s1.bound.live.2.1.symm ▸ poolCashOff_fit (if isBuf then 1 else 0))]
    cases isBuf
    all_goals rfl
  have hPayBound : pay.toNat ≤ (bSh.toNat *
      (if isBuf then (acctMktBuffer s1.nav.market).toNat else (acctMktInsurance s1.nav.market).toNat)) /
      (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) :=
    hTotRd0' ▸ hCashRd ▸ Nat.le_trans hPayLe (Nat.div_le_div_right (Nat.mul_le_mul_left _ hInsLeCash))
  obtain ⟨hWrSp, hWrFr⟩ := wdBurnWrites_frame (ep0 ▸ hSp0) (ep1 ▸ hSp1) hWr
  obtain ⟨hTotWr, hPoolOnlyWr⟩ := wdBurnWrites_pool_only (ep0 ▸ hSp0) (ep1 ▸ hSp1) (ep0 ▸ ep1 ▸ hSepPR) hWr
  have hFrWr := fr_slot01_lift hR889.2 hS.hLen10 hSz0 hSz1 ep0 ep1 hFrPre hWrFr
  have hPoolOnlyW := linked_pool_only_mem (Nat.le_refl _) hSp0 hFrPre
    (fun x hxP hxNotT => hPoolOnlyWr x (ep0.symm ▸ hxP) (ep0.symm ▸ hxNotT))
  have hTotWr0 : written.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) 0) +
      InsPoolOff.totalShares) = newTot := (ep0 ▸ hTotWr).trans hNewTotEq.symm
  by_cases hPayPos : pay > 0
  · simp only [hPayPos, ↓reduceIte] at hBr
    obtain ⟨⟨accs7, bump⟩, cpiStart, hPrep, hCpiRun⟩ := (bind_ok_iff ..).mp hBr
    have hWrHi : written.stackSp.toNat ≤ STACK_MEM_HI.toNat := hWrSp ▸ hStPre.2
    have hWrRoom : 56 ≤ written.stackSp.toNat := hWrSp ▸ Nat.le_trans (by decide : 56 ≤ 889 - 96)
      (Nat.le_trans (Nat.le_sub_of_add_le hR889.1) hStPre.1)
    obtain ⟨hPrepSt, hPrepFr, hTblA⟩ := wdCpiPrep_frame hWrRoom hWrHi hPrep
    rw [ep3, ep4, ep0, ep5, ep6, ep7, ep8] at hTblA
    have hFrCpi := hFrWr.trans_same (hPrepFr.weaken fun _ hf => False.elim hf)
    have hMeta := (linkedMeta_wdPreWrites kind ACC_MEM_LO _ _ pre hPre).trans
      ((linkedMeta_wdBurnWrites a bSh curSh totSh delay capLim pre () written hWr).trans
        (linkedMeta_wdCpiPrep a written (accs7, bump) cpiStart hPrep))
    have hCpiRoom : StackRoom cpiStart 736 ∧ (736 : UInt64) < cpiStart.stackSp := by
      have _ := hStPre.1
      have h2 := hWrSp ▸ hPrepSt.1
      have _ := hR889.1
      exact ⟨⟨by omega, Nat.le_trans hPrepSt.2 hWrHi⟩, UInt64.lt_iff_toNat_lt.mpr (by omega)⟩
    obtain ⟨u, buf, call, hBufHi, hWire, hUCpi, hULk, hUAlloc, hOpU, hAmtU, hSys⟩ :=
      cpiWithdrawInsurance_extract_spec (serializeLinkedCoreTx_valid_input_of_bounds w.progId s1.chain metas sg ix
        t.moduleId hCpi bounds) hS.hSL hS.hNd hCpiRoom.1 hCpiRoom.2 hTblA hCpiRun
    rw [ep9] at hWire
    have hOpK := poolOp_kind true isBuf
    simp only [↓reduceIte] at hOpK
    rw [hS.kindEq, hOpK] at hOpU
    have hCoreKey : (metas[9]'(by omega)).key = w.progId := by
      rcases hInsDisj with ⟨hOwnC, _⟩ | hIns0
      · have hHdr (j : Fin 10) :=
          linked_slot_header (coreId := w.progId) (modId := t.moduleId) (hCpi := hCpi) bounds (by omega) (hS.hNd j)
        rw [ep4, AccountView.ownerPtr, ep9, AccountView.keyPtr] at hOwnC
        exact (hHdr 9).1.symm.trans ((hMO.symm.trans (hOwnC.trans hCK)).symm.trans
          ((hHdr 4).2.1.trans ((hS.hK4.symm ▸ acctOrEmpty_eq_of_lookup s1.bound.market) ▸ s1.bound.live.1)))
      · exfalso
        rw [hIns0, hC.2.2.2.2.2.2, Nat.mul_zero, Nat.zero_div] at hPayLe
        have := UInt64.lt_iff_toNat_lt.mp hPayPos
        omega
    have hPoolOnly : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) 0))
          InsPoolOff.size x → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) 0) +
            InsPoolOff.totalShares) 8 x →
          cpiStart.mem x = (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi).mem x :=
      fun x hxP hxNotT => (hPrepFr x (fun hOr => hOr.elim (fun hLt => by
        have _ := hSp0.1
        rw [AccountView.dataPtr] at hxP
        unfold inSpan at hxP
        omega) False.elim)).trans (hPoolOnlyW x hxP hxNotT)
    have hTotCpi0 : cpiStart.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) 0) +
        InsPoolOff.totalShares) = newTot := by
      have hTotWr0' := hTotWr0
      rw [AccountView.dataPtr, u64_add_assoc] at hTotWr0'
      have hT := (memStackOr_readU64_outside hPrepFr hTotSp.1 (Nat.le_of_lt hTotSp.2) fun _ _ => id).trans hTotWr0'
      rwa [← u64_add_assoc, ← AccountView.dataPtr] at hT
    exact authentic_pool_cpi7_exec (j2 := ⟨0, by decide⟩) (by decide) true isBuf s1 env hInv hDex hGood
      ⟨bounds, hS.hLen10, hS.hNd, hS.hW0, hS.hW1, hS.hK0, hFrCpi, hPoolOnly, hTotCpi0⟩ hS.hK4 hS.hOwn0 hS.hOwn1
      hS.hRecSz hCoreKey hS.hPbO (Nat.le_trans hPrepSt.2 hWrHi) hBufHi hWire (hUCpi.trans (hMeta.1.trans hAuth))
      (hULk.trans hMeta.2.1) (hUAlloc.trans hMeta.2.2.1) hMeta.2.2.2 hOpU hAmtU hSys
      (hS.hK0 ▸ extSigner_pda env isBuf) (fun h => Bool.noConfusion h) (fun _ => ⟨hBurnLt, hNewTotNat, hPayBound⟩)
  · simp only [hPayPos, ↓reduceIte, Pure.pure, SolanaM.pure] at hBr
    cases hBr
    have hPay0 : pay = 0 := UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos
      fun h => hPayPos (UInt64.lt_iff_toNat_lt.mpr h))
    subst hPay0
    exact wd_zero_pay_commit isBuf s1 env hInv hDex hGood ⟨bounds, hS.hLen10, hS.hNd, hS.hW0, hS.hW1, hS.hK0,
      hFrWr, hPoolOnlyW, hTotWr0⟩ hS.hK4 hS.hOwn0 hS.hOwn1 hS.hRecSz hS.hPbO hBurnLt hNewTotNat

section
variable {w : TypedWorld} {t : Tracking w} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {hCpi : VerifyCpiHandler} {post : SvmState}
private theorem linked_wd_wrap (isBuf : Bool) (s1 : Snapshot t) (env : ModuleEnv w t) (hInv : w.Inv s1.chain)
    (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good) (bounds : AgaveTxBounds s1.chain metas sg ix)
    (hAuth : AuthenticCpi w hCpi) (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hPool0 : metas.head?.map TxAccMeta.key = some (if isBuf then t.bufPool else t.insPool))
    (hRetain : ∀ p, s1.chain.accts (if isBuf then t.bufPool else t.insPool) = some p →
      (byteArrayReadU64 ix 1).toNat < (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    LinkedPoolResult t s1 metas sg post :=
  let h := authentic_linked_withdraw_step isBuf s1 env hInv hDex hGood bounds hAuth hLen hOp hPool0 hRetain hDisp
  ⟨h.1, h.2.1, h.2.2.choose, h.2.2.choose_spec.1, h.2.2.choose_spec.2.1, h.2.2.choose_spec.2.2.1,
    h.2.2.choose_spec.2.2.2.1⟩
theorem authentic_linked_insDeposit_step (s1 : Snapshot t) (env : ModuleEnv w t) (hInv : w.Inv s1.chain)
    (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good) (bounds : AgaveTxBounds s1.chain metas sg ix)
    (hAuth : AuthenticCpi w hCpi) (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 1)
    (hPool0 : metas.head?.map TxAccMeta.key = some t.insPool)
    (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg) (hDisp : InsuranceModule.dispatch
      ACC_MEM_LO (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    LinkedPoolResult t s1 metas sg post :=
  authentic_linked_deposit_step false s1 env hInv hDex hGood bounds hAuth hLen hOp hPool0 hSign hDisp
theorem authentic_linked_bufDeposit_step (s1 : Snapshot t) (env : ModuleEnv w t) (hInv : w.Inv s1.chain)
    (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good) (bounds : AgaveTxBounds s1.chain metas sg ix)
    (hAuth : AuthenticCpi w hCpi) (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 1)
    (hPool0 : metas.head?.map TxAccMeta.key = some t.bufPool)
    (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg) (hDisp : InsuranceModule.dispatch
      ACC_MEM_LO (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    LinkedPoolResult t s1 metas sg post :=
  authentic_linked_deposit_step true s1 env hInv hDex hGood bounds hAuth hLen hOp hPool0 hSign hDisp
theorem authentic_linked_insWithdraw_step (s1 : Snapshot t) (env : ModuleEnv w t) (hInv : w.Inv s1.chain)
    (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good) (bounds : AgaveTxBounds s1.chain metas sg ix)
    (hAuth : AuthenticCpi w hCpi) (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hPool0 : metas.head?.map TxAccMeta.key = some t.insPool) (hRetain : ∀ p, s1.chain.accts t.insPool = some p →
      (byteArrayReadU64 ix 1).toNat < (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    LinkedPoolResult t s1 metas sg post :=
  linked_wd_wrap false s1 env hInv hDex hGood bounds hAuth hLen hOp hPool0 hRetain hDisp
theorem authentic_linked_bufWithdraw_step (s1 : Snapshot t) (env : ModuleEnv w t) (hInv : w.Inv s1.chain)
    (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good) (bounds : AgaveTxBounds s1.chain metas sg ix)
    (hAuth : AuthenticCpi w hCpi) (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hPool0 : metas.head?.map TxAccMeta.key = some t.bufPool) (hRetain : ∀ p, s1.chain.accts t.bufPool = some p →
      (byteArrayReadU64 ix 1).toNat < (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    LinkedPoolResult t s1 metas sg post :=
  linked_wd_wrap true s1 env hInv hDex hGood bounds hAuth hLen hOp hPool0 hRetain hDisp
end
end Percolator.Verify.AbstractAuthenticModuleExec
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticModuleExec."
