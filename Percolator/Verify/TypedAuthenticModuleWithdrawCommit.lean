import Percolator.Verify.TypedAuthenticModuleWdZero

/-!
End-to-end `.committed`-mode withdraw step (`authentic_linked_withdraw_step`) for compiled
`InsuranceModule.dispatch` on `serializeLinkedCoreTx` under `AuthenticCpi w hCpi`, deriving
`w.Inv c'`, `w.Frozen c c'`, post-`Snapshot t`, `Good`, and `PoolNavEdgeFacts` for BOTH `pay > 0`
(authentic SPL-transferring Core CPI) and `pay = 0` (zero-payout burn), with ZERO assumed
postconditions, readbacks, or unaffected-pool frames.
-/
namespace Percolator.Verify.TypedAuthenticModuleWithdrawCommit

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticModuleLayout Percolator.Verify.TypedAuthenticModuleWithdrawStage
open Percolator.Verify.TypedAuthenticModuleWithdrawFrame Percolator.Verify.AbstractAuthenticLinkedStage
open Percolator.Verify.AbstractAuthenticLinkedCpiPost Percolator.Verify.AbstractAuthenticLinkedMetaPres
open Percolator.Verify.TypedAuthenticModulePoolHelpers Percolator.Verify.TypedAuthenticModuleLinkedBundle
open Percolator.Verify.TypedAuthenticModuleSlotRead Percolator.Verify.TypedAuthenticModuleDepPost
open Percolator.Verify.TypedAuthenticModuleWdExtract Percolator.Verify.TypedAuthenticModuleWdPost
open Percolator.Verify.TypedAuthenticModuleWdZero Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedBufferNavAndBounty Percolator.Verify.TypedCorePoolNavComplete

theorem authentic_linked_withdraw_step {w : TypedWorld} {t : Tracking w} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (isBuf : Bool) (s1 : Snapshot t) (env : ModuleEnv w t)
    (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good)
    (bounds : AgaveTxBounds s1.chain metas sg ix) (hAuth : AuthenticCpi w hCpi)
    (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hPool0 : metas.head?.map TxAccMeta.key = some (if isBuf then t.bufPool else t.insPool))
    (hRetain : ∀ p, s1.chain.accts (if isBuf then t.bufPool else t.insPool) = some p →
      (byteArrayReadU64 ix 1).toNat < (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    let c' := commitTx s1.chain metas sg post
    w.Inv c' ∧ w.Frozen s1.chain c' ∧
    ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ WdPostFacts isBuf s1 s2 := by
  intro c'
  let c := s1.chain
  let s := serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi
  let poolKey := if isBuf then t.bufPool else t.insPool
  let otherKey := if isBuf then t.insPool else t.bufPool
  let kind0 : UInt8 := if isBuf then 1 else 0
  have hPb0 : PoolBound t c poolKey kind0 s1.nav.market
      (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) := by
    cases isBuf
    · exact s1.bound.insurancePool
    · exact s1.bound.bufferPool
  have hPbO : PoolBound t c otherKey (if isBuf then 0 else 1) s1.nav.market
      (if isBuf then s1.nav.insuranceShares else s1.nav.buffer.totalShares) := by
    cases isBuf
    · exact s1.bound.bufferPool
    · exact s1.bound.insurancePool
  have hRun := (dispatch_linked_op_run bounds hLen hOp hDisp).2 rfl
  unfold handleWithdraw at hRun
  obtain ⟨kind, uP, hPeek, hRunK⟩ := (bind_ok_iff ..).mp hRun
  have hUP : uP = s := peekPoolKind_ro hPeek
  subst hUP
  rw [handleWithdrawK_eq_stages] at hRunK
  obtain ⟨⟨a, bSh, curSh, totSh, delay, capLim, ins, pay, newTot⟩, pre, hPre, hRest1⟩ := (bind_ok_iff ..).mp hRunK
  obtain ⟨⟨⟩, written, hWr, hRest2⟩ := (bind_ok_iff ..).mp hRest1
  obtain ⟨⟨⟩, cpiEnd, hBr, hLogRun⟩ := (bind_ok_iff ..).mp hRest2
  rw [show c' = commitTx c metas sg cpiEnd from commitTx_eq_of_mem_eq c metas sg (log64_mem_eq hLogRun)]
  have hR120 : StackRoom s 120 := ⟨show 120 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  obtain ⟨hAdm, hRecSz0, hStPre, hFrPre⟩ := wdPreWrites_facts hR120 hPre
  obtain ⟨b, hNdB, ep0, ep1, ep2, ep3, ep4, ep5, ep6, ep7, ep8, ep9, epP⟩ := linked_deposit_bundle bounds hAdm
  have hLen10 : 10 ≤ metas.length := b.hLen
  have hSL : 10 ≤ (txAccSpecs c metas sg).length := (txAccSpecs_length c metas sg).symm ▸ hLen10
  have hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen10)).isDup = false := fun j => b.hNonDup j (hNdB j)
  have hK0 : (metas[0]'(by omega)).key = poolKey :=
    match metas, hLen10, hPool0 with | _ :: _, _, h => Option.some.inj h
  have hKindEq : kind = kind0 := (peekPoolKind_at_slot0 bounds (by omega) (hNd 0) hK0 hPb0 hPeek).2
  subst hKindEq
  have hv := serializeLinkedCoreTx_valid_input_of_bounds w.progId c metas sg ix t.moduleId hCpi bounds
  have hb (k : Nat) (hk : k < 10) := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le hk hSL) (hNd ⟨k, hk⟩)
  have hHdr (j : Fin 10) := linked_slot_header (coreId := w.progId) (modId := t.moduleId) (hCpi := hCpi)
    bounds (by omega) (hNd j)
  have ⟨p0, hp0, hP0Own, hP0Sz, _, _, hP0Mkt, _, hP0Sh⟩ := hPb0
  have hSz0 : InsPoolOff.size.toNat ≤ ((txAccSpecs c metas sg)[0]'(by omega)).dataLen.toNat := by
    have hbk := hb 0 (by decide)
    dsimp only at hbk
    have h := UInt64.le_iff_toNat_le.mp hAdm.poolSize
    rw [ep0] at h
    rw [← hbk.2.2.1]
    exact h
  have hSz1 : InsRecOff.size.toNat ≤ ((txAccSpecs c metas sg)[1]'(by omega)).dataLen.toNat := by
    have hbk := hb 1 (by decide)
    dsimp only at hbk
    rw [ep1] at hRecSz0
    exact Nat.le_of_eq (congrArg UInt64.toNat (hbk.2.2.1.symm.trans hRecSz0)).symm
  obtain ⟨hPoolSp0, hRecSp0, _, _, hSep0, _, _, _, hTotSp0, _⟩ :=
    ten_slot_dep_spans (coreId := w.progId) (modId := t.moduleId) (hCpi := hCpi) bounds hLen10 hNd hSz0 hSz1
  have hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size := ep0 ▸ hPoolSp0
  have hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size := ep1 ▸ hRecSp0
  have hSep : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size := ep0 ▸ ep1 ▸ hSep0
  have hMktKPre : (metas[4]'(by omega)).key = t.key := by
    have hEq := wdPreWrites_mkt_key_eq hAdm hPre
    rw [ep4, ep0] at hEq
    have hRdP := linked_slot_readPubkey (coreId := w.progId) (modId := t.moduleId) (hCpi := hCpi)
      (off := InsPoolOff.market) bounds (by omega) (hNd 0) (hK0.symm ▸ hp0) (by
        have h168 : InsPoolOff.size.toNat = 168 := rfl
        have h88 : InsPoolOff.market.toNat = 88 := rfl
        omega)
    exact (hHdr ⟨4, by decide⟩).1.symm.trans (hEq.trans (hRdP.trans hP0Mkt))
  have hSz4 : MktOff.size.toNat ≤ ((txAccSpecs c metas sg)[4]'(by omega)).dataLen.toNat := by
    have hbk := hb 4 (by decide)
    dsimp only at hbk
    have hOr4 : c.acctOrEmpty (metas[4]'(by omega)).key = s1.nav.market :=
      hMktKPre.symm ▸ acctOrEmpty_eq_of_lookup s1.bound.market
    have hLt : s1.nav.market.data.size < 2 ^ 64 := by
      have hI4 := (serializeTx_slot_info c metas sg ix t.moduleId bounds (by omega) (hNd ⟨4, by decide⟩)).2.1
      rw [hOr4] at hI4
      omega
    have hE := congrArg UInt64.toNat (hbk.2.2.1.symm.trans (hOr4 ▸ (hHdr ⟨4, by decide⟩).2.2.1))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hE
    rw [hE]
    exact Nat.le_of_eq s1.bound.live.2.1.symm
  obtain ⟨hMktOwnSp0, hCoreKSp0, hCashSp0⟩ :=
    ten_slot_wd_mkt_spans (coreId := w.progId) (modId := t.moduleId) (hCpi := hCpi) (kind := kind0)
      bounds hLen10 hNd hSz4
  obtain ⟨_, hRecOwnEq, hBShEq, hTotShEq, _, hBLeT, hNewTotEq, hPayLe, hPayPosFacts, hInsLeCash⟩ :=
    wdPreWrites_math_facts hR120 hPre (ep4 ▸ hMktOwnSp0) (ep9 ▸ hCoreKSp0) (ep4 ▸ hCashSp0)
  have hOwn0 : (c.acctOrEmpty (metas[0]'(by omega)).key).owner = t.moduleId :=
    (hK0.symm ▸ acctOrEmpty_eq_of_lookup hp0) ▸ hP0Own
  have hOwn1 : (c.acctOrEmpty (metas[1]'(by omega)).key).owner = t.moduleId := by
    rw [ep1, epP] at hRecOwnEq
    exact (hHdr ⟨1, by decide⟩).2.1.symm.trans (hRecOwnEq.trans (linked_progId_eq bounds))
  have hRecSz : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = InsRecOff.size.toNat := by
    rw [ep1] at hRecSz0
    have hEq := (hHdr ⟨1, by decide⟩).2.2.1.symm.trans hRecSz0
    have hLt : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size < 2 ^ 64 := by
      have hI1 := (serializeTx_slot_info c metas sg ix t.moduleId bounds (by omega) (hNd ⟨1, by decide⟩)).2.1
      dsimp only [c] at hI1 ⊢
      omega
    have hN := congrArg UInt64.toNat hEq
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hN
    exact hN
  have hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true :=
    (hHdr 0).2.2.2.2 (show s.readU8 (b.slotPtr 0 + accIsWritableOffset) ≠ 0 from ep0 ▸ hAdm.poolWritable)
  have hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true :=
    (hHdr 1).2.2.2.2 (show s.readU8 (b.slotPtr 1 + accIsWritableOffset) ≠ 0 from ep1 ▸ hAdm.receiptWritable)
  have hTotRd0 : totSh.toNat = (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) := by
    have hRd0 := linked_slot_readU64 (coreId := w.progId) (modId := t.moduleId) (hCpi := hCpi)
      (off := InsPoolOff.totalShares) bounds (by omega) (hNd ⟨0, by decide⟩) (hK0.symm ▸ hp0)
      (Nat.le_trans (by decide : InsPoolOff.totalShares.toNat + 8 ≤ InsPoolOff.size.toNat) hP0Sz)
    rw [hTotShEq, ep0]
    change (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
      InsPoolOff.totalShares)).toNat = _
    rw [hRd0]
    exact hP0Sh
  have hIxEq : a.ix = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8, UInt64.ofNat ix.size⟩ :=
    (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (SvmStep.ok.inj (hAdm.parsed.1.symm.trans hv.parseIxOnly_valid)).1).2).2).1
  have hIx9 : 9 ≤ ix.size := by
    have h9 := hIxEq ▸ hAdm.parsed.2.2.1
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := bounds.2.2
                                                  omega)] at h9
    exact h9
  have hBurnLt : bSh.toNat < (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) := by
    rw [hBShEq, hIxEq, linked_ix_readU64_at1 bounds hIx9, ← hP0Sh]
    exact hRetain p0 hp0
  have hNewTotNat : newTot.toNat =
      (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) - bSh.toNat := by
    rw [hNewTotEq, UInt64.toNat_sub_of_le _ _ hBLeT, hTotRd0]
  have hCashRd : (s.readU64 (a.market.dataPtr + poolCashOff kind0)).toNat =
      if isBuf then (acctMktBuffer s1.nav.market).toNat else (acctMktInsurance s1.nav.market).toNat := by
    have hRdC := linked_slot_readU64 (coreId := w.progId) (modId := t.moduleId) (hCpi := hCpi)
      (off := poolCashOff kind0) bounds (by omega) (hNd ⟨4, by decide⟩)
      (hMktKPre.symm ▸ s1.bound.market) (s1.bound.live.2.1.symm ▸ poolCashOff_fit kind0)
    rw [ep4]
    change (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) + poolCashOff kind0)).toNat = _
    rw [hRdC]
    cases isBuf
    · rfl
    · rfl
  have hPayBound : pay.toNat ≤ (bSh.toNat * (if isBuf then (acctMktBuffer s1.nav.market).toNat
      else (acctMktInsurance s1.nav.market).toNat)) /
      (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) := by
    rw [← hTotRd0, ← hCashRd]
    exact Nat.le_trans hPayLe (Nat.div_le_div_right (Nat.mul_le_mul_left _ hInsLeCash))
  obtain ⟨hWrSp, hWrFr⟩ := wdBurnWrites_frame hPoolSp hRecSp hWr
  obtain ⟨hTotWr, hPoolOnlyWr⟩ := wdBurnWrites_pool_only hPoolSp hRecSp hSep hWr
  have hPreM : MemStackOr s pre (fun _ => False) := fun x hx =>
    hFrPre.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt (Nat.le_refl _)) id)
  have hFrWr : MemStackOr s written (fun x =>
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0))
        ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1))
        ((txAccSpecs c metas sg)[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x) :=
    ((hPreM.weaken fun _ hf => False.elim hf).trans_same hWrFr).weaken fun x hx => hx.imp
      (fun h => ⟨(ep0 ▸ h).1, Nat.lt_of_lt_of_le (ep0 ▸ h).2 (Nat.add_le_add_left hSz0 _)⟩)
      (fun h => ⟨(ep1 ▸ h).1, Nat.lt_of_lt_of_le (ep1 ▸ h).2 (Nat.add_le_add_left hSz1 _)⟩)
  have hPoolOnlyW : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)) InsPoolOff.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + InsPoolOff.totalShares) 8 x →
      written.mem x = s.mem x := by
    intro x hxP hxNotT
    exact (hPoolOnlyWr x (ep0.symm ▸ hxP) (ep0.symm ▸ hxNotT)).trans (symFrame_mem_above hFrPre
      (by have hP1 : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)).toNat :=
            hPoolSp0.1
          unfold inSpan at hxP
          omega) (Nat.le_refl _))
  have hTotWr0 : written.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
      InsPoolOff.totalShares) = newTot := by
    rw [ep0] at hTotWr
    exact hTotWr.trans hNewTotEq.symm
  by_cases hPayPos : pay > 0
  · simp only [hPayPos, ↓reduceIte] at hBr
    obtain ⟨⟨accs7, bump⟩, cpiStart, hPrep, hCpiRun⟩ := (bind_ok_iff ..).mp hBr
    have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hWrHi : written.stackSp.toNat ≤ STACK_MEM_HI.toNat := hWrSp ▸ hStPre.2
    have hWrRoom : 56 ≤ written.stackSp.toNat := by
      have h1 := hStPre.1
      have hBig : 56 + 96 ≤ STACK_MEM_HI.toNat := by decide
      rw [hWrSp]
      omega
    obtain ⟨hPrepSt, hPrepFr, hTblA⟩ := wdCpiPrep_frame hWrRoom hWrHi hPrep
    rw [ep3, ep4, ep0, ep5, ep6, ep7, ep8] at hTblA
    have hFrCpi : MemStackOr s cpiStart (fun x =>
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0))
          ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1))
          ((txAccSpecs c metas sg)[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x) :=
      hFrWr.trans_same (hPrepFr.weaken fun _ hf => False.elim hf)
    have hMeta := (linkedMeta_wdPreWrites _ _ _ _ _ hPre).trans
      ((linkedMeta_wdBurnWrites _ _ _ _ _ _ _ _ _ hWr).trans (linkedMeta_wdCpiPrep _ _ _ _ hPrep))
    have hSp736 : 736 + 1 ≤ cpiStart.stackSp.toNat := by
      have h1 := hStPre.1
      have h2 := hPrepSt.1
      rw [hWrSp] at h2
      have hBig : 736 + 56 + 96 + 1 ≤ STACK_MEM_HI.toNat := by decide
      omega
    have hCpiRoom : StackRoom cpiStart 736 := ⟨by omega, Nat.le_trans hPrepSt.2 hWrHi⟩
    have hCpiNz : (736 : UInt64) < cpiStart.stackSp :=
      UInt64.lt_iff_toNat_lt.mpr (show 736 < cpiStart.stackSp.toNat by omega)
    obtain ⟨u, buf, call, hBufHi, hWire, hUCpi, hULk, hUAlloc, hOpU, hAmtU, hSys⟩ :=
      cpiWithdrawInsurance_extract_spec hv hSL (fun k => hNd k) hCpiRoom hCpiNz hTblA hCpiRun
    rw [ep9] at hWire
    rw [poolWithdrawOp_kind isBuf] at hOpU
    have hCoreKey : (metas[9]'(by omega)).key = w.progId := by
      have hMO := (hPayPosFacts (UInt64.lt_iff_toNat_lt.mp hPayPos)).1
      rw [ep4, ep9] at hMO
      have hOr4 : c.acctOrEmpty (metas[4]'(by omega)).key = s1.nav.market :=
        hMktKPre.symm ▸ acctOrEmpty_eq_of_lookup s1.bound.market
      exact (hHdr 9).1.symm.trans (hMO.symm.trans ((hHdr 4).2.1.trans (hOr4 ▸ s1.bound.live.1)))
    have hSig0 : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas
        [(metas[0]'(by omega)).key] := by
      rw [hK0]
      exact extSigner_pda env isBuf
    obtain ⟨hInv', hFrz', hK3, hK7, hOwn5, ⟨mPost, hmPost, hmPO, hmPS, hmPR⟩, ⟨_, _, _, hLe0, hLe1⟩, hOth⟩ :=
      core_pool_cpi7_commit true isBuf bounds hLen10 hNd hW0 hW1 (j2 := ⟨0, by decide⟩) (by decide)
        hCoreKey hFrCpi hCpiRoom.2 hBufHi hWire (hUCpi.trans (hMeta.1.trans hAuth)) (hULk.trans hMeta.2.1)
        (hUAlloc.trans hMeta.2.2.1) hMeta.2.2.2 hOpU hAmtU hSys hInv hOwn0 hOwn1 env.modNeCore env.modNeSpl
        (hMktKPre.symm ▸ s1.bound.market) hDex hSig0 env.dexSeedScope
    have hNe0 (j : Fin 10) (hj : 0 ≠ j.val) : poolKey ≠ (metas[j.val]'(by omega)).key :=
      hK0 ▸ txAccSpecs_nonDup_key_ne c metas sg (by omega) (by omega) hj (hNd 0) (hNd j)
    have hPoolOnly : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)) InsPoolOff.size x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + InsPoolOff.totalShares) 8 x →
        cpiStart.mem x = s.mem x := by
      intro x hxP hxNotT
      have hxA : STACK_MEM_HI.toNat ≤ x.toNat := by
        have hP1 : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)).toNat :=
          hPoolSp0.1
        unfold inSpan at hxP
        omega
      exact (hPrepFr x (fun hOr => hOr.elim (fun hLt => by omega) False.elim)).trans (hPoolOnlyW x hxP hxNotT)
    have hTotCpi0 : cpiStart.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
        InsPoolOff.totalShares) = newTot :=
      (memStackOr_readU64_outside hPrepFr hTotSp0.1 hTotSp0.2 fun _ _ => id).trans hTotWr0
    have hMktIdEq : byteArrayReadU64 mPost.data MktOff.marketId.toNat =
        byteArrayReadU64 s1.nav.market.data MktOff.marketId.toNat :=
      match isBuf, hmPR with | false, h => congrArg Market.marketId h | true, h => congrArg Market.marketId h
    have hNeOP : otherKey ≠ poolKey := by
      cases isBuf
      · exact t.distinct.symm
      · exact t.distinct
    obtain ⟨hPb0', hFr0'⟩ := pool_slot0_bound_and_frame bounds hLen10 hNd hW0 hW1 hK0 hFrCpi hPoolOnly hTotCpi0
      (hOth poolKey (hNe0 3 (by decide)) (hNe0 4 (by decide)) (hNe0 5 (by decide)) (hNe0 7 (by decide))) hPb0 hMktIdEq
    have hPbO' := other_pool_preserved_of_cpi bounds hLen10 hNd hFrCpi hInv env hK0 hRecSz hK3 hMktKPre hOwn5 hK7 hOth
      hPbO hNeOP s1.bound.market s1.bound.live hMktIdEq
    refine ⟨hInv', hFrz', wd_build_post isBuf s1 hGood hDex (hMktKPre ▸ hmPost) hmPO hmPS hmPR
      (by cases isBuf
          · exact hLe0 rfl rfl
          · exact (hLe1 rfl rfl).1) hBurnLt hNewTotNat hPayBound
      (by cases isBuf
          · exact hPb0'
          · exact hPbO')
      (by cases isBuf
          · exact hPbO'
          · exact hPb0')
      (fun hB => (hLe1 rfl hB).2.1) (fun hB => by
        subst hB
        exact hFr0')
      (fun hB => (hLe1 rfl hB).2.2)⟩
  · simp only [hPayPos, ↓reduceIte, Pure.pure, SolanaM.pure] at hBr
    cases hBr
    exact wd_zero_pay_step isBuf s1 env hInv hDex hGood bounds hLen10 hNd hW0 hW1 hK0 hMktKPre
      hOwn0 hOwn1 hRecSz hFrWr hPoolOnlyW hTotWr0 hBurnLt hNewTotNat

#print axioms authentic_linked_withdraw_step
end Percolator.Verify.TypedAuthenticModuleWithdrawCommit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleWithdrawCommit."
