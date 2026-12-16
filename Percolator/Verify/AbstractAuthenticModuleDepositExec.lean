import Percolator.Verify.AbstractAuthenticModulePoolWorld

/-! End-to-end `.committed`-mode deposit step (`authentic_linked_deposit_step`) & `wd_zero_pay_commit`. -/
namespace Percolator.Verify.AbstractAuthenticModuleDepositExec
open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto Percolator
  Percolator.InsuranceModule Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractAuthenticCorePoolFrame
  Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractAuthenticModuleLayout
  Percolator.Verify.AbstractAuthenticModuleDepositStage Percolator.Verify.AbstractAuthenticLinkedStage
  Percolator.Verify.AbstractAuthenticLinkedCpiPost Percolator.Verify.AbstractAuthenticLinkedMidInv
  Percolator.Verify.AbstractAuthenticLinkedMetaPres Percolator.Verify.AbstractAuthenticModuleSlotRead
  Percolator.Verify.AbstractAuthenticModulePoolHelpers Percolator.Verify.AbstractAuthenticModuleDepExtract
  Percolator.Verify.AbstractAuthenticModulePoolNav Percolator.Verify.AbstractAuthenticModulePoolWorld
  Percolator.Verify.AbstractShareLedgerIns Percolator.Verify.AbstractCorePoolHistory
  Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.AbstractInsuranceSpecs
  Percolator.Verify.AbstractBufferNavAndBounty Percolator.Verify.AbstractCorePoolNav

theorem linked_pool_only_mem {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {s pre st : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSp0 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)) InsPoolOff.size)
    (hFrPre : SymExec.SymFrame (fun _ => False) s pre)
    (hOnly : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)) InsPoolOff.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + InsPoolOff.totalShares) 8 x →
      st.mem x = pre.mem x) (x : Ptr)
    (hxP : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)) InsPoolOff.size x)
    (hxNotT : ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
      InsPoolOff.totalShares) 8 x) : st.mem x = s.mem x :=
  (hOnly x hxP hxNotT).trans (symFrame_mem_above hFrPre (by
    have hP1 := hSp0.1
    rw [AccountView.dataPtr] at hP1 hxP
    unfold inSpan at hxP
    omega) hHi)

section
variable {w : TypedWorld} {t : Tracking w} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {hCpi : VerifyCpiHandler}

theorem authentic_linked_deposit_step {post : SvmState} (isBuf : Bool) (s1 : Snapshot t) (env : ModuleEnv w t)
    (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good)
    (bounds : AgaveTxBounds s1.chain metas sg ix) (hAuth : AuthenticCpi w hCpi) (hLen : 1 ≤ ix.size)
    (hOp : byteArrayRead ix 0 = 1)
    (hPool0 : metas.head?.map TxAccMeta.key = some (if isBuf then t.bufPool else t.insPool))
    (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg) (hDisp : InsuranceModule.dispatch
      ACC_MEM_LO (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    let c' := commitTx s1.chain metas sg post
    w.Inv c' ∧ w.Frozen s1.chain c' ∧ ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ PoolNavEdgeFacts t.cap s1.nav s2.nav := by
  intro c'
  have hRun := (dispatch_linked_op_run bounds hLen hOp hDisp).1 rfl
  unfold handleDeposit at hRun
  obtain ⟨kind, uP, hPeek, hRunK⟩ := (bind_ok_iff ..).mp hRun
  have hUP : uP = serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi := peekPoolKind_ro hPeek
  subst hUP
  rw [handleDepositK_eq_stages] at hRunK
  obtain ⟨⟨a, amount, minted, newTot, nav⟩, priced, hPre, hRest1⟩ := (bind_ok_iff ..).mp hRunK
  obtain ⟨⟨⟩, inited, hInit, hRest2⟩ := (bind_ok_iff ..).mp hRest1
  obtain ⟨accs7, cpiStart, hWr, hRest3⟩ := (bind_ok_iff ..).mp hRest2
  obtain ⟨⟨⟩, cpiEnd, hCpiRun, hLogRun⟩ := (bind_ok_iff ..).mp hRest3
  rw [show c' = commitTx s1.chain metas sg cpiEnd from commitTx_eq_of_mem_eq s1.chain metas sg (log64_mem_eq hLogRun)]
  have hR673 : StackRoom (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) 673 :=
    ⟨show 673 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  have hR16 : StackRoom (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) 16 :=
    ⟨Nat.le_trans (by decide : 16 ≤ 673) hR673.1, hR673.2⟩
  obtain ⟨hAdm, _, hStPre, hFrPre, hMK, hMO, hStAct, _, navSt, hFr1, hRecSzNav, hRecOwnNav, _, _⟩ :=
    depPreInit_core hR16 hPre
  have hS := linked_adm_mkt_setup isBuf s1 bounds hPool0 hPeek hAdm ⟨navSt, hFr1, hRecSzNav, hRecOwnNav⟩ hMK
  have hLen10 := hS.hLen10
  have hSL := hS.hSL
  obtain ⟨ep0, ep1, ep2, ep3, ep4, ep5, ep6, ep7, ep8, ep9, _⟩ := hS.ep
  obtain ⟨hSz0, hSz1, _, hSp0, hSp1, hTotSp, hSepPR⟩ := hS.spans
  dsimp only at ep0 ep1 ep2 ep3 ep4 ep5 ep6 ep7 ep8 ep9 hSp0 hSp1 hTotSp hSepPR
  have hC : ABI.accDataOffset.toNat = 88 ∧ InsRecOff.size.toNat = 136 ∧
      560 + 96 + 16 + 1 ≤ STACK_MEM_HI.toNat ∧ 97 + 16 ≤ STACK_MEM_HI.toNat := by decide
  have hSlotV (k : Nat) (hk : k < 10) (off w0 : UInt64)
      (hf : off.toNat + w0.toNat ≤ 88 + ((txAccSpecs s1.chain metas sg)[k]'(by omega)).dataLen.toNat) :=
    slot_subspan_valid (k := k) bounds (by omega) (hS.hNd ⟨k, hk⟩) (off := off) (w0 := w0) hf
  have hDisjK (j : Nat) (hj : j < 10) (hne : 1 ≠ j) :=
    slot_subspans_disj (i := 1) (j := j) bounds (by omega) (by omega) hne (hS.hNd 1) (hS.hNd ⟨j, hj⟩)
      (oi := ABI.accDataOffset) (wi := InsRecOff.size) (oj := ABI.accKeyOffset) (wj := 32)
      (by omega) (Nat.le_trans (by decide) (Nat.le_add_right 88 _))
  have hPoolK := hSlotV 0 (by decide) ABI.accKeyOffset 32 (Nat.le_trans (by decide) (Nat.le_add_right 88 _))
  have hOwnK := hSlotV 2 (by decide) ABI.accKeyOffset 32 (Nat.le_trans (by decide) (Nat.le_add_right 88 _))
  obtain ⟨_, _, _, hP0Sh, hTotRd0⟩ := hS.hTot0
  have hTotPos : 0 < ((serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi).readU64
      (a.pool.dataPtr + InsPoolOff.totalShares)).toNat := by
    rw [hTotRd0, hP0Sh]
    exact match isBuf with | false => hGood.2.2.1 | true => hGood.2.2.2
  have hTotSp' : STACK_MEM_HI.toNat ≤ (a.pool.dataPtr + InsPoolOff.totalShares).toNat ∧
      (a.pool.dataPtr + InsPoolOff.totalShares).toNat + 8 ≤ 2 ^ 64 := by
    rw [ep0, AccountView.dataPtr, u64_add_assoc]
    exact ⟨hTotSp.1, Nat.le_of_lt hTotSp.2⟩
  obtain ⟨hNavPosU, hNav0, hNav1, hMintEq, hNewTotEq⟩ := depPreInit_math_facts (kind := if isBuf then 1 else 0) hR16
    (match isBuf with | false => Or.inl rfl | true => Or.inr rfl) (hS.kindEq ▸ hPre) hTotSp' hTotPos
  have hHdr (j : Fin 10) :=
    linked_slot_header (coreId := w.progId) (modId := t.moduleId) (hCpi := hCpi) bounds (by omega) (hS.hNd j)
  have hCoreKey : (metas[9]'(by omega)).key = w.progId := (hHdr 9).1.symm.trans ((ep4 ▸ ep9 ▸ hMO).symm.trans
    ((hHdr 4).2.1.trans ((hS.hK4.symm ▸ acctOrEmpty_eq_of_lookup s1.bound.market) ▸ s1.bound.live.1)))
  have hSigCpi : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas [(metas[2]'(by omega)).key] :=
    extSigner_singleton hSign ((hHdr ⟨2, by decide⟩).2.2.2.1 (ep2 ▸ hAdm.ownerSigner))
  have hPrRoom : 97 ≤ priced.stackSp.toNat := Nat.le_trans (by decide : 97 ≤ 673 - 16)
    (Nat.le_trans (Nat.le_sub_of_add_le hR673.1) hStPre.1)
  have hInitBody := SvmPeel.bind_loadU32_ok
    (show (loadU32 a.receipt.dataPtr InsRecOff.magic >>= _) priced = .ok () inited from hInit)
  have hSepRP := hDisjK 0 (by decide) (by decide)
  have hSepRO := hDisjK 2 (by decide) (by decide)
  obtain ⟨hWrFr, hWrStep, hTotCpi, _, _, _, _, _, _, _, _⟩ :=
    ins_deposit_init_writes_frame hPrRoom hStPre.2 (ep0 ▸ hSp0) (ep1 ▸ hSp1) (ep0 ▸ ep1 ▸ hSepPR)
      (ep0 ▸ hPoolK) (ep2 ▸ hOwnK) (ep1 ▸ ep0 ▸ hSepRP) (ep1 ▸ ep2 ▸ hSepRO) hInitBody hWr
  have hInSp : inited.stackSp = priced.stackSp := (ins_deposit_initialize_frame (ep0 ▸ hSp0) (ep1 ▸ hSp1)
    (ep0 ▸ ep1 ▸ hSepPR) (ep0 ▸ hPoolK) (ep2 ▸ hOwnK) (ep1 ▸ ep0 ▸ hSepRP) (ep1 ▸ ep2 ▸ hSepRO) hInitBody).2.1
  have hTblA := depWrites_table (hInSp ▸ hPrRoom) (hInSp ▸ hStPre.2) hWr
  rw [ep3, ep4, ep2, ep5, ep6, ep7, ep8] at hTblA
  have hFr := fr_slot01_lift (Nat.le_refl _) hLen10 hSz0 hSz1 ep0 ep1 hFrPre hWrFr
  have hMeta := (linkedMeta_depPreInit kind ACC_MEM_LO _ _ _ hPre).trans
    ((linkedMeta_depInitReceipt _ _ _ _ _ _ hInit).trans (linkedMeta_depWrites _ _ _ _ _ _ hWr))
  have hCpiRoom : StackRoom cpiStart 560 ∧ (560 : UInt64) < cpiStart.stackSp := by
    have _ := hStPre.1
    have _ := hWrStep.1
    have _ := hR673.1
    exact ⟨⟨by omega, Nat.le_trans hWrStep.2 hStPre.2⟩, UInt64.lt_iff_toNat_lt.mpr (by
      rw [show (560 : UInt64).toNat = 560 from rfl]
      omega)⟩
  obtain ⟨u, buf, call, hBufHi, hWire, hUCpi, hULk, hUAlloc, hOpU, hAmtU, hSys⟩ :=
    cpiDepositInsurance_extract_spec (serializeLinkedCoreTx_valid_input_of_bounds w.progId s1.chain metas sg ix
      t.moduleId hCpi bounds) hS.hSL hS.hNd hCpiRoom.1 hCpiRoom.2 hTblA hCpiRun
  rw [ep9] at hWire
  have hOpK := poolOp_kind false isBuf
  simp only [Bool.false_eq_true, ↓reduceIte] at hOpK
  rw [hS.kindEq, hOpK] at hOpU
  have hPoolOnly := linked_pool_only_mem (Nat.le_refl _) hSp0 hFrPre (fun x hxP hxNotT =>
    depInit_depWrites_pool_only hPrRoom hStPre.2 (ep0 ▸ hSp0) (ep1 ▸ hSp1) (ep0 ▸ ep1 ▸ hSepPR)
      (ep0 ▸ hPoolK) (ep2 ▸ hOwnK) (ep1 ▸ ep0 ▸ hSepRP) (ep1 ▸ ep2 ▸ hSepRO)
      hInit hWr x (ep0.symm ▸ hxP) (ep0.symm ▸ hxNotT))
  have hRdMkt (off : UInt64) (hf : off.toNat + 8 ≤ MktOff.size.toNat) :
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi).readU64 (a.market.dataPtr + off) =
        byteArrayReadU64 s1.nav.market.data off.toNat :=
    ep4 ▸ linked_slot_readU64 (k := 4) bounds (by omega) (hS.hNd ⟨4, by decide⟩)
      (hS.hK4.symm ▸ s1.bound.market) (s1.bound.live.2.1.symm ▸ hf)
  have hStatAct : acctMktStatus s1.nav.market = STATUS_ACTIVE := by
    have hRd8 := ChainLiveness.serializeTx_slot_readU8_at s1.chain metas sg ix t.moduleId bounds (by omega)
      (hS.hNd ⟨4, by decide⟩) (hS.hK4.symm ▸ s1.bound.market) MktOff.status
      (s1.bound.live.2.1 ▸ (by decide : MktOff.status.toNat < MktOff.size.toNat))
    have hU8 (q : Ptr) : (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi).readU8 q =
        (serializeTx s1.chain metas sg ix t.moduleId).readU8 q := rfl
    exact ((hU8 _).trans hRd8).symm.trans (ep4 ▸ hStAct)
  have hNavEq : nav.toNat = if isBuf then (acctMktBuffer s1.nav.market).toNat
      else (acctMktInsurance s1.nav.market).toNat + (acctMktInsFronted s1.nav.market).toNat := by
    cases isBuf
    · refine (hNav0 rfl).trans ?_
      rw [hRdMkt MktOff.insurance (by decide), hRdMkt MktOff.insFronted (by decide)]
      rfl
    · refine (congrArg UInt64.toNat (hNav1 rfl)).trans ?_
      rw [hRdMkt MktOff.buffer (by decide)]
      rfl
  rw [hTotRd0, hP0Sh, hNavEq] at hMintEq
  rw [hNavEq] at hNavPosU
  rw [hTotRd0, hP0Sh] at hNewTotEq
  exact authentic_pool_cpi7_exec (j2 := ⟨2, by decide⟩) (by decide) false isBuf s1 env hInv hDex hGood
    ⟨bounds, hLen10, hS.hNd, hS.hW0, hS.hW1, hS.hK0, hFr, hPoolOnly, ep0 ▸ hTotCpi⟩
    hS.hK4 hS.hOwn0 hS.hOwn1 hS.hRecSz hCoreKey hS.hPbO hCpiRoom.1.2 hBufHi hWire (hUCpi.trans (hMeta.1.trans hAuth))
    (hULk.trans hMeta.2.1) (hUAlloc.trans hMeta.2.2.1) hMeta.2.2.2 hOpU hAmtU hSys hSigCpi
    (fun _ => ⟨hStatAct, hNavPosU, hMintEq, hNewTotEq⟩) (fun h => Bool.noConfusion h)

theorem wd_zero_pay_commit {written : SvmState} {bSh newTot : UInt64} (isBuf : Bool) (s1 : Snapshot t)
    (env : ModuleEnv w t) (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey)
    (hGood : s1.nav.Good) (ctx : LinkedPoolFrame s1 isBuf metas sg ix hCpi written newTot)
    (hK4 : (metas[4]'(Nat.lt_of_lt_of_le (by decide) ctx.hLen10)).key = t.key)
    (hOwn0 : (s1.chain.acctOrEmpty (metas[0]'(Nat.lt_of_lt_of_le (by decide) ctx.hLen10)).key).owner = t.moduleId)
    (hOwn1 : (s1.chain.acctOrEmpty (metas[1]'(Nat.lt_of_lt_of_le (by decide) ctx.hLen10)).key).owner = t.moduleId)
    (hRecSz : (s1.chain.acctOrEmpty (metas[1]'(Nat.lt_of_lt_of_le (by decide) ctx.hLen10)).key).data.size =
      InsRecOff.size.toNat)
    (hPbO : PoolBound t s1.chain (if isBuf then t.insPool else t.bufPool) (if isBuf then 0 else 1) s1.nav.market
      (if isBuf then s1.nav.insuranceShares else s1.nav.buffer.totalShares))
    (hBurnLt : bSh.toNat < if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares)
    (hNewTotNat : newTot.toNat = (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) - bSh.toNat) :
    let c' := commitTx s1.chain metas sg written
    w.Inv c' ∧ w.Frozen s1.chain c' ∧ ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ WdPostFacts isBuf s1 s2 := by
  have hLen10 := ctx.hLen10
  obtain ⟨hInv', hFrz'⟩ :=
    cMid_preserves_inv ctx.bounds hLen10 ctx.hNd ctx.hW0 ctx.hW1 ctx.hFr hInv hOwn0 hOwn1 env.modNeCore env.modNeSpl
  have hNe4 (j : Fin 10) (hj : 4 ≠ j.val) : t.key ≠ (metas[j.val]'(by omega)).key :=
    hK4 ▸ txAccSpecs_nonDup_key_ne s1.chain metas sg (by omega) (by omega) hj (ctx.hNd 4) (ctx.hNd j)
  obtain ⟨mPost, hmPost, hmPO, hmPD, _⟩ :=
    (cMid_accts_other ctx.bounds ctx.hLen10 ctx.hNd ctx.hFr (hNe4 0 (by decide)) (hNe4 1 (by decide))).1
      s1.nav.market s1.bound.market
  have hMktEq : mktOf mPost =
      if isBuf then { mktOf s1.nav.market with buffer := (mktOf s1.nav.market).buffer - 0 }
      else { mktOf s1.nav.market with insurance := (mktOf s1.nav.market).insurance - 0 } := by
    have hEqM : mktOf mPost = mktOf s1.nav.market := by
      unfold mktOf
      rw [hmPD]
    rw [hEqM]
    cases isBuf
    all_goals simp only [Bool.false_eq_true, ↓reduceIte, UInt64.sub_zero]
  have hNeO1 : (if isBuf then t.insPool else t.bufPool) ≠ (metas[1]'(by omega)).key := fun hEq => by
    obtain ⟨pOth, hpOth, _, _⟩ := hPbO
    rw [← hEq, acctOrEmpty_eq_of_lookup hpOth] at hRecSz
    have hC : InsPoolOff.size.toNat = 168 ∧ InsRecOff.size.toNat = 136 := by decide
    omega
  have hPbO' := unaffected_pool_bound hPbO (fun p hp => by
    obtain ⟨p', hp', hO', hD', _⟩ := (cMid_accts_other ctx.bounds ctx.hLen10 ctx.hNd ctx.hFr
      (ctx.hK0.symm ▸ (match isBuf with | false => t.distinct.symm | true => t.distinct)) hNeO1).1 p hp
    exact ⟨p', hp', hO', hD'⟩) (by rw [hmPD])
  obtain ⟨_, vL, hdL, hdI, _, _, hvL, hvI, _, _, _, _, _, _⟩ := hInv
  have hNeSlot {k : Pubkey} {aK : ChainAcct} (hk : s1.chain.accts k = some aK)
      (hNe : aK.owner ≠ t.moduleId) {j : Nat} (hj : j < 2)
      (hO : (s1.chain.acctOrEmpty (metas[j]'(by omega)).key).owner = t.moduleId) : k ≠ (metas[j]'(by omega)).key :=
    fun h => hNe ((congrArg ChainAcct.owner (h ▸ acctOrEmpty_eq_of_lookup hk)).symm.trans hO)
  refine ⟨hInv', hFrz', authentic_pool_commit_refine (delta := 0) true isBuf s1 hGood hDex ctx rfl hPbO' hmPost
    ⟨hmPO, congrArg ByteArray.size hmPD, by
      simp only [↓reduceIte]
      refine ⟨?_, hBurnLt, hNewTotNat, Nat.zero_le _⟩
      cases isBuf
      all_goals exact ⟨hMktEq, UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)⟩⟩
    (fun _ _ d1 d2 hD1 hD2 => by
      obtain ⟨dm, hdm, _, hdmD, _⟩ := (cMid_accts_other ctx.bounds ctx.hLen10 ctx.hNd ctx.hFr
        (hNeSlot hdL (fun h => env.modNeCore (h.symm.trans hdI.1)) (by decide) hOwn0)
        (hNeSlot hdL (fun h => env.modNeCore (h.symm.trans hdI.1)) (by decide) hOwn1)).1 d1 hD1
      rw [Option.some.inj (hD2.symm.trans hdm)]
      unfold dexOf
      rw [hdmD]
      simp only [UInt64.sub_zero])
    (fun _ _ v1 v2 hV1 hV2 _ => by
      obtain ⟨vm, hvm, _, hvmD, _⟩ := (cMid_accts_other ctx.bounds ctx.hLen10 ctx.hNd ctx.hFr
        (hNeSlot hvL (fun h => env.modNeSpl (h.symm.trans hvI.1)) (by decide) hOwn0)
        (hNeSlot hvL (fun h => env.modNeSpl (h.symm.trans hvI.1)) (by decide) hOwn1)).1 v1 hV1
      rw [Option.some.inj (hV2.symm.trans hvm), hvmD])⟩
end
end Percolator.Verify.AbstractAuthenticModuleDepositExec
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticModuleDepositExec."
