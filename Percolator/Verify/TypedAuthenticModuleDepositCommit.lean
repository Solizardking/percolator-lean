import Percolator.Verify.TypedAuthenticModuleDepPost

/-!
End-to-end `.committed`-mode deposit step (`authentic_linked_deposit_step`) for compiled
`InsuranceModule.dispatch` on `serializeLinkedCoreTx` under `AuthenticCpi w hCpi`, deriving
`w.Inv c'`, `w.Frozen c c'`, post-`Snapshot t`, `Good`, and `PoolNavEdgeFacts` with ZERO assumed
postconditions, readbacks, or unaffected-pool frames.
-/
namespace Percolator.Verify.TypedAuthenticModuleDepositCommit

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticModuleLayout Percolator.Verify.TypedAuthenticModuleDepositStage
open Percolator.Verify.AbstractAuthenticLinkedStage Percolator.Verify.AbstractAuthenticLinkedCpiPost
open Percolator.Verify.AbstractAuthenticLinkedMetaPres Percolator.Verify.TypedAuthenticModulePoolHelpers
open Percolator.Verify.TypedAuthenticModuleLinkedBundle Percolator.Verify.TypedAuthenticModuleDepExtract
open Percolator.Verify.TypedAuthenticModuleSlotRead Percolator.Verify.TypedAuthenticModuleDepPost
open Percolator.Verify.TypedShareLedgerIns Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedCorePoolNavComplete

theorem authentic_linked_deposit_step {w : TypedWorld} {t : Tracking w} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (isBuf : Bool) (s1 : Snapshot t) (env : ModuleEnv w t)
    (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good)
    (bounds : AgaveTxBounds s1.chain metas sg ix) (hAuth : AuthenticCpi w hCpi)
    (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 1)
    (hPool0 : metas.head?.map TxAccMeta.key = some (if isBuf then t.bufPool else t.insPool))
    (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    let c' := commitTx s1.chain metas sg post
    w.Inv c' ∧ w.Frozen s1.chain c' ∧
    ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ PoolNavEdgeFacts t.cap s1.nav s2.nav := by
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
  have hRun := (dispatch_linked_op_run bounds hLen hOp hDisp).1 rfl
  unfold handleDeposit at hRun
  obtain ⟨kind, uP, hPeek, hRunK⟩ := (bind_ok_iff ..).mp hRun
  have hUP : uP = s := peekPoolKind_ro hPeek
  subst hUP
  rw [handleDepositK_eq_stages] at hRunK
  obtain ⟨⟨a, amount, minted, newTot, nav⟩, priced, hPre, hRest1⟩ := (bind_ok_iff ..).mp hRunK
  obtain ⟨⟨⟩, inited, hInit, hRest2⟩ := (bind_ok_iff ..).mp hRest1
  obtain ⟨accs7, cpiStart, hWr, hRest3⟩ := (bind_ok_iff ..).mp hRest2
  obtain ⟨⟨⟩, cpiEnd, hCpiRun, hLogRun⟩ := (bind_ok_iff ..).mp hRest3
  have hC'Eq : c' = commitTx c metas sg cpiEnd := commitTx_eq_of_mem_eq c metas sg (log64_mem_eq hLogRun)
  rw [hC'Eq]
  have hR16 : StackRoom s 16 := ⟨by
      change 16 ≤ STACK_MEM_HI.toNat
      decide, Nat.le_refl _⟩
  obtain ⟨hAdm, _, ⟨navSt, hNavFr, hRecSzNav⟩, hStPre, hFrPre⟩ := depPreInit_facts hR16 hPre
  obtain ⟨b, hNdB, ep0, ep1, ep2, ep3, ep4, ep5, ep6, ep7, ep8, ep9, epP⟩ := linked_deposit_bundle bounds hAdm
  have hLen10 : 10 ≤ metas.length := b.hLen
  have hSL : 10 ≤ (txAccSpecs c metas sg).length := (txAccSpecs_length c metas sg).symm ▸ hLen10
  have hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen10)).isDup = false := fun j => b.hNonDup j (hNdB j)
  have hK0 : (metas[0]'(by omega)).key = poolKey := by
    cases metas with
    | nil => simp at hLen10
    | cons m0 ms => exact Option.some.inj hPool0
  have hKindEq : kind = kind0 := (peekPoolKind_at_slot0 bounds (by omega) (hNd 0) hK0 hPb0 hPeek).2
  subst hKindEq
  have hv := serializeLinkedCoreTx_valid_input_of_bounds w.progId c metas sg ix t.moduleId hCpi bounds
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hb (k : Nat) (hk : k < 10) := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le hk hSL) (hNd ⟨k, hk⟩)
  have hHdr (j : Fin 10) := linked_slot_header (coreId := w.progId) (modId := t.moduleId) (hCpi := hCpi)
    bounds (by omega) (hNd j)
  have ⟨p0, hp0, hP0Own, hP0Sz, _, _, hP0Mkt, _, hP0Sh⟩ := hPb0
  have hShPos : 0 < (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) := by
    cases isBuf
    · exact hGood.2.2.1
    · exact hGood.2.2.2
  have hTotRd0 : s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) =
      byteArrayReadU64 p0.data InsPoolOff.totalShares.toNat := by
    rw [ep0]
    exact linked_slot_readU64 bounds (by omega) (hNd 0) (hK0.symm ▸ hp0) (by
      have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
      have h168 : InsPoolOff.size.toNat = 168 := rfl
      omega)
  have hSz0 : InsPoolOff.size.toNat ≤ ((txAccSpecs c metas sg)[0]'(by omega)).dataLen.toNat := by
    have hbk := hb 0 (by decide)
    dsimp only at hbk
    have h := UInt64.le_iff_toNat_le.mp hAdm.poolSize
    rw [ep0] at h
    rw [← hbk.2.2.1]
    exact h
  have hRecSz0 : s.readU64 (a.receipt + ABI.accDataLenOffset) = InsRecOff.size := by
    have hb1 := hb 1 (by decide)
    dsimp only at hb1
    rw [hb1.2.2.1] at hb1
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hEq1 : navSt.readU64 (a.receipt + ABI.accDataLenOffset) = s.readU64 (a.receipt + ABI.accDataLenOffset) := by
      rw [ep1]
      change navSt.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset) =
        s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset)
      have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1).toNat + 80 := u64_add_toNat_noWrap (by omega)
      refine readU64_eq_of_memEqRange (by omega) fun y hy => symFrame_mem_above hNavFr (by
        unfold inSpan at hy
        omega) (Nat.le_refl _)
    exact hEq1.symm.trans hRecSzNav
  have hSz1 : InsRecOff.size.toNat ≤ ((txAccSpecs c metas sg)[1]'(by omega)).dataLen.toNat := by
    have hbk := hb 1 (by decide)
    dsimp only at hbk
    rw [ep1] at hRecSz0
    exact Nat.le_of_eq (congrArg UInt64.toNat (hbk.2.2.1.symm.trans hRecSz0)).symm
  obtain ⟨hPoolSp0, hRecSp0, hPoolK0, hOwnK0, hSep0, hRecPK0, hRecOK0, hRecOwnSp0, hTotSp0, hProgSp0⟩ :=
    ten_slot_dep_spans (coreId := w.progId) (modId := t.moduleId) (hCpi := hCpi) bounds hLen10 hNd hSz0 hSz1
  have hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size := ep0 ▸ hPoolSp0
  have hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size := ep1 ▸ hRecSp0
  have hPoolK : SpanValid a.pool.keyPtr 32 := ep0 ▸ hPoolK0
  have hOwnK : SpanValid a.owner.keyPtr 32 := ep2 ▸ hOwnK0
  have hSep : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size := ep0 ▸ ep1 ▸ hSep0
  have hRecPK : spansDisjoint a.receipt.dataPtr InsRecOff.size a.pool.keyPtr 32 := ep1 ▸ ep0 ▸ hRecPK0
  have hRecOK : spansDisjoint a.receipt.dataPtr InsRecOff.size a.owner.keyPtr 32 := ep1 ▸ ep2 ▸ hRecOK0
  have hKind01 : kind0 = 0 ∨ kind0 = 1 := by
    cases isBuf
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨hMktKeyEq, hMktOwnEq, hRecOwnEq, hStAct, _, hNavPosU, _, hNav0, hNav1, hMintEq, hNewTotEq⟩ :=
    depPreInit_math_facts hR16 hKind01 hPre (ep0 ▸ hTotSp0) (ep1 ▸ hRecOwnSp0) (epP ▸ hProgSp0) (by
      rw [hTotRd0, hP0Sh]
      exact hShPos)
  have hK4 : (metas[4]'(by omega)).key = t.key := by
    rw [ep4, ep0] at hMktKeyEq
    have hRdP := linked_slot_readPubkey (coreId := w.progId) (modId := t.moduleId) (hCpi := hCpi)
      (off := InsPoolOff.market) bounds (by omega) (hNd 0) (hK0.symm ▸ hp0) (by
        have h88 : InsPoolOff.market.toNat = 88 := rfl
        have h168 : InsPoolOff.size.toNat = 168 := rfl
        omega)
    exact (hHdr ⟨4, by decide⟩).1.symm.trans (hMktKeyEq.trans (hRdP.trans hP0Mkt))
  have hCoreKey : (metas[9]'(by omega)).key = w.progId := by
    rw [ep4, ep9] at hMktOwnEq
    have hOr4 : c.acctOrEmpty (metas[4]'(by omega)).key = s1.nav.market :=
      hK4.symm ▸ acctOrEmpty_eq_of_lookup s1.bound.market
    exact (hHdr 9).1.symm.trans (hMktOwnEq.symm.trans ((hHdr 4).2.1.trans (hOr4 ▸ s1.bound.live.1)))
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
  have hSigCpi : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas [(metas[2]'(by omega)).key] :=
    extSigner_singleton hSign
      ((hHdr 2).2.2.2.1 (show s.readU8 (b.slotPtr 2 + accIsSignerOffset) ≠ 0 from ep2 ▸ hAdm.ownerSigner))
  have hPrRoom : 97 ≤ priced.stackSp.toNat := by
    have h1 := hStPre.1
    have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hBig : 97 + 16 ≤ STACK_MEM_HI.toNat := by decide
    omega
  have hPrHi : priced.stackSp.toNat ≤ STACK_MEM_HI.toNat := hStPre.2
  have hInitBody := SvmPeel.bind_loadU32_ok
    (show (loadU32 a.receipt.dataPtr InsRecOff.magic >>= _) priced = .ok () inited from hInit)
  obtain ⟨hWrFr, hWrStep, hTotCpi, _, _, _, _, _, _, _, _⟩ :=
    ins_deposit_init_writes_frame hPrRoom hPrHi hPoolSp hRecSp hSep hPoolK hOwnK hRecPK hRecOK hInitBody hWr
  have hInSp : inited.stackSp = priced.stackSp :=
    (ins_deposit_initialize_frame hPoolSp hRecSp hSep hPoolK hOwnK hRecPK hRecOK hInitBody).2.1
  have hTblA := depWrites_table (hInSp ▸ hPrRoom) (hInSp ▸ hPrHi) hWr
  rw [ep3, ep4, ep2, ep5, ep6, ep7, ep8] at hTblA
  have hPreM : MemStackOr s priced (fun _ => False) := fun x hx =>
    hFrPre.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt (Nat.le_refl _)) id)
  have hFr : MemStackOr s cpiStart (fun x =>
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0))
        ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1))
        ((txAccSpecs c metas sg)[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x) :=
    ((hPreM.weaken fun _ hf => False.elim hf).trans_same hWrFr).weaken fun x hx => hx.imp
      (fun h => ⟨(ep0 ▸ h).1, Nat.lt_of_lt_of_le (ep0 ▸ h).2 (Nat.add_le_add_left hSz0 _)⟩)
      (fun h => ⟨(ep1 ▸ h).1, Nat.lt_of_lt_of_le (ep1 ▸ h).2 (Nat.add_le_add_left hSz1 _)⟩)
  have hMeta := (linkedMeta_depPreInit _ _ _ _ _ hPre).trans
    ((linkedMeta_depInitReceipt _ _ _ _ _ _ hInit).trans (linkedMeta_depWrites _ _ _ _ _ _ hWr))
  have hCpiRoom : StackRoom cpiStart 560 := by
    have h1 := hStPre.1
    have h2 := hWrStep.1
    have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hBig : 560 + 96 + 16 + 1 ≤ STACK_MEM_HI.toNat := by decide
    exact ⟨by omega, Nat.le_trans hWrStep.2 hPrHi⟩
  have hCpiNz : (560 : UInt64) < cpiStart.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
    have h1 := hStPre.1
    have h2 := hWrStep.1
    have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have h560 : (560 : UInt64).toNat = 560 := rfl
    have hBig : 560 + 96 + 16 + 1 ≤ STACK_MEM_HI.toNat := by decide
    omega)
  obtain ⟨u, buf, call, hBufHi, hWire, hUCpi, hULk, hUAlloc, hOpU, hAmtU, hSys⟩ :=
    cpiDepositInsurance_extract_spec hv hSL (fun k => hNd k) hCpiRoom hCpiNz hTblA hCpiRun
  rw [ep9] at hWire
  rw [poolDepositOp_kind isBuf] at hOpU
  obtain ⟨hInv', hFrz', hK3, hK7, hOwn5, ⟨mPost, hmPost, hmPO, hmPS, hmPR⟩, ⟨_, hNW0, hNW1, _, _⟩, hOth⟩ :=
    core_pool_cpi7_commit false isBuf bounds hLen10 hNd hW0 hW1 (j2 := ⟨2, by decide⟩) (by decide)
      hCoreKey hFr hCpiRoom.2 hBufHi hWire (hUCpi.trans (hMeta.1.trans hAuth)) (hULk.trans hMeta.2.1)
      (hUAlloc.trans hMeta.2.2.1) hMeta.2.2.2 hOpU hAmtU hSys hInv hOwn0 hOwn1 env.modNeCore env.modNeSpl
      (hK4.symm ▸ s1.bound.market) hDex hSigCpi env.dexSeedScope
  have hNe0 (j : Fin 10) (hj : 0 ≠ j.val) : poolKey ≠ (metas[j.val]'(by omega)).key :=
    hK0 ▸ txAccSpecs_nonDup_key_ne c metas sg (by omega) (by omega) hj (hNd 0) (hNd j)
  have hPoolOnly : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)) InsPoolOff.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + InsPoolOff.totalShares) 8 x →
      cpiStart.mem x = s.mem x := by
    intro x hxP hxNotT
    have h1 := depInit_depWrites_pool_only hPrRoom hPrHi hPoolSp hRecSp hSep hPoolK hOwnK hRecPK hRecOK hInit hWr
      x (ep0.symm ▸ hxP) (ep0.symm ▸ hxNotT)
    have hxA : STACK_MEM_HI.toNat ≤ x.toNat := by
      have hP1 : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)).toNat :=
        hPoolSp0.1
      unfold inSpan at hxP
      omega
    exact h1.trans (symFrame_mem_above hFrPre hxA (Nat.le_refl _))
  have hMktIdEq : byteArrayReadU64 mPost.data MktOff.marketId.toNat =
      byteArrayReadU64 s1.nav.market.data MktOff.marketId.toNat := by
    have hId := congrArg Market.marketId hmPR
    cases isBuf
    · exact hId
    · exact hId
  have hTotCpi0 : cpiStart.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
      InsPoolOff.totalShares) = newTot := by
    rw [ep0] at hTotCpi
    exact hTotCpi
  have hPb0' := pool_slot0_bound_of_totalShares bounds hLen10 hNd hW0 hW1 hK0 hFr hPoolOnly hTotCpi0
    (hOth poolKey (hNe0 3 (by decide)) (hNe0 4 (by decide)) (hNe0 5 (by decide)) (hNe0 7 (by decide)))
    hPb0 hMktIdEq
  have hNeOP : otherKey ≠ poolKey := by
    cases isBuf
    · exact t.distinct.symm
    · exact t.distinct
  have hPbO' := other_pool_preserved_of_cpi bounds hLen10 hNd hFr hInv env hK0 hRecSz hK3 hK4 hOwn5 hK7 hOth
    hPbO hNeOP s1.bound.market s1.bound.live hMktIdEq
  have hRdMkt (off : UInt64) (hf : off.toNat + 8 ≤ MktOff.size.toNat) :
      s.readU64 (a.market.dataPtr + off) = byteArrayReadU64 s1.nav.market.data off.toNat := by
    rw [ep4]
    exact linked_slot_readU64 bounds (by omega) (hNd 4) (hK4.symm ▸ s1.bound.market)
      (by have := s1.bound.live.2.1
          omega)
  have hStatAct : acctMktStatus s1.nav.market = STATUS_ACTIVE := by
    rw [ep4] at hStAct
    have hRdSt := linked_slot_readU8 (coreId := w.progId) (modId := t.moduleId) (hCpi := hCpi)
      (off := MktOff.status) bounds (by omega) (hNd 4) (hK4.symm ▸ s1.bound.market) (by
        have := s1.bound.live.2.1
        have h4 : MktOff.status.toNat = 4 := rfl
        have h464 : MktOff.size.toNat = 464 := rfl
        omega)
    exact hRdSt.symm.trans hStAct
  have hNavEq : nav.toNat = if isBuf then (acctMktBuffer s1.nav.market).toNat
      else (acctMktInsurance s1.nav.market).toNat + (acctMktInsFronted s1.nav.market).toNat := by
    cases isBuf
    · exact (hNav0 rfl).trans (by
        rw [hRdMkt MktOff.insurance (by decide), hRdMkt MktOff.insFronted (by decide)]
        rfl)
    · exact (congrArg UInt64.toNat (hNav1 rfl)).trans (by
        rw [hRdMkt MktOff.buffer (by decide)]
        rfl)
  rw [hTotRd0, hP0Sh, hNavEq] at hMintEq
  rw [hTotRd0, hP0Sh] at hNewTotEq
  rw [hNavEq] at hNavPosU
  refine ⟨hInv', hFrz', dep_build_post isBuf s1 hGood hDex (hK4 ▸ hmPost) hmPO hmPS hmPR hStatAct
    (by cases isBuf
        · exact hNW0 rfl rfl
        · exact hNW1 rfl rfl) hNavPosU hMintEq hNewTotEq
    (by cases isBuf
        · exact hPb0'
        · exact hPbO')
    (by cases isBuf
        · exact hPbO'
        · exact hPb0')⟩

#print axioms authentic_linked_deposit_step
end Percolator.Verify.TypedAuthenticModuleDepositCommit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleDepositCommit."
