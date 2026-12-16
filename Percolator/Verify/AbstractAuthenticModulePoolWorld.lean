import Percolator.Verify.AbstractAuthenticModulePoolNav

/-!
Tier-1 concrete bridge (`authentic_pool_commit_refine`, `authentic_pool_cpi7_exec`) & shared 10-slot
setup (`LinkedAdmSetup`, `linked_adm_mkt_setup`) for `.committed`-mode `InsuranceModule.dispatch`.
-/
namespace Percolator.Verify.AbstractAuthenticModulePoolWorld
open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto
  LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
  Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
  Percolator.Verify.AbstractAuthenticModuleLayout Percolator.Verify.AbstractAuthenticModuleSlotRead
  Percolator.Verify.AbstractAuthenticModulePoolHelpers Percolator.Verify.AbstractAuthenticModulePoolNav
  Percolator.Verify.AbstractAuthenticLinkedCpiPost Percolator.Verify.AbstractCorePoolHistory
  Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.AbstractInsuranceSpecs
  Percolator.Verify.AbstractShareLedgerIns
  Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.AbstractBufferNavAndBounty
  Percolator.Verify.AbstractCorePoolNav

section
variable {w : TypedWorld} {t : Tracking w} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {hCpi : VerifyCpiHandler}
theorem authentic_pool_commit_refine {cpiStart : SvmState} {c' : Chain} {mPost : ChainAcct}
    {delta minted newTot : UInt64} (isWithdraw isBuf : Bool) (s1 : Snapshot t) (hGood : s1.nav.Good)
    (hDex : (mktOf s1.nav.market).dex = w.dexKey) (ctx : LinkedPoolFrame s1 isBuf metas sg ix hCpi cpiStart newTot)
    (hEq0 : c'.accts (if isBuf then t.bufPool else t.insPool) =
      (commitTx s1.chain metas sg cpiStart).accts (if isBuf then t.bufPool else t.insPool))
    (hOtherPb : PoolBound t c' (if isBuf then t.insPool else t.bufPool) (if isBuf then 0 else 1) mPost
      (if isBuf then s1.nav.insuranceShares else s1.nav.buffer.totalShares))
    (hMktPost : c'.accts t.key = some mPost)
    (hStep : AbstractPoolStep isWithdraw isBuf delta minted newTot s1.nav.market mPost s1.nav)
    (hBufDex : isWithdraw = true → isBuf = true → ∀ d1 d2, s1.chain.accts w.dexKey = some d1 →
      c'.accts w.dexKey = some d2 → dexOf d2 = { dexOf d1 with
        totalBuffer := (dexOf d1).totalBuffer - delta, vaultBalance := (dexOf d1).vaultBalance - delta })
    (hVltNn : isWithdraw = true → isBuf = true → ∀ v1 v2, s1.chain.accts w.vaultKey = some v1 →
      c'.accts w.vaultKey = some v2 → v2.data.size = 165 →
      byteArrayReadU32 v2.data 109 = byteArrayReadU32 v1.data 109) :
    ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧ s2.nav.Good ∧
      (if isWithdraw then WdPostFacts isBuf s1 s2 else PoolNavEdgeFacts t.cap s1.nav s2.nav) := by
  have hMktIdEq : byteArrayReadU64 mPost.data MktOff.marketId.toNat =
      byteArrayReadU64 s1.nav.market.data MktOff.marketId.toNat := by
    cases isWithdraw
    all_goals cases isBuf
    all_goals simp only [AbstractPoolStep, Bool.false_eq_true, ↓reduceIte] at hStep
    all_goals exact congrArg Market.marketId hStep.2.2.1.1
  have hPb0 : PoolBound t s1.chain (if isBuf then t.bufPool else t.insPool) (if isBuf then 1 else 0)
      s1.nav.market (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) :=
    match isBuf with | false => s1.bound.insurancePool | true => s1.bound.bufferPool
  obtain ⟨hPb0', hFr0'⟩ := pool_slot0_bound_and_frame ctx.bounds ctx.hLen10 ctx.hNd ctx.hW0 ctx.hW1
    ctx.hK0 ctx.hFr ctx.hPoolOnly ctx.hTotCpi0 hEq0 hPb0 hMktIdEq
  refine abstractPoolStep_preserves_nav isWithdraw isBuf s1 hGood hDex hMktPost hStep
    (match isBuf with | false => hPb0' | true => hOtherPb)
    (match isBuf with | false => hOtherPb | true => hPb0') hBufDex (fun _ hB => by
      simp only [hB, ↓reduceIte] at hFr0'
      exact hFr0') hVltNn
theorem authentic_pool_cpi7_exec {cpiStart cpiEnd u : SvmState} {buf : Ptr} {call : CpiCallArgs}
    {delta minted newTot : UInt64} {j2 : Fin 10}
    (hJ2 : j2.val ≠ 3 ∧ j2.val ≠ 4 ∧ j2.val ≠ 5 ∧ j2.val ≠ 6 ∧ j2.val ≠ 7 ∧ j2.val ≠ 8)
    (isWithdraw isBuf : Bool) (s1 : Snapshot t) (env : ModuleEnv w t) (hInv : w.Inv s1.chain)
    (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good)
    (ctx : LinkedPoolFrame s1 isBuf metas sg ix hCpi cpiStart newTot)
    (hK4 : (metas[4]'(Nat.lt_of_lt_of_le (by decide) ctx.hLen10)).key = t.key)
    (hOwn0 : (s1.chain.acctOrEmpty (metas[0]'(Nat.lt_of_lt_of_le (by decide) ctx.hLen10)).key).owner = t.moduleId)
    (hOwn1 : (s1.chain.acctOrEmpty (metas[1]'(Nat.lt_of_lt_of_le (by decide) ctx.hLen10)).key).owner = t.moduleId)
    (hRecSz : (s1.chain.acctOrEmpty (metas[1]'(Nat.lt_of_lt_of_le (by decide) ctx.hLen10)).key).data.size =
      InsRecOff.size.toNat)
    (hCoreKey : (metas[9]'(Nat.lt_of_lt_of_le (by decide) ctx.hLen10)).key = w.progId)
    (hPbO : PoolBound t s1.chain (if isBuf then t.insPool else t.bufPool) (if isBuf then 0 else 1)
      s1.nav.market (if isBuf then s1.nav.insuranceShares else s1.nav.buffer.totalShares))
    (hCpiHi : cpiStart.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hBufHi : buf.toNat + 560 ≤ STACK_MEM_HI.toNat)
    (hWire : let specs := txAccSpecs s1.chain metas sg
      CpiInvokeSpec cpiStart u call (accPtr ACC_MEM_LO specs 9) ⟨buf + 544, 9⟩
        [(accPtr ACC_MEM_LO specs 3, 1, 0), (accPtr ACC_MEM_LO specs 4, 1, 0), (accPtr ACC_MEM_LO specs j2.val, 0, 1),
         (accPtr ACC_MEM_LO specs 5, 1, 0), (accPtr ACC_MEM_LO specs 6, 0, 0), (accPtr ACC_MEM_LO specs 7, 1, 0),
         (accPtr ACC_MEM_LO specs 8, 0, 0)]
        [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2.val,
         accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7, accPtr ACC_MEM_LO specs 8])
    (hUCpi : u.cpiHandler = calleeLinkedProgramCpiHandler w.progId Core.dispatch defaultCpiHandler)
    (hULk : u.linkedCalleeProgs = [pubkeyToBytes w.progId]) (hUAlloc : u.txDataAllocated = 0)
    (hPriv : cpiStart.callerSlotPrivileges =
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi).callerSlotPrivileges)
    (hOpU : u.mem (call.inv u).dataPtr =
      if isWithdraw then (if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance)
      else (if isBuf then IxOp.depositBuffer else IxOp.depositInsurance))
    (hAmtU : memReadU64 u.mem ((call.inv u).dataPtr + 1) = delta)
    (hSys : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok 0 cpiEnd)
    (hSigCpi : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas
      [(metas[j2.val]'(Nat.lt_of_lt_of_le j2.isLt ctx.hLen10)).key])
    (hStepTail : isWithdraw = false → acctMktStatus s1.nav.market = STATUS_ACTIVE ∧
      0 < (if isBuf then (acctMktBuffer s1.nav.market).toNat
           else (acctMktInsurance s1.nav.market).toNat + (acctMktInsFronted s1.nav.market).toNat) ∧
      minted.toNat = (delta.toNat * (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares)) /
        (if isBuf then (acctMktBuffer s1.nav.market).toNat
         else (acctMktInsurance s1.nav.market).toNat + (acctMktInsFronted s1.nav.market).toNat) ∧
      newTot.toNat = (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) + minted.toNat)
    (hWdTail : isWithdraw = true →
      minted.toNat < (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) ∧
      newTot.toNat = (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) - minted.toNat ∧
      delta.toNat ≤ (minted.toNat *
        (if isBuf then (acctMktBuffer s1.nav.market).toNat else (acctMktInsurance s1.nav.market).toNat)) /
        (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares)) :
    let c' := commitTx s1.chain metas sg cpiEnd
    w.Inv c' ∧ w.Frozen s1.chain c' ∧ ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ (if isWithdraw then WdPostFacts isBuf s1 s2 else PoolNavEdgeFacts t.cap s1.nav s2.nav) := by
  obtain ⟨hInv', hFrz', hK3, hK7, hOwn5, ⟨mPost, hmPost, hmPO, hmPS, hmPR⟩, ⟨_, hNW0, hNW1, hLe0, hLe1⟩, hOth⟩ :=
    core_pool_cpi7_commit isWithdraw isBuf ctx.bounds ctx.hLen10 ctx.hNd ctx.hW0 ctx.hW1 hJ2 hCoreKey ctx.hFr
      hCpiHi hBufHi hWire hUCpi hULk hUAlloc hPriv hOpU hAmtU hSys hInv hOwn0 hOwn1 env.modNeCore env.modNeSpl
      (hK4.symm ▸ s1.bound.market) hDex hSigCpi env.dexSeedScope
  have hNe0 (j : Fin 10) (hj : 0 ≠ j.val) : (if isBuf then t.bufPool else t.insPool) ≠
      (metas[j.val]'(Nat.lt_of_lt_of_le j.isLt ctx.hLen10)).key :=
    ctx.hK0 ▸ txAccSpecs_nonDup_key_ne s1.chain metas sg (Nat.lt_of_lt_of_le (by decide) ctx.hLen10)
      (Nat.lt_of_lt_of_le j.isLt ctx.hLen10) hj (ctx.hNd 0) (ctx.hNd j)
  have hMktIdEq : byteArrayReadU64 mPost.data MktOff.marketId.toNat =
      byteArrayReadU64 s1.nav.market.data MktOff.marketId.toNat := by
    cases isWithdraw
    all_goals cases isBuf
    all_goals exact congrArg Market.marketId hmPR
  have hPbO' := other_pool_preserved_of_cpi ctx.bounds ctx.hLen10 ctx.hNd ctx.hFr hInv env ctx.hK0 hRecSz
    hK3 hK4 hOwn5 hK7 hOth hPbO (match isBuf with | false => t.distinct.symm | true => t.distinct)
    s1.bound.market s1.bound.live hMktIdEq
  refine ⟨hInv', hFrz', authentic_pool_commit_refine (minted := minted) isWithdraw isBuf s1 hGood hDex ctx
    (hOth _ (hNe0 3 (by decide)) (hNe0 4 (by decide)) (hNe0 5 (by decide)) (hNe0 7 (by decide))) hPbO' (hK4 ▸ hmPost)
    ⟨hmPO, hmPS, by
      cases isWithdraw
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨match isBuf with | false => ⟨hmPR, hNW0 rfl rfl⟩ | true => ⟨hmPR, hNW1 rfl rfl⟩, hStepTail rfl⟩
      · simp only [↓reduceIte]
        exact ⟨match isBuf with | false => ⟨hmPR, hLe0 rfl rfl⟩ | true => ⟨hmPR, (hLe1 rfl rfl).1⟩, hWdTail rfl⟩⟩
    (fun hW hB => (hLe1 hW hB).2.1) (fun hW hB => (hLe1 hW hB).2.2)⟩
/-- Shared 10-slot setup bundle for linked-CPI deposit and withdraw execution proofs. -/
structure LinkedAdmSetup (isBuf : Bool) (s1 : Snapshot t) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (a : InsLiquidityAccounts) (kind : UInt8) : Prop where
  kindEq : kind = if isBuf then 1 else 0
  hLen10 : 10 ≤ metas.length
  hSL : 10 ≤ (txAccSpecs s1.chain metas sg).length
  hNd : ∀ j : Fin 10, ((txAccSpecs s1.chain metas sg)[j.val]'(txAccSpecs_length s1.chain metas sg ▸
    Nat.lt_of_lt_of_le j.isLt hLen10)).isDup = false
  ep : let p (k : Nat) := accPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) k
    a.pool = p 0 ∧ a.receipt = p 1 ∧ a.owner = p 2 ∧ a.dex = p 3 ∧ a.market = p 4 ∧ a.token = p 5 ∧
    a.mint = p 6 ∧ a.vault = p 7 ∧ a.tokenProgram = p 8 ∧ a.core = p 9 ∧
    a.program = afterAccsPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) + 8 + UInt64.ofNat ix.size
  spans : let p (k : Nat) := accPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) k
    InsPoolOff.size.toNat ≤ ((txAccSpecs s1.chain metas sg)[0]'(Nat.lt_of_lt_of_le (by decide) hSL)).dataLen.toNat ∧
    InsRecOff.size.toNat ≤ ((txAccSpecs s1.chain metas sg)[1]'(Nat.lt_of_lt_of_le (by decide) hSL)).dataLen.toNat ∧
    MktOff.size.toNat ≤ ((txAccSpecs s1.chain metas sg)[4]'(Nat.lt_of_lt_of_le (by decide) hSL)).dataLen.toNat ∧
    SpanValid (p 0 + ABI.accDataOffset) InsPoolOff.size ∧ SpanValid (p 1 + ABI.accDataOffset) InsRecOff.size ∧
    SpanValid (p 0 + (ABI.accDataOffset + InsPoolOff.totalShares)) 8 ∧
    spansDisjoint (p 0 + ABI.accDataOffset) InsPoolOff.size (p 1 + ABI.accDataOffset) InsRecOff.size
  hK0 : (metas[0]'(Nat.lt_of_lt_of_le (by decide) hLen10)).key = if isBuf then t.bufPool else t.insPool
  hK4 : (metas[4]'(Nat.lt_of_lt_of_le (by decide) hLen10)).key = t.key
  hOwn0 : (s1.chain.acctOrEmpty (metas[0]'(Nat.lt_of_lt_of_le (by decide) hLen10)).key).owner = t.moduleId
  hOwn1 : (s1.chain.acctOrEmpty (metas[1]'(Nat.lt_of_lt_of_le (by decide) hLen10)).key).owner = t.moduleId
  hRecSz : (s1.chain.acctOrEmpty (metas[1]'(Nat.lt_of_lt_of_le (by decide) hLen10)).key).data.size =
    InsRecOff.size.toNat
  hW0 : metaIsWritable metas (metas[0]'(Nat.lt_of_lt_of_le (by decide) hLen10)).key = true
  hW1 : metaIsWritable metas (metas[1]'(Nat.lt_of_lt_of_le (by decide) hLen10)).key = true
  hTot0 : ∃ p0, s1.chain.accts (if isBuf then t.bufPool else t.insPool) = some p0 ∧
    InsPoolOff.size.toNat ≤ p0.data.size ∧ (byteArrayReadU64 p0.data InsPoolOff.totalShares.toNat).toNat =
      (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) ∧
    (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi).readU64
      (a.pool.dataPtr + InsPoolOff.totalShares) = byteArrayReadU64 p0.data InsPoolOff.totalShares.toNat
  hPbO : PoolBound t s1.chain (if isBuf then t.insPool else t.bufPool) (if isBuf then 0 else 1) s1.nav.market
    (if isBuf then s1.nav.insuranceShares else s1.nav.buffer.totalShares)
  hIxEq : a.ix = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) + 8, UInt64.ofNat ix.size⟩
  hIx9 : 9 ≤ ix.size
theorem linked_adm_mkt_setup {a : InsLiquidityAccounts} {kind : UInt8} (isBuf : Bool) (s1 : Snapshot t)
    (bounds : AgaveTxBounds s1.chain metas sg ix)
    (hPool0 : metas.head?.map TxAccMeta.key = some (if isBuf then t.bufPool else t.insPool))
    (hPeek : peekPoolKind ACC_MEM_LO (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) =
      .ok kind (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi))
    (hAdm : InsLiquidityAdmission a ACC_MEM_LO (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi))
    (hRecNav : ∃ navSt, SymExec.SymFrame (fun _ => False)
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) navSt ∧
      navSt.readU64 (a.receipt + ABI.accDataLenOffset) = InsRecOff.size ∧
      readPubkey navSt (AccountView.ownerPtr a.receipt) = readPubkey navSt a.program)
    (hMktKeyEq : readPubkey (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi)
        (AccountView.keyPtr a.market) = readPubkey (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi)
        (a.pool.dataPtr + InsPoolOff.market)) : LinkedAdmSetup isBuf s1 metas sg ix hCpi a kind := by
  have ⟨b, hNdB, ep0, ep1, ep2, ep3, ep4, ep5, ep6, ep7, ep8, ep9, epP⟩ := linked_deposit_bundle bounds hAdm
  have hLen10 := b.hLen
  have hSL : 10 ≤ (txAccSpecs s1.chain metas sg).length := (txAccSpecs_length s1.chain metas sg).symm ▸ hLen10
  have hNd : ∀ j : Fin 10, ((txAccSpecs s1.chain metas sg)[j.val]'(txAccSpecs_length s1.chain metas sg ▸
      by omega)).isDup = false := fun j => b.hNonDup j (hNdB j)
  dsimp only [TxSlotBundle.slotPtr, TxSlotBundle.progIdPtr, TxSlotBundle.specs]
    at ep0 ep1 ep2 ep3 ep4 ep5 ep6 ep7 ep8 ep9 epP
  obtain ⟨navSt, hFrNav, hRecSzNav, hRecOwnNav⟩ := hRecNav
  have hK0 : (metas[0]'(by omega)).key = if isBuf then t.bufPool else t.insPool :=
    match metas, hLen10, hPool0 with | _ :: _, _, h => Option.some.inj h
  have hPb0 : PoolBound t s1.chain (if isBuf then t.bufPool else t.insPool) (if isBuf then 1 else 0) s1.nav.market
      (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) :=
    match isBuf with | false => s1.bound.insurancePool | true => s1.bound.bufferPool
  have ⟨p0, hp0, hP0Own, hP0Sz, _, _, hP0Mkt, _, hP0Sh⟩ := hPb0
  have hv := serializeLinkedCoreTx_valid_input_of_bounds w.progId s1.chain metas sg ix t.moduleId hCpi bounds
  have hHdr (j : Fin 10) :=
    linked_slot_header (coreId := w.progId) (modId := t.moduleId) (hCpi := hCpi) bounds (by omega) (hNd j)
  have hR0 (q : Ptr) : readPubkey (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) q =
      readPubkey (serializeTx s1.chain metas sg ix t.moduleId) q := rfl
  have hK4 : (metas[4]'(by omega)).key = t.key := (hHdr ⟨4, by decide⟩).1.symm.trans ((ep4 ▸ ep0 ▸ hMktKeyEq).trans
    ((hR0 _).trans ((ChainLiveness.serializeTx_slot_readPubkey_at s1.chain metas sg ix t.moduleId bounds (by omega)
      (hNd ⟨0, by decide⟩) (hK0.symm ▸ hp0) InsPoolOff.market (Nat.le_trans (by decide) hP0Sz)).trans hP0Mkt)))
  have hDataSz (j : Fin 10) : (s1.chain.acctOrEmpty (metas[j.val]'(by omega)).key).data.size < 2 ^ 64 := by
    have := (serializeTx_slot_info s1.chain metas sg ix t.moduleId bounds (by omega) (hNd j)).2.1
    omega
  have hDlEq (k : Nat) (hk : k < 10) := (nonDup_slot_bounds hv (Nat.lt_of_lt_of_le hk hSL) (hNd ⟨k, hk⟩)).2.2.1
  have hSlotV (k : Nat) (hk : k < 10) (off w0 : UInt64)
      (hf : off.toNat + w0.toNat ≤ 88 + ((txAccSpecs s1.chain metas sg)[k]'(by omega)).dataLen.toNat) :=
    slot_subspan_valid (k := k) bounds (by omega) (hNd ⟨k, hk⟩) (off := off) (w0 := w0) hf
  have hC : InsPoolOff.size.toNat = 168 ∧ InsRecOff.size.toNat = 136 ∧ ABI.accDataOffset.toNat = 88 ∧
      InsPoolOff.totalShares.toNat = 16 ∧ (8 : UInt64).toNat = 8 := by decide
  have _ := u64_add_toNat_noWrap (a := ABI.accDataOffset) (b := InsPoolOff.totalShares) (by omega)
  have hFrM : MemStackOr (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) navSt (fun _ => False) :=
    fun x hx => hFrNav.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt (Nat.le_refl _)) id)
  have hDL1 := hSlotV 1 (by decide) ABI.accDataLenOffset 8 (Nat.le_trans (by decide) (Nat.le_add_right 88 _))
  have hRecSz0 : (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi).readU64
      (a.receipt + ABI.accDataLenOffset) = InsRecOff.size :=
    ep1 ▸ (memStackOr_readU64_outside hFrM hDL1.1 (Nat.le_of_lt hDL1.2) fun _ _ => id).symm.trans (ep1 ▸ hRecSzNav)
  have hRecOwnSp := hSlotV 1 (by decide) ABI.accOwnerOffset 32 (Nat.le_trans (by decide) (Nat.le_add_right 88 _))
  have hProgB := linked_progPtr_bounds bounds
  have hIxEq : a.ix = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) + 8, UInt64.ofNat ix.size⟩ :=
    (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (SvmStep.ok.inj (hAdm.parsed.1.symm.trans hv.parseIxOnly_valid)).1).2).2).1
  have hSz4 : MktOff.size.toNat ≤
      ((txAccSpecs s1.chain metas sg)[4]'(Nat.lt_of_lt_of_le (by decide) hSL)).dataLen.toNat := by
    have hOr4 : s1.chain.acctOrEmpty (metas[4]'(by omega)).key = s1.nav.market :=
      hK4.symm ▸ acctOrEmpty_eq_of_lookup s1.bound.market
    have hE := congrArg UInt64.toNat ((hDlEq 4 (by decide)).symm.trans (hOr4 ▸ (hHdr ⟨4, by decide⟩).2.2.1))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hOr4 ▸ hDataSz ⟨4, by decide⟩)] at hE
    exact hE ▸ Nat.le_of_eq s1.bound.live.2.1.symm
  have hSz0 : InsPoolOff.size.toNat ≤
      ((txAccSpecs s1.chain metas sg)[0]'(Nat.lt_of_lt_of_le (by decide) hSL)).dataLen.toNat :=
    (ep0 ▸ hDlEq 0 (by decide)) ▸ UInt64.le_iff_toNat_le.mp hAdm.poolSize
  have hSz1 : InsRecOff.size.toNat ≤
      ((txAccSpecs s1.chain metas sg)[1]'(Nat.lt_of_lt_of_le (by decide) hSL)).dataLen.toNat :=
    (hRecSz0 ▸ (ep1 ▸ hDlEq 1 (by decide))) ▸ Nat.le_refl _
  have hRecOwnEq : readPubkey (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi)
      (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) 1)) =
      readPubkey (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) + 8 + UInt64.ofNat ix.size) := by
    rw [AccountView.ownerPtr]
    exact (memStackOr_readPubkey_outside hFrM hRecOwnSp.1 (Nat.le_of_lt hRecOwnSp.2) fun _ _ => id).symm.trans
      ((ep1 ▸ epP ▸ hRecOwnNav).trans (memStackOr_readPubkey_outside hFrM hProgB.1 hProgB.2 fun _ _ => id))
  have hRecSz : (s1.chain.acctOrEmpty (metas[1]'(Nat.lt_of_lt_of_le (by decide) hLen10)).key).data.size =
      InsRecOff.size.toNat := by
    have hN := congrArg UInt64.toNat ((hHdr ⟨1, by decide⟩).2.2.1.symm.trans (ep1 ▸ hRecSz0))
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hDataSz ⟨1, by decide⟩)] at hN
  have hIx9 : 9 ≤ ix.size := by
    have h9 := hIxEq ▸ hAdm.parsed.2.2.1
    have := bounds.2.2
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h9
  exact {
    kindEq := (peekPoolKind_at_slot0 bounds (by omega) (hNd 0) hK0 hPb0 hPeek).2
    hLen10 := hLen10, hSL := hSL, hNd := hNd, ep := ⟨ep0, ep1, ep2, ep3, ep4, ep5, ep6, ep7, ep8, ep9, epP⟩
    spans := ⟨hSz0, hSz1, hSz4, hSlotV 0 (by decide) ABI.accDataOffset InsPoolOff.size (by omega),
      hSlotV 1 (by decide) ABI.accDataOffset InsRecOff.size (by omega),
      hSlotV 0 (by decide) (ABI.accDataOffset + InsPoolOff.totalShares) 8 (by omega),
      slot_subspans_disj (i := 0) (j := 1) bounds (by omega) (by omega) (by decide) (hNd 0) (hNd 1)
        (oi := ABI.accDataOffset) (wi := InsPoolOff.size) (oj := ABI.accDataOffset) (wj := InsRecOff.size)
        (by omega) (by omega)⟩
    hK0 := hK0, hK4 := hK4, hOwn0 := (hK0.symm ▸ acctOrEmpty_eq_of_lookup hp0) ▸ hP0Own
    hOwn1 := (hHdr 1).2.1.symm.trans (hRecOwnEq.trans ((hR0 _).trans
      (serializeTx_progId_eq s1.chain metas sg ix t.moduleId bounds)))
    hRecSz := hRecSz, hW0 := (hHdr 0).2.2.2.2 (ep0 ▸ hAdm.poolWritable)
    hW1 := (hHdr 1).2.2.2.2 (ep1 ▸ hAdm.receiptWritable)
    hTot0 := ⟨p0, hp0, hP0Sz, hP0Sh, ep0 ▸ linked_slot_readU64 (k := 0) bounds (by omega)
      (hNd ⟨0, by decide⟩) (hK0.symm ▸ hp0) (Nat.le_trans (by decide) hP0Sz)⟩
    hPbO := match isBuf with | false => s1.bound.bufferPool | true => s1.bound.insurancePool
    hIxEq := hIxEq, hIx9 := hIx9 }
end
end Percolator.Verify.AbstractAuthenticModulePoolWorld
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticModulePoolWorld."
