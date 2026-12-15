import Percolator.Verify.TypedInsQueueNiTrace
import Percolator.Verify.AbstractInsNoDilutionWitness
import Percolator.Verify.TypedAuthenticPoolWitnessMarshal
import LeanSVM.Verify.Hygiene

/-!
Closed compiled non-vacuity witnesses for Insurance & Buffer pool modules (`compiled_ins_queue_ni_witness`
for Issue #134 and `concrete_lp_no_dilution_multi_step_witness` for Issue #149).
-/

namespace Percolator.Verify.AbstractInsPoolWitnesses

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto Percolator Percolator.Core
open Percolator.InsuranceModule AccountView TypedChainComposition TypedInsuranceSpecs TypedBufferNavAndBounty
open TypedBufferExitLiveness TypedQueueNiMath TypedCoreLiveOpsDischarge TypedCorePoolNavComplete TypedInsQueueNiTrace
open TypedCorePoolHistoryProjection TypedAgavePoolTrace TypedAuthenticCoreReplayPrims TypedAuthenticPoolWitnessSetup
open TypedAuthenticPoolWitnessCore TypedAuthenticPoolWitnessMod TypedAuthenticPoolWitnessMarshal
open TypedWithdrawQueueNiAgave AbstractInsNoDilutionSwap AbstractInsNoDilutionStep AbstractInsNoDilutionWitness
open TypedWithdrawQueueNi (Matured)

private def wWord (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3, u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]
private def wU32 (v : UInt32) : ByteArray :=
  ByteArray.mk #[u64Byte v.toUInt64 0, u64Byte v.toUInt64 1, u64Byte v.toUInt64 2, u64Byte v.toUInt64 3]
private def wPub (k : Pubkey) : ByteArray := wWord k.w0 ++ wWord k.w1 ++ wWord k.w2 ++ wWord k.w3
private def wAcct (key owner : Pubkey) (data : ByteArray) : ChainAcct := ⟨key, owner, 10000000, data, false⟩
private def wZ (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)
private abbrev ik (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
private def iMktAcct : ChainAcct := wAcct (ik 501) concreteTypedWorld.progId
  (wU32 MAGIC_MARKET ++ ByteArray.mk #[0, 0, u64Byte 2000 0, u64Byte 2000 1] ++
    wWord 7 ++ wZ 168 ++ wWord 6000 ++ wZ 168 ++ wWord 0 ++ wPub (ik 502) ++ wWord 4000 ++ wPub (ik 503) ++ wZ 24)
private def iPoolAcct (key : Pubkey) (kind : UInt8) : ChainAcct := wAcct key (ik 504)
  (wU32 MAGIC_INS_POOL ++ ByteArray.mk #[0, kind, 0, 0] ++
    wWord 5 ++ wWord 2000 ++ wZ 64 ++ wPub (ik 501) ++ wZ 32 ++ wWord 10 ++ wWord 7)
private def iRecData (sh : UInt64) (pool own : Pubkey) (pend slot capRem : UInt64) (tail : ByteArray) : ByteArray :=
  wWord MAGIC_INS_RECPT.toUInt64 ++ wWord sh ++ wPub pool ++ wPub own ++
    wWord 0 ++ wWord pend ++ wWord slot ++ tail ++ (if capRem == 0 then ByteArray.empty else wWord capRem)
private def iProtInsAcct : ChainAcct :=
  wAcct (ik 507) (ik 504) (iRecData 400 (ik 502) (ik 508) 400 10 400 (wWord 0 ++ wWord 0 ++ wWord 1000))
private def iProtBufAcct : ChainAcct :=
  wAcct (ik 509) (ik 504) (iRecData 400 (ik 503) (ik 508) 400 10 400 (wWord 0 ++ wWord 0 ++ wWord 800))
private def iAccts : List ChainAcct := [iMktAcct, iPoolAcct (ik 502) 0, iPoolAcct (ik 503) 1,
  wAcct (ik 505) (ik 504) (iRecData 1 (ik 502) (ik 506) 1 10 0 (wZ 32)), wAcct (ik 506) (ik 504) .empty,
  iProtInsAcct, iProtBufAcct]
private def iChain0 : Chain := {
  accts := fun k => iAccts.find? (·.key == k), slot := 10,
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h }
private def iMetas : List TxAccMeta := [⟨ik 505, true⟩, ⟨ik 506, false⟩]
private def iChain1 : Chain := executeChainTxnWithCpi iChain0 (ik 504)
  InsuranceModule.dispatch iMetas [ik 506] (ByteArray.mk #[5]) defaultCpiHandler
private def iTrack : Tracking concreteTypedWorld :=
  ⟨ik 501, 7, ik 502, ik 503, ik 504, 2000, by decide +kernel, by decide +kernel, by decide +kernel⟩
private def iNav : PoolNavState := ⟨iMktAcct, 2000, ⟨4000, 2000, 0, 0, 0⟩⟩
private theorem iBound0 : Bound iTrack iChain0 iNav :=
  ⟨rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ⟨iPoolAcct (ik 502) 0, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨iPoolAcct (ik 503) 1, rfl, rfl, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
private theorem iRO {k : Pubkey} (hNe : ik 505 ≠ k) : iChain1.accts k = iChain0.accts k :=
  TypedQueueNiMath.executeChainTxnWithCpi_readOnly_eq iChain0 (ik 504) InsuranceModule.dispatch
    iMetas [ik 506] (ByteArray.mk #[5]) defaultCpiHandler (fun m hm _ => by
      simp only [iMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact hNe
      · contradiction)

/-- Concrete state-changing compiled `InsuranceModule.dispatch` witness proving non-vacuity of
`compiled_ins_queue_ni_fronting_allowed` and `compiled_ins_buf_queue_ni_exact` (`withdrawDelaySlots = 10`,
explicit protected matured insurance AND buffer receipts, and partial prorated burn `200 ≤ 400`). -/
theorem compiled_ins_queue_ni_witness :
    ∃ (a b : Snapshot iTrack) (log : List (Snapshot iTrack × Snapshot iTrack)),
      CompiledInsBufQueueTrace iTrack (ik 507) (ik 509) a log b ∧ b.chain ≠ a.chain ∧
      fieldNat (a.chain.acctOrEmpty (ik 502)) InsPoolOff.withdrawDelaySlots = 10 ∧
      fieldNat (a.chain.acctOrEmpty (ik 503)) InsPoolOff.withdrawDelaySlots = 10 ∧
      b.chain.accts (ik 507) = a.chain.accts (ik 507) ∧
      ProtectedInsReceipt b.chain (ik 504) (ik 502) (ik 507) (ik 508) 400 400 10 1000 0 ∧
      Matured 10 0 5 b.chain.slot.toNat ∧ b.chain.accts (ik 509) = a.chain.accts (ik 509) ∧
      ProtectedInsReceipt b.chain (ik 504) (ik 503) (ik 509) (ik 508) 400 400 10 800 0 ∧
      Matured 10 0 5 b.chain.slot.toNat ∧ proratedClaimPayout 200 6000 2000 1000 400 ≤
        proratedClaimPayout 200 (acctMktInsurance b.nav.market).toNat b.nav.insuranceShares 1000 400 ∧
      proratedClaimPayout 200 4000 2000 800 400 ≤
        proratedClaimPayout 200 b.nav.buffer.cash b.nav.buffer.totalShares 800 400 := by
  let a : Snapshot iTrack := ⟨iChain0, iNav, iBound0⟩
  let b : Snapshot iTrack := ⟨iChain1, iNav,
    ⟨(iRO (by decide +kernel)).trans iBound0.market, iBound0.live, iBound0.marketId, iBound0.insuranceAuthority,
      iBound0.bufferAuthority, iBound0.cap,
      let ⟨p, hp, hr⟩ := iBound0.insurancePool
      ⟨p, (iRO (by decide +kernel)).trans hp, hr⟩,
      let ⟨p, hp, hr⟩ := iBound0.bufferPool
      ⟨p, (iRO (by decide +kernel)).trans hp, hr⟩, iBound0.cash⟩⟩
  have hBnd : AgaveTxBounds iChain0 iMetas [ik 506] (ByteArray.mk #[5]) := by
    unfold AgaveTxBounds
    decide +kernel
  have hStep : CompiledInsBufQueueStep iTrack (ik 507) (ik 509) a b :=
    .insQueueOp hBnd (Or.inr (Or.inr (Or.inr (Or.inl (by decide +kernel))))) rfl ⟨rfl, rfl, rfl⟩ (fun m hm _ => by
      simp only [iMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel⟩
      · contradiction)
  have hTr : CompiledInsBufQueueTrace iTrack (ik 507) (ik 509) a [(a, b)] b := .snoc (.refl _) hStep
  have hProtIns0 : ProtectedInsReceipt iChain0 (ik 504) (ik 502) (ik 507) (ik 508) 400 400 10 1000 0 :=
    ⟨iProtInsAcct, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hProtBuf0 : ProtectedInsReceipt iChain0 (ik 504) (ik 503) (ik 509) (ik 508) 400 400 10 800 0 :=
    ⟨iProtBufAcct, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hMat0 : Matured 10 0 5 a.chain.slot.toNat := ⟨by decide +kernel, by decide +kernel⟩
  have hGood : a.nav.Good := ⟨fun _ => by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨hRecIEq, hProtIns1, hMatI1, _, hInsPay, _⟩ :=
    compiled_ins_queue_ni_fronting_allowed (burn := 200) hTr hGood hProtIns0 hMat0
      (by decide +kernel) (by decide +kernel)
  obtain ⟨_, _, _, hRecBEq, hProtBuf1, hMatB1, _, hBufPay⟩ :=
    compiled_ins_buf_queue_ni_exact (burnI := 200) (burnB := 200) hTr hGood hProtIns0 hMat0 hProtBuf0 hMat0
  have hNe : b.chain ≠ a.chain := fun hEq => by
    have h01 := congrArg (fun c => fieldNat (c.acctOrEmpty (ik 505)) InsRecOff.pendingWithdrawShares) hEq
    have h0 : fieldNat (iChain0.acctOrEmpty (ik 505)) InsRecOff.pendingWithdrawShares = 1 := by decide +kernel
    have h1 : fieldNat (iChain1.acctOrEmpty (ik 505)) InsRecOff.pendingWithdrawShares = 0 := by decide +kernel
    dsimp only [a, b] at h01
    omega
  have hIns0 : (acctMktInsurance a.nav.market).toNat = 6000 := by decide +kernel
  have hF0 : (acctMktInsFronted b.nav.market).toNat = 0 := by decide +kernel
  exact ⟨a, b, [(a, b)], hTr, hNe, by decide +kernel, by decide +kernel, hRecIEq, hProtIns1, hMatI1, hRecBEq,
    hProtBuf1, hMatB1, Nat.le_trans
      (Nat.le_of_eq (congrArg (fun x => proratedClaimPayout 200 x 2000 1000 400) hIns0.symm)) (hInsPay hF0),
    hBufPay (fun e he => by rw [List.mem_singleton.mp he])⟩

private theorem nd_commit7_readU64 (post : SvmState) (j : Nat) (k : Pubkey) (len off : Nat) (val : UInt64)
    (hLen : post.readU64 (witA j + ABI.accDataLenOffset) = UInt64.ofNat len)
    (hVal : post.readU64 (dataPtr (witA j) + UInt64.ofNat off) = val)
    (hj : j < witMetas.length := by decide) (hw : metaIsWritable witMetas k = true := by decide)
    (hkj : (witMetas[j]'hj).key = k := by decide) (hLenN : (UInt64.ofNat len).toNat = len := by decide)
    (hOff : off + 8 ≤ len := by decide) (hNW : (dataPtr (witA j)).toNat + off + 8 ≤ 2 ^ 64 := by decide)
    (hNd : (witSpecs[j]'(Nat.lt_of_lt_of_eq hj (by decide))).isDup = false := by decide) :
    ∃ acct, (commitTx ndChain6 witMetas [witUserKey] post).accts k = some acct ∧
      byteArrayReadU64 acct.data off = val := by
  have hSp := (txAccSpecs_eq_of_accts_eq ndChain6_accts_witMetas).trans witSpecs_eq
  refine ⟨_, commitTx_writable_at_slot ndChain6 witMetas [witUserKey] post hw hj hkj (by
    simp only [hSp]
    exact hNd), ?_⟩
  unfold readChainAcctFromSlot
  simp only [hSp]
  change byteArrayReadU64 (readByteArray post (dataPtr (witA j))
    (post.readU64 (witA j + ABI.accDataLenOffset)).toNat) off = val
  rw [hLen, hLenN, byteArrayReadU64_readByteArray post (dataPtr (witA j)) len off hOff hNW, hVal]

/-- Closed compiled 7-step concrete non-vacuity witness on `concreteTypedWorld`:
    LP A holds `200` insurance shares and `200` buffer shares across LP B's compiled Op 4 `RequestWithdraw`,
    Op 5 `CancelWithdraw`, Op 4 `RequestWithdraw`, Agave `tick`, Op 2 `bufWithdraw(1)` (`1000 → 999`),
    LP C's Op 3 `CloseReceipt` (`MAGIC_CLOSED`), and LP B's `.committed`-mode Op 1 `insDeposit(100)`
    (`4000 → 4100`, `500 → 600`), establishing `w.Inv`, preserved `LpHolding` for both pools,
    and non-dilution bounds end-to-end. -/
theorem concrete_lp_no_dilution_multi_step_witness :
    ∃ (post7 : SvmState),
      let ndChain7 := commitTx ndChain6 witMetas [witUserKey] post7
      Nonempty (ModuleEnv concreteTypedWorld witTracking) ∧
      concreteTypedWorld.Inv ndChain0 ∧ concreteTypedWorld.Inv ndChain7 ∧
      LpHolding ndChain0 witTracking.moduleId witInsPool ndInsRecA ndOwnerA 200 ∧
      LpHolding ndChain7 witTracking.moduleId witInsPool ndInsRecA ndOwnerA 200 ∧
      LpHolding ndChain0 witTracking.moduleId witBufPool ndBufRecA ndOwnerA 200 ∧
      LpHolding ndChain7 witTracking.moduleId witBufPool ndBufRecA ndOwnerA 200 ∧
      (∃ a, ndChain7.accts concreteTypedWorld.dexKey = some a ∧ (dexOf a).vaultBalance = 4100) ∧
      (∃ a, ndChain7.accts concreteTypedWorld.vaultKey = some a ∧ a.splAmount = 4100) ∧
      (∃ a, ndChain7.accts witUserTokKey = some a ∧ a.splAmount = 900) ∧
      (∃ a, ndChain7.accts witMktKey = some a ∧ acctMktInsurance a = 600) ∧
      (∃ a, ndChain7.accts witInsPool = some a ∧ byteArrayReadU64 a.data InsPoolOff.totalShares.toNat = 600) ∧
      (∃ a, ndChain7.accts witBufPool = some a ∧ byteArrayReadU64 a.data InsPoolOff.totalShares.toNat = 999) ∧
      (∃ a, ndChain7.accts ndRecC = some a ∧ byteArrayReadU32 a.data 0 = MAGIC_CLOSED) ∧
      ∃ (log : List (Snapshot witTracking × Snapshot witTracking)) (sN : Snapshot witTracking),
        sN.chain = ndChain7 ∧ log.length = 7 ∧ log.map (fun e => (e.1.chain, e.2.chain)) =
          [(ndChain0, ndChain1), (ndChain1, ndChain2), (ndChain2, ndChain3),
           (ndChain3, ndChain4), (ndChain4, ndChain5), (ndChain5, ndChain6), (ndChain6, ndChain7)] ∧
        InsPoolTrace witTracking.cap ndSnap0.nav.insurance sN.nav.insurance ∧
        BufferTrace ndSnap0.nav.buffer sN.nav.buffer ∧ sN.nav.Good ∧
        500 * sN.nav.insuranceShares ≤
          ((acctMktInsurance sN.nav.market).toNat + (acctMktInsFronted sN.nav.market).toNat) * 500 ∧
        200 * 500 / 500 ≤ 200 *
          ((acctMktInsurance sN.nav.market).toNat + (acctMktInsFronted sN.nav.market).toNat) / sN.nav.insuranceShares ∧
        (sN.nav.buffer.cumCharged = 0 →
          500 * sN.nav.buffer.totalShares ≤ sN.nav.buffer.cash * 1000 ∧
          200 * 500 / 1000 ≤ 200 * sN.nav.buffer.cash / sN.nav.buffer.totalShares) := by
  obtain ⟨post7, hDisp7W, hP3, hP7, hP5, hP4, hP0, hPL3, hPL7, hPL5, hPL4, hPL0⟩ := wit_dispatch_ok
  have hDisp7 : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx concreteTypedWorld.progId ndChain6 witMetas [witUserKey] witIx witTracking.moduleId
        witCpi) = .ok () post7 := by
    rw [serializeLinkedCoreTx_eq_of_accts_eq (c1 := ndChain6) (c2 := witChain0)
      rfl rfl rfl rfl rfl rfl ndChain6_accts_witMetas]
    exact hDisp7W
  have hSign7 : ExtendedSignerOk concreteTypedWorld.isOffCurve concreteTypedWorld.allowedSigners
      concreteTypedWorld.allowedInboundPdas [witUserKey] := fun k hk => by
    have hEq := List.mem_singleton.mp hk
    subst hEq
    exact Or.inl ⟨by unfold concreteTypedWorld
                     decide, witUserKey_onCurve⟩
  have hRet5 : ∀ p, ndChain4.accts witTracking.bufPool = some p →
      (byteArrayReadU64 ndIxBufWd 1).toNat < (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat :=
    fun p hp => by
      have hp0 : ndChain4.accts witBufPool = some ndBufPoolAcct0 := rfl
      obtain rfl : p = ndBufPoolAcct0 := Option.some.inj (hp.symm.trans hp0)
      decide +kernel
  let S := FullInterleavedPoolStep concreteTypedWorld witTracking
  let u := witUserKey
  obtain ⟨p1, d1, b1, e1⟩ := ndStep1_ok
  obtain ⟨p2, d2, b2, e2⟩ := ndStep2_ok
  obtain ⟨p3, d3, b3, e3⟩ := ndStep3_ok
  obtain ⟨p5, d5, b5, e5⟩ := ndStep5_ok
  obtain ⟨p6, d6, b6, e6⟩ := ndStep6_ok
  let st1 : S ndChain0 ndChain1 :=
    e1 ▸ .queueOp ndMetasReq [u] ndIxReq witCpi p1 4 b1 (by decide) rfl (Or.inr (Or.inl rfl)) d1
  let st2 : S ndChain1 ndChain2 :=
    e2 ▸ .queueOp ndMetasCan [u] ndIxCan witCpi p2 5 b2 (by decide) rfl (Or.inr (Or.inr rfl)) d2
  let st3 : S ndChain2 ndChain3 :=
    e3 ▸ .queueOp ndMetasReq [u] ndIxReq witCpi p3 4 b3 (by decide) rfl (Or.inr (Or.inl rfl)) d3
  let st4 : S ndChain3 ndChain4 := .base (.agave (.tick (by decide) rfl))
  let st5 : S ndChain4 ndChain5 :=
    e5 ▸ .base (.bufWithdraw ndMetasBufWd [u] ndIxBufWd witCpi p5 b5 rfl (by decide) (by decide) rfl hRet5 d5)
  let st6 : S ndChain5 ndChain6 :=
    e6 ▸ .queueOp ndMetasClose [ndOwnerC] ndIxClose witCpi p6 3 b6 (by decide) rfl (Or.inl rfl) d6
  let st7 : S ndChain6 (commitTx ndChain6 witMetas [u] post7) := .base (.insDeposit witMetas [u] witIx witCpi post7
    (agaveTxBounds_of_accts_eq ndChain6_accts_witMetas witBounds) rfl (by decide) (by decide) rfl hSign7 hDisp7)
  let tr : FullInterleavedPoolTrace concreteTypedWorld witTracking ndChain0
      (commitTx ndChain6 witMetas [witUserKey] post7) :=
    .snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.refl ndChain0) st1) st2) st3) st4) st5) st6) st7
  have castProt {k : Pubkey} {c1 c2 c2' : AccountDb} (h : c2 = c2') {st : S c1 c2}
      (hp : StepProtectsLpRec k st) : StepProtectsLpRec k (h ▸ st) := by
    cases h
    exact hp
  have p0 {k c} : TraceProtectsLpRec (w := concreteTypedWorld) (t := witTracking) k (.refl c) := by
    unfold TraceProtectsLpRec
    exact trivial
  have ps {k c0 c1 c2} {pre : FullInterleavedPoolTrace concreteTypedWorld witTracking c0 c1} {st : S c1 c2}
      (h1 : TraceProtectsLpRec k pre) (h2 : StepProtectsLpRec k st) : TraceProtectsLpRec k (.snoc pre st) := by
    unfold TraceProtectsLpRec
    exact ⟨h1, h2⟩
  have hProt (k : Pubkey) (h1 : metaIsWritable ndMetasReq k = false) (h2 : metaIsWritable ndMetasCan k = false)
      (h5 : metaIsWritable ndMetasBufWd k = false) (h6 : metaIsWritable ndMetasClose k = false)
      (h7 : metaIsWritable witMetas k = false) : TraceProtectsLpRec k tr :=
    ps (ps (ps (ps (ps (ps (ps p0 (castProt e1 h1)) (castProt e2 h2)) (castProt e3 h1)) trivial)
      (castProt e5 h5)) (castProt e6 h6)) h7
  have hDex0 : (mktOf ndSnap0.nav.market).dex = concreteTypedWorld.dexKey := by
    unfold ndSnap0 mktOf Market.readBytes
    simp only [witMktAcct, byteArrayReadPubkey_mkBytes]
    decide
  have hZero0 : ResolvedFrontedZero ndSnap0.nav.market := fun hRes => by
    have hAct : acctMktStatus ndSnap0.nav.market = STATUS_ACTIVE := by
      unfold ndSnap0 acctMktStatus
      simp only [witMktAcct, byteArrayRead_mkBytes]
      decide
    rw [hAct] at hRes
    exact absurd hRes (by decide)
  obtain ⟨hLpIns7, log, sN, hChN, hInv7, hLen, hChs, hInsTr, hBufTr, hGoodN, -, -, hBufND, -⟩ :=
    lp_no_dilution_over_full_interleaved_trace tr witEnv nd_core_ne_sys
      (hProt ndInsRecA (by decide) (by decide) (by decide) (by decide) (by decide))
      ndLpIns0 ndChain0_inv ndSnap0 rfl hDex0 hZero0 (by decide) (by decide)
  obtain ⟨hLpBuf7, -⟩ := lp_no_dilution_over_full_interleaved_trace tr witEnv nd_core_ne_sys
    (hProt ndBufRecA (by decide) (by decide) (by decide) (by decide) (by decide))
    ndLpBuf0 ndChain0_inv ndSnap0 rfl hDex0 hZero0 (by decide) (by decide)
  have hB3 := nd_commit7_readU64 post7 3 concreteTypedWorld.dexKey 136 Dex.vaultBalanceOff.toNat 4100 hPL3 hP3
  have hB7 := nd_commit7_readU64 post7 7 concreteTypedWorld.vaultKey 165 64 4100 hPL7 hP7
  have hB5 := nd_commit7_readU64 post7 5 witUserTokKey 165 64 900 hPL5 hP5
  have hB4 := nd_commit7_readU64 post7 4 witMktKey 464 Market.insuranceOff.toNat 600 hPL4 hP4
  have hB0 := nd_commit7_readU64 post7 0 witInsPool 168 InsPoolOff.totalShares.toNat 600 hPL0 hP0
  have hMkt600 : (acctMktInsurance sN.nav.market).toNat = 600 := by
    obtain ⟨a, ha, hV⟩ := hB4
    have hEq : sN.nav.market = a := Option.some.inj ((hChN ▸ sN.bound.market).symm.trans ha)
    rw [hEq]
    change (byteArrayReadU64 a.data Market.insuranceOff.toNat).toNat = 600
    rw [hV]
    rfl
  have hInsSh600 : sN.nav.insuranceShares = 600 := by
    obtain ⟨a, ha, hV⟩ := hB0
    obtain ⟨p, hp, -, -, -, -, -, -, hSh⟩ := sN.bound.insurancePool
    have hEq : p = a := Option.some.inj ((hChN ▸ hp).symm.trans ha)
    rw [← hSh, hEq, hV]
    rfl
  exact ⟨post7, ⟨witEnv⟩, ndChain0_inv, hInv7, ndLpIns0, hLpIns7, ndLpBuf0, hLpBuf7, hB3, hB7, hB5, hB4, hB0,
    ⟨ndBufPoolAcct1, (commitTx_readOnly_eq ndChain6 witMetas [witUserKey] post7 (by decide)).trans rfl,
      by decide +kernel⟩,
    ⟨ndChain6_recC_closed.choose, (commitTx_readOnly_eq ndChain6 witMetas [witUserKey] post7 (by decide)).trans
      ndChain6_recC_closed.choose_spec.1, ndChain6_recC_closed.choose_spec.2⟩,
    log, sN, hChN, hLen, hChs, hInsTr, hBufTr, hGoodN,
    by rw [hMkt600, hInsSh600]
       omega,
    by rw [hMkt600, hInsSh600]
       omega, hBufND⟩

end Percolator.Verify.AbstractInsPoolWitnesses

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsPoolWitnesses."
