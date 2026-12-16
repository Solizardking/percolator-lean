import Percolator.Verify.TypedInsResolvedExitMath
import Percolator.Verify.TypedInsResolvedExitCommitReadback
import LeanSVM.Verify.Hygiene

/-!
# End-to-End Resolved-Market Insurance Delayed Exit (Issue #163)

Removes `actB : status ≠ STATUS_RESOLVED` and every assumed `InsPoolTrace`/`MarketDebtHistory`:
composes Op 4 `RequestWithdraw` -> `CompiledInsBufQueueTrace` -> genesis-backed `DebtChainTrace` +
Op 16 `ResolveMarket` -> Op 2 `Withdraw` + post-`commitTx` SPL destination & vault readbacks.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitEndToEnd

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.TypedAccounts Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractInsuranceSpecs
open Percolator.Verify.AbstractCorePoolNav Percolator.Verify.AbstractCorePoolHistory
open Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.AbstractInsQueueNiTrace Percolator.Verify.AbstractInsRequestCloseExists
open Percolator.Verify.AbstractInsWithdrawExists Percolator.Verify.AbstractCoreCpiDischarge
open Percolator.Verify.AbstractGenesisReachable
open Percolator.Verify.AbstractResolveDebtBase Percolator.Verify.AbstractResolveDebtSteps
open Percolator.Verify.AbstractInsDelayedMath Percolator.Verify.AbstractInsDelayedBridge
open Percolator.Verify.TypedInsResolvedExitMath Percolator.Verify.TypedInsResolvedExitBridge
open Percolator.Verify.TypedInsResolvedExitCommitReadback Percolator.Verify.TypedAdlSafety

private theorem resolved_payout_from_traces {w : TypedWorld} {t : Tracking w}
    {a pre postRes b : Snapshot t} {debtLog : List DebtStepRec}
    {req burn xCap pay : Nat}
    (goodA : a.nav.Good) (goodPre : pre.nav.Good) (hReqPos : 0 < req)
    (actA : acctMktStatus a.nav.market ≠ STATUS_RESOLVED)
    (actPre : acctMktStatus pre.nav.market ≠ STATUS_RESOLVED)
    (hCap : xCap = req * ((acctMktInsurance a.nav.market).toNat +
      (acctMktInsFronted a.nav.market).toNat) / a.nav.insuranceShares)
    (insPreTr : InsPoolTrace t.cap a.nav.insurance pre.nav.insurance)
    (hShPostRes : postRes.nav.insuranceShares = pre.nav.insuranceShares)
    (hStPostRes : acctMktStatus postRes.nav.market = STATUS_RESOLVED)
    (hFrPostRes : acctMktInsFronted postRes.nav.market = 0)
    (hInsNondec : (acctMktInsurance pre.nav.market).toNat ≤
      (acctMktInsurance postRes.nav.market).toNat)
    (hDebtTot : (acctMktInsFronted pre.nav.market).toNat ≤ traceTotalDebt debtLog t.key)
    (hDebtNoSat : (∀ r ∈ debtLog, AllActiveNoSatLoss w.progId r.pre) →
      (acctMktInsFronted pre.nav.market).toNat ≤ traceUncoveredDebt debtLog t.key)
    (insPostTr : InsPoolTrace t.cap postRes.nav.insurance b.nav.insurance)
    (hProLe : proratedClaimPayout burn (acctMktInsurance b.nav.market).toNat
      b.nav.insuranceShares xCap req ≤ pay) :
    let sPre := pre.nav.insuranceShares
    acctMktStatus b.nav.market = STATUS_RESOLVED ∧
    acctMktInsFronted b.nav.market = 0 ∧
    burn * xCap / req - ceilDivN (burn * traceTotalDebt debtLog t.key) sPre ≤ pay ∧
    (burn = req → xCap - ceilDivN (burn * traceTotalDebt debtLog t.key) sPre ≤ pay) ∧
    ((∀ r ∈ debtLog, AllActiveNoSatLoss w.progId r.pre) →
      burn * xCap / req - ceilDivN (burn * traceUncoveredDebt debtLog t.key) sPre ≤ pay ∧
      (burn = req → xCap - ceilDivN (burn * traceUncoveredDebt debtLog t.key) sPre ≤ pay) ∧
      (traceUncoveredDebt debtLog t.key = 0 →
        burn * xCap / req ≤ pay ∧ (burn = req → xCap ≤ pay))) := by
  intro sPre
  have insPreF : InsPoolTrace t.cap
      ((acctMktInsurance a.nav.market).toNat, (acctMktInsFronted a.nav.market).toNat,
        a.nav.insuranceShares, false)
      ((acctMktInsurance pre.nav.market).toNat, (acctMktInsFronted pre.nav.market).toNat,
        sPre, false) := by
    simpa only [PoolNavState.insurance, decide_eq_false actA, decide_eq_false actPre] using insPreTr
  have hPreNav : ((acctMktInsurance a.nav.market).toNat + (acctMktInsFronted a.nav.market).toNat) *
      sPre ≤ ((acctMktInsurance pre.nav.market).toNat +
        (acctMktInsFronted pre.nav.market).toNat) * a.nav.insuranceShares :=
    ins_unresolved_ratio goodA.2.2.1 insPreF
  have insPostT : InsPoolTrace t.cap
      ((acctMktInsurance postRes.nav.market).toNat, 0, sPre, true) b.nav.insurance := by
    have hFr0Nat : (acctMktInsFronted postRes.nav.market).toNat = 0 := by
      rw [hFrPostRes]
      rfl
    simpa only [PoolNavState.insurance, hFr0Nat, hShPostRes, decide_eq_true hStPostRes] using insPostTr
  obtain ⟨hF1ZeroNat, hStBDec, hS1Pos, hPostRatio⟩ :=
    insPoolTrace_resolved_cash_ratio goodPre.2.2.1 insPostT
  have hStB : acctMktStatus b.nav.market = STATUS_RESOLVED := of_decide_eq_true hStBDec
  have hFrB : acctMktInsFronted b.nav.market = 0 :=
    UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hF1ZeroNat)
  have hRatioTot : ((acctMktInsurance a.nav.market).toNat + (acctMktInsFronted a.nav.market).toNat) *
      sPre ≤ ((acctMktInsurance postRes.nav.market).toNat + traceTotalDebt debtLog t.key) *
        a.nav.insuranceShares :=
    Nat.le_trans hPreNav (Nat.mul_le_mul_right _ (Nat.add_le_add hInsNondec hDebtTot))
  obtain ⟨hBndTot, hFullTot, _⟩ := prorated_cap_le_resolved_payout_plus_loss
    hReqPos goodA.2.2.1 goodPre.2.2.1 hS1Pos hCap hRatioTot hPostRatio hProLe
  refine ⟨hStB, hFrB, hBndTot, hFullTot, fun hNoSat => ?_⟩
  have hRatioU : ((acctMktInsurance a.nav.market).toNat + (acctMktInsFronted a.nav.market).toNat) *
      sPre ≤ ((acctMktInsurance postRes.nav.market).toNat + traceUncoveredDebt debtLog t.key) *
        a.nav.insuranceShares :=
    Nat.le_trans hPreNav (Nat.mul_le_mul_right _ (Nat.add_le_add hInsNondec (hDebtNoSat hNoSat)))
  exact prorated_cap_le_resolved_payout_plus_loss
    hReqPos goodA.2.2.1 goodPre.2.2.1 hS1Pos hCap hRatioU hPostRatio hProLe

/-- **Headline 1 (`ins_resolved_delayed_exit_end_to_end`):**
    End-to-end Insurance delayed exit on a **`STATUS_RESOLVED`** market with ZERO assumed
    `InsPoolTrace`, ZERO assumed `MarketDebtHistory`, ZERO `InsCrossTxSync`, and ZERO `actB`.
    Derives pre- and post-resolve `InsPoolTrace` from compiled `CompiledInsBufQueueTrace`s,
    derives fronted bad debt from clean `InitDex` genesis + `DebtChainTrace` + `Core.dispatch`
    Op 16 (`ResolveMarket`), and connects directly to compiled `InsuranceModule.dispatch` Op 2
    (`Withdraw`) SPL token settlement. -/
theorem ins_resolved_delayed_exit_end_to_end (w : TypedWorld)
    {c0 c1 : AccountDb} {initSigners : List Pubkey} {mintKey payer : Pubkey}
    {debtLog : List DebtStepRec} {t : Tracking w}
    {cPre : Chain} {metasR metasRes metasW : List TxAccMeta} {sgR sgRes sgW : List Pubkey}
    {ixR ixRes ixW : ByteArray} {hCpiR : VerifyCpiHandler}
    {rInsKey rBufKey ownerKey : Pubkey} {a pre postRes b : Snapshot t}
    {preLog postLog : List (Snapshot t × Snapshot t)} {sRes : SvmState}
    {nR nRes nW : UInt64} {firstRes : AccountView}
    {poolR recR ownerR mktR ownerW dexW mktW destW mintW vaultW tokW percW : AccountView}
    {ixSliceR sliceRes ixSliceW : LeanSVM.ByteSlice} {progIdR progRes progIdW : Ptr}
    (genesis : CleanGenesis w c0 mintKey payer)
    (initStep : InitDexStep w c0 initSigners mintKey payer c1)
    (boundsR : AgaveTxBounds cPre metasR sgR ixR)
    (Hreq : ReqHyps (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) 0 ACC_MEM_LO
      poolR recR ownerR mktR ixSliceR progIdR)
    (hLiveReq : reqLive (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) poolR mktR = true)
    (hpeekR : peekPoolKind ACC_MEM_LO (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) =
      .ok 0 (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR))
    (hIxR : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) =
      .ok (nR, poolR, ixSliceR, progIdR) (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR))
    (hLenR : decide (ixSliceR.len ≥ 1) = true)
    (hopR : (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR).readU8 (ixSliceR.ptr + 0) = 4)
    (hPoolAt0R : (metasR[0]?).map TxAccMeta.key = some t.insPool)
    (hRecAt1R : (metasR[1]?).map TxAccMeta.key = some rInsKey)
    (hOwnAt2R : (metasR[2]?).map TxAccMeta.key = some ownerKey)
    (hMktAt3R : (metasR[3]?).map TxAccMeta.key = some t.key)
    (hCommitA : ∀ s1, InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) = .ok () s1 →
      a.chain = commitTx cPre metasR sgR s1)
    (goodA : a.nav.Good)
    (actA : acctMktStatus a.nav.market ≠ STATUS_RESOLVED)
    (preTrace : CompiledInsBufQueueTrace t rInsKey rBufKey a preLog pre)
    (actPre : acctMktStatus pre.nav.market ≠ STATUS_RESOLVED)
    (debtTr : DebtChainTrace w debtLog c1 pre.chain)
    (boundsRes : AgaveTxBounds pre.chain metasRes sgRes ixRes)
    (parseRes : LeanSVM.Input.parseIxOnly ACC_MEM_LO
      (serializeTx pre.chain metasRes sgRes ixRes w.progId) =
      .ok (nRes, firstRes, sliceRes, progRes)
        (serializeTx pre.chain metasRes sgRes ixRes w.progId))
    (lenRes : 1 ≤ sliceRes.len.toNat)
    (opRes : (serializeTx pre.chain metasRes sgRes ixRes w.progId).readU8 sliceRes.ptr = 16)
    (runRes : Core.dispatch ACC_MEM_LO (serializeTx pre.chain metasRes sgRes ixRes w.progId) =
      .ok () sRes)
    (hMktAt1Res : (metasRes[1]?).map TxAccMeta.key = some t.key)
    (hCommitRes : postRes.chain = commitTx pre.chain metasRes sgRes sRes)
    (postTrace : CompiledInsBufQueueTrace t rInsKey rBufKey postRes postLog b)
    (boundsW : AgaveTxBounds b.chain metasW sgW ixW) (hLenW10 : 10 ≤ metasW.length)
    (hPoolAt0W : (metasW[0]'(Nat.lt_of_lt_of_le (by decide) hLenW10)).key = t.insPool)
    (hRecAt1W : (metasW[1]'(Nat.lt_of_lt_of_le (by decide) hLenW10)).key = rInsKey)
    (hNd0W : ((txAccSpecs b.chain metasW sgW)[0]'(txAccSpecs_length b.chain metasW sgW ▸
      Nat.lt_of_lt_of_le (by decide) hLenW10)).isDup = false)
    (hNd1W : ((txAccSpecs b.chain metasW sgW)[1]'(txAccSpecs_length b.chain metasW sgW ▸
      Nat.lt_of_lt_of_le (by decide) hLenW10)).isDup = false)
    (hMatured : (cPre.slot + (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR).readU64
      (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat ≤ b.chain.slot.toNat)
    (hBurnLeReq : ((serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId).readU64
      (ixSliceW.ptr + 1)).toNat ≤
      ((serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR).readU64 (ixSliceR.ptr + 1)).toNat)
    (hopW : (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId).readU8
      (ixSliceW.ptr + 0) = 2)
    (Hw : DelayedReady (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
      (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0)
      (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1) ixSliceW →
      EndToEndPoolHyps 0 (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
        ACC_MEM_LO nW (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0)
        (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1) ownerW dexW mktW destW mintW
        vaultW tokW percW progIdW ixSliceW (acctMktInsurance b.nav.market))
    (kindByteW : (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId).readU8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0) +
        InsPoolOff.poolKind) = 0) :
    let sR := serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR
    let sW := serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId
    let poolW : AccountView := accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0
    let recW : AccountView := accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1
    let req := (sR.readU64 (ixSliceR.ptr + 1)).toNat
    let burn := (sW.readU64 (ixSliceW.ptr + 1)).toNat
    let i0 := (acctMktInsurance a.nav.market).toNat
    let f0 := (acctMktInsFronted a.nav.market).toNat
    let s0Sh := a.nav.insuranceShares
    let sPre := pre.nav.insuranceShares
    let i1 := (acctMktInsurance b.nav.market).toNat
    let s1Sh := b.nav.insuranceShares
    let xCap := req * (i0 + f0) / s0Sh
    let pay := wdPayNat sW ixSliceW poolW.dataPtr recW.dataPtr (acctMktInsurance b.nav.market)
    ∃ s1 sPost,
      InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 ∧
      a.chain = commitTx cPre metasR sgR s1 ∧
      ProtectedInsReceipt b.chain t.moduleId t.insPool rInsKey ownerKey
        (sR.readU64 (recR.dataPtr + InsRecOff.shares)).toNat req
        (cPre.slot + sR.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat
        xCap (sR.readU64 (recR.dataPtr + InsRecOff.lastDepositSlot)).toNat ∧
      acctMktStatus b.nav.market = STATUS_RESOLVED ∧
      acctMktInsFronted b.nav.market = 0 ∧
      0 < sPre ∧
      InsuranceModule.dispatch ACC_MEM_LO sW = .ok () sPost ∧
      sPost.readU64 (poolW.dataPtr + InsPoolOff.totalShares) =
        sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares) - sW.readU64 (ixSliceW.ptr + 1) ∧
      sPost.readU64 (recW.dataPtr + InsRecOff.shares) =
        sW.readU64 (recW.dataPtr + InsRecOff.shares) - sW.readU64 (ixSliceW.ptr + 1) ∧
      proratedClaimPayout burn i1 s1Sh xCap req ≤ pay ∧
      (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 →
        pay = proratedClaimPayout burn i1 s1Sh xCap req) ∧
      burn * xCap / req - ceilDivN (burn * traceTotalDebt debtLog t.key) sPre ≤ pay ∧
      (burn = req → xCap - ceilDivN (burn * traceTotalDebt debtLog t.key) sPre ≤ pay) ∧
      ((∀ r ∈ debtLog, AllActiveNoSatLoss w.progId r.pre) →
        burn * xCap / req - ceilDivN (burn * traceUncoveredDebt debtLog t.key) sPre ≤ pay ∧
        (burn = req → xCap - ceilDivN (burn * traceUncoveredDebt debtLog t.key) sPre ≤ pay) ∧
        (traceUncoveredDebt debtLog t.key = 0 →
          burn * xCap / req ≤ pay ∧ (burn = req → xCap ≤ pay))) ∧
      (0 < pay → ∃ payout : UInt64,
        payout.toNat = pay ∧
        splBalance sPost destW = splBalance sW destW + payout ∧
        splBalance sPost vaultW = splBalance sW vaultW - payout ∧
        sPost.readU64 (mktW.dataPtr + MktOff.insurance) =
          sW.readU64 (mktW.dataPtr + MktOff.insurance) - payout ∧
        (∃ destAcct,
          (commitTx b.chain metasW sgW sPost).accts (metasW[5]'(by omega)).key = some destAcct ∧
          (72 ≤ destAcct.data.size →
            byteArrayReadU64 destAcct.data 64 = splBalance sW destW + payout)) ∧
        (∃ vaultAcct,
          (commitTx b.chain metasW sgW sPost).accts (metasW[7]'(by omega)).key = some vaultAcct ∧
          (72 ≤ vaultAcct.data.size →
            byteArrayReadU64 vaultAcct.data 64 = splBalance sW vaultW - payout))) := by
  intro sR sW poolW recW req burn i0 f0 s0Sh sPre i1 s1Sh xCap pay
  obtain ⟨s1, hReqK, hPostR⟩ := handleRequestWithdrawK_exists Hreq
  have hDispR : InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 := by
    unfold InsuranceModule.dispatch
    rw [bind_run hIxR]
    refine bind_step (AbstractInsWithdrawExists.guard hLenR) ?_
    refine bind_step ((loadU8_ok_iff ixSliceR.ptr 0 4 sR sR).mpr ⟨hopR.symm, rfl⟩) ?_
    unfold handleRequestWithdraw
    exact bind_step hpeekR hReqK
  have hACh : a.chain = commitTx cPre metasR sgR s1 := hCommitA s1 hDispR
  obtain ⟨hProtA, hFrA⟩ := commit_request_protected_receipt boundsR Hreq hReqK hPostR
    hPoolAt0R hRecAt1R hOwnAt2R
  rw [← hACh] at hProtA hFrA
  have ⟨ra, hRaGet, _, hRaSz, hRaMag, _⟩ := hProtA
  obtain ⟨hS0Eq, hI0Eq, hF0Eq⟩ := preReq_ins_mkt_reads boundsR Hreq hFrA
    hPoolAt0R hMktAt3R ⟨ra, hRaGet, hRaSz⟩
  have hCapEq : (reqCap sR 0 poolR mktR ixSliceR).toNat = xCap := by
    have hNavEq : (reqNav sR 0 poolR mktR).toNat = i0 + f0 := by
      unfold reqNav
      rw [hLiveReq]
      simp only [↓reduceIte, beq_self_eq_true]
      rw [u64_add_toNat_noWrap (Hreq.fitNav hLiveReq rfl), hI0Eq, hF0Eq]
    unfold reqCap
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt Hreq.fitCap, hNavEq, hS0Eq]
  rw [hCapEq] at hProtA
  obtain ⟨goodPre, hRecPre, _, _, insPreTr, _, _⟩ := compiled_ins_buf_queue_summary preTrace goodA
  obtain ⟨goodPostRes, ⟨ra', hRa'Get, hRa'Own, hRa'Data⟩, hShPostRes, hStPostRes, hFrPostRes,
      hInsNondec, hDebtTot, hDebtNoSat⟩ :=
    resolveMarket_commit_post_facts w genesis initStep debtTr goodPre boundsRes parseRes lenRes
      opRes runRes hMktAt1Res hCommitRes (hRecPre.trans hRaGet) hRaMag
  obtain ⟨goodB, hRecB, _, _, insPostTr, _, _⟩ := compiled_ins_buf_queue_summary postTrace goodPostRes
  have hProtB := protectedInsReceipt_of_owner_data_eq hProtA hRaGet (hRecB.trans hRa'Get)
    hRa'Own hRa'Data
  have hReqPos : 0 < req := UInt64.lt_iff_toNat_lt.mp (by simpa using Hreq.reqPos : (0 : UInt64) < _)
  obtain ⟨hPendW, _, hCapW, hReadyW⟩ := withdraw_receipt_reads_and_ready (coreId := w.progId)
    (poolW := poolW) (ixSlice := ixSliceW) boundsW hProtB (by omega) hRecAt1W hNd1W
    hReqPos (UInt64.toNat_lt _) (UInt64.toNat_lt _) (hCapEq ▸ UInt64.toNat_lt _) hMatured hBurnLeReq
  have hE2E := Hw hReadyW
  obtain ⟨sPost, hDispW, _, hTotW, hShW, hPayW⟩ :=
    ins_withdraw_dispatch_end_to_end hE2E kindByteW hopW
  have hPoolTotW : (sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares)).toNat = s1Sh := by
    obtain ⟨pB, hpB, _, hpSz, _, _, _, _, hpSh⟩ := b.bound.insurancePool
    rw [serializeLinkedInsTx_readU64]
    exact (congrArg UInt64.toNat (ChainLiveness.serializeTx_slot_readU64_at b.chain metasW sgW ixW
      t.moduleId boundsW (by omega) hNd0W (hPoolAt0W.symm ▸ hpB) InsPoolOff.totalShares
      (by change 168 ≤ pB.data.size at hpSz
          change 16 + 8 ≤ pB.data.size
          omega))).trans hpSh
  have hPendPosW : 0 < (sW.readU64 (recW.dataPtr + InsRecOff.pendingWithdrawShares)).toNat := by
    rw [hPendW]
    exact hReqPos
  have hBurnLeW : (sW.readU64 (ixSliceW.ptr + 1)).toNat ≤
      (sW.readU64 (recW.dataPtr + InsRecOff.pendingWithdrawShares)).toNat := by
    rw [hPendW]
    exact hBurnLeReq
  obtain ⟨hProLe, hProEq⟩ := wdPayNat_prorated_bounds (s := sW) (ix := ixSliceW)
    (pData := poolW.dataPtr) (rData := recW.dataPtr) (ins := acctMktInsurance b.nav.market)
    hPendPosW hBurnLeW
  rw [hPoolTotW, hCapW, hPendW] at hProLe hProEq
  obtain ⟨hStB, hFrB, hBndTot, hFullTot, hNoSatRes⟩ := resolved_payout_from_traces
    goodA goodPre hReqPos actA actPre rfl insPreTr hShPostRes hStPostRes hFrPostRes hInsNondec
    hDebtTot hDebtNoSat insPostTr hProLe
  have hSplCommit := commitTx_withdraw_spl_pay_lift boundsW hLenW10 hE2E hPayW
  exact ⟨s1, sPost, hDispR, hACh, hProtB, hStB, hFrB, goodPre.2.2.1,
    hDispW, hTotW, hShW, hProLe, hProEq, hBndTot, hFullTot, hNoSatRes, hSplCommit⟩

end Percolator.Verify.TypedInsResolvedExitEndToEnd

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitEndToEnd."
