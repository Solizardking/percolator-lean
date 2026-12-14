import Percolator.Verify.TypedInsDelayedExitBridge
import LeanSVM.Verify.Hygiene

/-!
# End-to-End Insurance Delayed Exit Across Arbitrary Other-Users Trace (Issue #148)

Closes Issue #148 Part 1 with ZERO `InsCrossTxSync`: composes compiled Op 4 (`RequestWithdraw`),
arbitrary compiled other-users `CompiledInsBufQueueTrace` (`#134`), and compiled Op 2 (`Withdraw`)
-> Core Op 9 -> SPL `TransferChecked`, proving exact SPL payout bounds (`payout ≥ exitCap` and
`payout = exitCap` on delayed pools under `f1 = 0`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitEndToEnd

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedInsQueueNiTrace Percolator.Verify.TypedInsRequestCloseExists
open Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedInsDelayedExitMath Percolator.Verify.TypedInsDelayedExitBridge

/-- Helper: connect pre-request pool shares and live market NAV to post-request `Snapshot`. -/
private theorem preReq_pool_mkt_reads {w : TypedWorld} {t : Tracking w} {cPre : Chain}
    {metasR : List TxAccMeta} {sgR : List Pubkey} {ixR : ByteArray} {hCpiR : VerifyCpiHandler}
    {kind : UInt8} {a : Snapshot t} {rKey : Pubkey} {poolR recR ownerR mktR : AccountView}
    {ixSlice : LeanSVM.ByteSlice} {progIdR : Ptr}
    (boundsR : AgaveTxBounds cPre metasR sgR ixR)
    (Hreq : ReqHyps (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) kind ACC_MEM_LO
      poolR recR ownerR mktR ixSlice progIdR)
    (hFr : AgaveAuto.AccountFrame cPre a.chain (fun k => k = rKey))
    (hPoolAt0 : (metasR[0]?).map TxAccMeta.key = some (if kind == 0 then t.insPool else t.bufPool))
    (hMktAt3 : (metasR[3]?).map TxAccMeta.key = some t.key)
    (hRecSz : ∃ ra, a.chain.accts rKey = some ra ∧ ra.data.size = InsRecOff.size.toNat) :
    let sR := serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR
    (sR.readU64 (poolR.dataPtr + InsPoolOff.totalShares)).toNat =
      (if kind == 0 then a.nav.insuranceShares else a.nav.buffer.totalShares) ∧
    (sR.readU64 (mktR.dataPtr + MktOff.insurance)).toNat = (acctMktInsurance a.nav.market).toNat ∧
    (sR.readU64 (mktR.dataPtr + MktOff.insFronted)).toNat = (acctMktInsFronted a.nav.market).toNat ∧
    (sR.readU64 (mktR.dataPtr + MktOff.buffer)).toNat = a.nav.buffer.cash := by
  intro sR
  have valid := serializeTxWithCpi_valid_input_of_bounds cPre metasR sgR ixR t.moduleId hCpiR boundsR
  obtain ⟨_, count, rfl, rfl, rfl, rfl, _, rfl, nd0, _, _, nd3⟩ := valid.parseStrict4_ok Hreq.parsed
  have hLen4 : 4 ≤ metasR.length := by simpa only [txAccSpecs_length] using count
  have h0 : 0 < metasR.length := by omega
  have h3 : 3 < metasR.length := by omega
  have hK0 : (metasR[0]'h0).key = (if kind == 0 then t.insPool else t.bufPool) := by
    simpa only [List.getElem?_eq_getElem h0, Option.map_some, Option.some.injEq] using hPoolAt0
  have hK3 : (metasR[3]'h3).key = t.key := by
    simpa only [List.getElem?_eq_getElem h3, Option.map_some, Option.some.injEq] using hMktAt3
  obtain ⟨ra, hRa, hRaSz⟩ := hRecSz
  have neRec {k : Pubkey} {acct : ChainAcct} (hk : a.chain.accts k = some acct)
      (hSz : acct.data.size ≠ InsRecOff.size.toNat) : k ≠ rKey := fun eq => by
    subst eq
    exact hSz ((congrArg (fun x : ChainAcct => x.data.size)
      (Option.some.inj (hk.symm.trans hRa))).trans hRaSz)
  have hMktNe : t.key ≠ rKey := neRec a.bound.market (by
    have hL := a.bound.live.2.1
    change a.nav.market.data.size = 464 at hL
    change a.nav.market.data.size ≠ 136
    omega)
  obtain ⟨mPre, hMPre, hMData⟩ := accountFrame_rev_data hFr hMktNe a.bound.market (by
    have hL := a.bound.live.2.1
    change a.nav.market.data.size = 464 at hL
    omega)
  have hMPreSz : mPre.data.size = 464 := by
    rw [hMData]
    exact a.bound.live.2.1
  let p0V : AccountView := accPtr ACC_MEM_LO (txAccSpecs cPre metasR sgR) 0
  let m3V : AccountView := accPtr ACC_MEM_LO (txAccSpecs cPre metasR sgR) 3
  have rdM (off : UInt64) (ho : off.toNat + 8 ≤ 464) :
      sR.readU64 (m3V.dataPtr + off) = byteArrayReadU64 a.nav.market.data off.toNat := by
    rw [serializeTxWithCpi_readU64]
    have h := ChainLiveness.serializeTx_slot_readU64_at cPre metasR sgR ixR t.moduleId boundsR h3
      nd3 (hK3.symm ▸ hMPre) off (by omega)
    exact h.trans (congrArg (fun d => byteArrayReadU64 d off.toNat) hMData)
  have hPoolRd {poolKey : Pubkey} {kB : UInt8} {sh : Nat} (hK0Eq : (metasR[0]'h0).key = poolKey)
      (hPB : PoolBound t a.chain poolKey kB a.nav.market sh) :
      (sR.readU64 (p0V.dataPtr + InsPoolOff.totalShares)).toNat = sh := by
    obtain ⟨pA, hpA, _, hpSz, _, _, _, _, hpSh⟩ := hPB
    have hPNe : poolKey ≠ rKey := neRec hpA (by
      change 168 ≤ pA.data.size at hpSz
      change pA.data.size ≠ 136
      omega)
    obtain ⟨pPre, hPPre, hPData⟩ := accountFrame_rev_data hFr hPNe hpA (by
      change 168 ≤ pA.data.size at hpSz
      omega)
    rw [serializeTxWithCpi_readU64]
    have h := ChainLiveness.serializeTx_slot_readU64_at cPre metasR sgR ixR t.moduleId boundsR h0
      nd0 (hK0Eq.symm ▸ hPPre) InsPoolOff.totalShares (by
        rw [hPData]
        change 168 ≤ pA.data.size at hpSz
        have : InsPoolOff.totalShares.toNat = 16 := rfl
        omega)
    exact (congrArg UInt64.toNat (h.trans (congrArg
      (fun d => byteArrayReadU64 d InsPoolOff.totalShares.toNat) hPData))).trans hpSh
  have hPoolTot : (sR.readU64 (p0V.dataPtr + InsPoolOff.totalShares)).toNat =
      (if kind == 0 then a.nav.insuranceShares else a.nav.buffer.totalShares) := by
    cases hk0 : (kind == 0)
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hK0 ⊢
      exact hPoolRd hK0 a.bound.bufferPool
    · simp only [hk0, ↓reduceIte] at hK0 ⊢
      exact hPoolRd hK0 a.bound.insurancePool
  refine ⟨hPoolTot, congrArg UInt64.toNat (rdM MktOff.insurance (by decide)),
    congrArg UInt64.toNat (rdM MktOff.insFronted (by decide)),
    (congrArg UInt64.toNat (rdM MktOff.buffer (by decide))).trans a.bound.cash.symm⟩

/-- **Headline 1 (`ins_delayed_exit_end_to_end`, ZERO `InsCrossTxSync`):**
    End-to-end Insurance (`kind = 0`) delayed exit across ANY compiled other-users trace
    (`CompiledInsBufQueueTrace`): Op 4 `RequestWithdraw` -> arbitrary other-users trace & delay
    -> Op 2 `Withdraw` (PDA-signed Core Op 9 -> SPL `TransferChecked`), discharging `DelayedReady`
    without `InsCrossTxSync` and proving exact SPL payout bounds (`payout ≥ exitCap` and
    `payout = exitCap` on delayed pools under full repayment `f1 = 0`). -/
theorem ins_delayed_exit_end_to_end {w : TypedWorld} {t : Tracking w}
    {cPre : Chain} {metasR metasW : List TxAccMeta} {sgR sgW : List Pubkey}
    {ixR ixW : ByteArray} {hCpiR : VerifyCpiHandler}
    {rInsKey rBufKey ownerKey : Pubkey} {a b : Snapshot t} {log : List (Snapshot t × Snapshot t)}
    {nR nW : UInt64} {poolR recR ownerR mktR ownerW dexW mktW destW mintW vaultW tokW percW : AccountView}
    {ixSliceR ixSliceW : LeanSVM.ByteSlice} {progIdR progIdW : Ptr}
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
    (trace : CompiledInsBufQueueTrace t rInsKey rBufKey a log b)
    (goodA : a.nav.Good)
    (actA : acctMktStatus a.nav.market ≠ STATUS_RESOLVED)
    (actB : acctMktStatus b.nav.market ≠ STATUS_RESOLVED)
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
    let i1 := (acctMktInsurance b.nav.market).toNat
    let f1 := (acctMktInsFronted b.nav.market).toNat
    let s1Sh := b.nav.insuranceShares
    let xCap := req * (i0 + f0) / s0Sh
    let pay := wdPayNat sW ixSliceW poolW.dataPtr recW.dataPtr (acctMktInsurance b.nav.market)
    ∃ s1 sPost,
      InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 ∧
      a.chain = commitTx cPre metasR sgR s1 ∧
      b.chain.accts rInsKey = a.chain.accts rInsKey ∧
      ProtectedInsReceipt b.chain t.moduleId t.insPool rInsKey ownerKey
        (sR.readU64 (recR.dataPtr + InsRecOff.shares)).toNat req
        (cPre.slot + sR.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat
        xCap (sR.readU64 (recR.dataPtr + InsRecOff.lastDepositSlot)).toNat ∧
      InsuranceModule.dispatch ACC_MEM_LO sW = .ok () sPost ∧
      sPost.readU64 (poolW.dataPtr + InsPoolOff.totalShares) =
        sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares) - sW.readU64 (ixSliceW.ptr + 1) ∧
      sPost.readU64 (recW.dataPtr + InsRecOff.shares) =
        sW.readU64 (recW.dataPtr + InsRecOff.shares) - sW.readU64 (ixSliceW.ptr + 1) ∧
      proratedClaimPayout burn i1 s1Sh xCap req ≤ pay ∧
      (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 →
        pay = proratedClaimPayout burn i1 s1Sh xCap req) ∧
      (f1 = 0 →
        burn * xCap / req ≤ pay ∧
        (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 →
          pay = burn * xCap / req) ∧
        (burn = req → xCap ≤ pay ∧
          (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 → pay = xCap))) ∧
      (NonIncreasingFronting log → proratedClaimPayout burn i0 s0Sh xCap req ≤ pay) ∧
      (t.cap ≤ 10000 → f1 * 10000 ≤ (i1 + f1) * t.cap →
        proratedClaimPayout burn ((10000 - t.cap) * (i0 + f0)) (10000 * s0Sh) xCap req ≤ pay) ∧
      (0 < pay → ∃ payout : UInt64,
        payout.toNat = pay ∧
        splBalance sPost destW = splBalance sW destW + payout ∧
        splBalance sPost vaultW = splBalance sW vaultW - payout ∧
        sPost.readU64 (mktW.dataPtr + MktOff.insurance) =
          sW.readU64 (mktW.dataPtr + MktOff.insurance) - payout) := by
  intro sR sW poolW recW req burn i0 f0 s0Sh i1 f1 s1Sh xCap pay
  obtain ⟨s1, hReqK, hPostR⟩ := handleRequestWithdrawK_exists Hreq
  have hDispR : InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 := by
    unfold InsuranceModule.dispatch
    rw [bind_run hIxR]
    refine bind_step (TypedInsWithdrawExists.guard hLenR) ?_
    refine bind_step ((loadU8_ok_iff ixSliceR.ptr 0 4 sR sR).mpr ⟨hopR.symm, rfl⟩) ?_
    unfold handleRequestWithdraw
    exact bind_step hpeekR hReqK
  have hACh : a.chain = commitTx cPre metasR sgR s1 := hCommitA s1 hDispR
  obtain ⟨hProtA, hFrA⟩ := commit_request_protected_receipt boundsR Hreq hReqK hPostR
    hPoolAt0R hRecAt1R hOwnAt2R
  rw [← hACh] at hProtA hFrA
  have ⟨ra, hRaGet, _, hRaSz, _⟩ := hProtA
  obtain ⟨hS0Eq, hI0Eq, hF0Eq, _⟩ := preReq_pool_mkt_reads boundsR Hreq hFrA
    hPoolAt0R hMktAt3R ⟨ra, hRaGet, hRaSz⟩
  simp only [beq_self_eq_true, ↓reduceIte] at hS0Eq
  have hCapEq : (reqCap sR 0 poolR mktR ixSliceR).toNat = xCap := by
    have hNavEq : (reqNav sR 0 poolR mktR).toNat = i0 + f0 := by
      unfold reqNav
      rw [hLiveReq]
      simp only [↓reduceIte, beq_self_eq_true]
      rw [u64_add_toNat_noWrap (Hreq.fitNav hLiveReq rfl), hI0Eq, hF0Eq]
    unfold reqCap
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt Hreq.fitCap, hNavEq, hS0Eq]
  rw [hCapEq] at hProtA
  obtain ⟨goodB, hRecEq, _, _, insTr, hNF, _⟩ := compiled_ins_buf_queue_summary trace goodA
  have hProtB := protectedInsReceipt_of_acct_eq hProtA hRecEq
  have hReqPos : 0 < req := UInt64.lt_iff_toNat_lt.mp (by simpa using Hreq.reqPos : (0 : UInt64) < _)
  obtain ⟨hPendW, _, hCapW, hReadyW⟩ := withdraw_receipt_reads_and_ready (coreId := w.progId)
    (poolW := poolW) (ixSlice := ixSliceW) boundsW hProtB (by omega) hRecAt1W hNd1W
    hReqPos (UInt64.toNat_lt _) (UInt64.toNat_lt _) (hCapEq ▸ UInt64.toNat_lt _) hMatured hBurnLeReq
  obtain ⟨sPost, hDispW, _, hTotW, hShW, hPayW⟩ :=
    ins_withdraw_dispatch_end_to_end (Hw hReadyW) kindByteW hopW
  have hPoolTotW : (sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares)).toNat = s1Sh := by
    obtain ⟨pB, hpB, _, hpSz, _, _, _, _, hpSh⟩ := b.bound.insurancePool
    rw [serializeLinkedInsTx_readU64]
    have h := ChainLiveness.serializeTx_slot_readU64_at b.chain metasW sgW ixW t.moduleId
      boundsW (by omega) hNd0W (hPoolAt0W.symm ▸ hpB) InsPoolOff.totalShares (by
        change 168 ≤ pB.data.size at hpSz
        have : InsPoolOff.totalShares.toNat = 16 := rfl
        omega)
    exact (congrArg UInt64.toNat h).trans hpSh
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
  have insF : InsPoolTrace t.cap (i0, f0, s0Sh, false) (i1, f1, s1Sh, false) := by
    simpa only [PoolNavState.insurance, decide_eq_false actA, decide_eq_false actB] using insTr
  refine ⟨s1, sPost, hDispR, hACh, hRecEq, hProtB, hDispW, hTotW, hShW, hProLe, hProEq, ?_, ?_, ?_, hPayW⟩
  · intro hF10
    have hRatio : (i0 + f0) * s1Sh ≤ i1 * s0Sh := by
      simpa only [hF10, Nat.add_zero] using ins_unresolved_ratio goodA.2.2.1 insF
    have hS1PosW : 0 < (sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares)).toNat := by
      rw [hPoolTotW]
      exact goodB.2.2.1
    have hRatW : (i0 + f0) * (sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares)).toNat ≤
        (acctMktInsurance b.nav.market).toNat * s0Sh := by
      rw [hPoolTotW]
      exact hRatio
    have hGc := wdPayNat_ge_cap_of_ratio (s := sW) (ix := ixSliceW) (pData := poolW.dataPtr)
      (rData := recW.dataPtr) (ins := acctMktInsurance b.nav.market) (nav0 := i0 + f0) (S0 := s0Sh)
      hPendPosW hBurnLeW goodA.2.2.1 hS1PosW hRatW (by rw [hCapW, hPendW])
    dsimp only at hGc
    rw [hCapW, hPendW] at hGc
    exact hGc
  · intro hNonInc
    exact Nat.le_trans (proratedClaimPayout_mono_of_ratio goodA.2.2.1 goodB.2.2.1 (hNF hNonInc)) hProLe
  · intro hCapLe hFC
    exact Nat.le_trans (insPoolTrace_fronting_floor_payout goodA.2.2.1 hCapLe hFC insF) hProLe

#print axioms ins_delayed_exit_end_to_end

end Percolator.Verify.TypedInsDelayedExitEndToEnd

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitEndToEnd."
