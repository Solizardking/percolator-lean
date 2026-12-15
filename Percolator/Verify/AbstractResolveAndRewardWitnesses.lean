import Percolator.Verify.TypedResolveWinnerWitnessFixture
import Percolator.Verify.TypedRewardSinkWitnessPre
/-!
Concrete non-vacuity witnesses for Issue #166 (resolved winner Op 16 + Op 17) and Issue #147 (wSOL burn sink).
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractResolveAndRewardWitnesses
section ResolveWinnerWitness
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  Percolator.Verify.TypedChainComposition Percolator.Verify.TypedResolveFrontedDebt
  Percolator.Verify.TypedResolveWinnerHaircut Percolator.Verify.TypedResolveWinnerClaim
  Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedResolvedOp1617General
  Percolator.Verify.TypedResolvedSweepHelpers Percolator.Verify.TypedGeneralLiveness
  Percolator.Verify.TypedResolveWinnerWitnessFixture
local notation "mRd" => Market.readBytes
local notation "dRd" => Dex.readBytes
local notation "pRd" => PortfolioHeader.readBytes
local notation "sRd" => portfolioLayout.readSlotBytes
private theorem wChain_exec (pool : UInt64) (hPoolLe : pool.toNat ≤ 20)
    (hDF : DexPreFacts pool) (hMF : MktPreFacts pool) :
    ∃ (t16 t17 : SvmState) (m16 f17 : ChainAcct),
      Core.dispatch ACC_MEM_LO
        (serializeTx (wChain pool) (resolveMetas wDexKey wMktKey) [] resolveIx wPid) = .ok () t16 ∧
      let c1 := commitTx (wChain pool) (resolveMetas wDexKey wMktKey) [] t16
      c1.accts wMktKey = some m16 ∧ (mRd m16.data).resolvedNum = pool ∧ (mRd m16.data).resolvedDen = 20 ∧
      Core.dispatch ACC_MEM_LO (serializeTx c1 (op17Metas wDexKey wMktKey wPflKey) [] op17Ix wPid) = .ok () t17 ∧
      (commitTx c1 (op17Metas wDexKey wMktKey wPflKey) [] t17).accts wPflKey = some f17 ∧
      (pRd f17.data).capital = 100 + pool := by
  have hPF := wPflData_facts
  obtain ⟨hDSz, hDMag, hDCap0, hDRes0, hDIns0, hDBuf0, hDRew0⟩ := hDF
  obtain ⟨hMSz, hMMag0, hMDex0, hMSt0, hMId0, hMOl, hMOs, hMRl, hMRs, hMAct,
    hMRp0, hMTot0, _, hMIns0, hMBuf0, hMRew0⟩ := hMF
  obtain ⟨t16, hRun16, d1, m1, hd1, hm1, hd1O, hm1O, hd1S, hm1S, hRdD1, hRdM1⟩ :=
    op16_resolveMarket_constructive (wChain pool) wPid wDexKey wMktKey (wDexAcct pool) (wMktAcct pool)
      (by decide) (by simp [wChain]) (by simp [wChain, show wMktKey ≠ wDexKey by decide])
      rfl rfl hDSz hMSz hDMag hMMag0 hMDex0 hMSt0 hMOl hMOs hMRl hMRs hMAct
      (by change (mRd (wMktData pool)).totalPosPnl ≠ 0
          rw [hMTot0]
          decide) (wChain_bounds16 pool hDSz hMSz)
  dsimp only [wDexAcct, wMktAcct] at hRdD1 hRdM1
  let c1 := commitTx (wChain pool) (resolveMetas wDexKey wMktKey) [] t16
  have hf1 : c1.accts wPflKey = some wPflAcct := by
    rw [show c1.accts wPflKey = _ from commitTx_not_writable_eq _ _ _ _ (by decide)]
    simp [wChain, show wPflKey ≠ wDexKey by decide, show wPflKey ≠ wMktKey by decide]
  have hB17 := wChain_bounds17 c1 d1 m1 wPflAcct hd1 hm1 hf1 (hd1S.trans hDSz) (hm1S.trans hMSz) hPF.1
    fun k hk1 hk2 hk3 => by
      change (commitTx (wChain pool) (resolveMetas wDexKey wMktKey) [] t16).accts k = none
      rw [commitTx_not_writable_eq _ _ _ _ (by simp [resolveMetas, metaIsWritable, hk1.symm, hk2.symm])]
      simp [wChain, hk1, hk2, hk3]
  have hMin : min pool 20 = pool :=
    UInt64.toNat_inj.mp ((UInt64ArithAuto.toNat_min pool 20).trans (Nat.min_eq_left hPoolLe))
  have hM1Val : mRd m1.data =
      { mRd (wMktData pool) with
        status := STATUS_RESOLVED, resolvedNum := pool, resolvedDen := 20, insFronted := 0 } := by
    simpa only [hMRp0, hMTot0, hMin] using hRdM1
  have hPayVal : (sRd wPflAcct.data (0 : UInt64).toNat).posPnl.toNat *
      (mRd m1.data).resolvedNum.toNat / (mRd m1.data).resolvedDen.toNat = pool.toNat := by
    rw [hM1Val]
    change (sRd wPflData 0).posPnl.toNat * pool.toNat / 20 = pool.toNat
    rw [hPF.2.2.2.2.2.2.2.2.2]
    exact (Nat.mul_comm 20 pool.toNat).symm ▸ Nat.mul_div_cancel pool.toNat (by decide)
  have hMSt : (mRd m1.data).status = STATUS_RESOLVED := by rw [hM1Val]
  have hMDen : (mRd m1.data).resolvedDen = 20 := by rw [hM1Val]
  have hDRes : (dRd d1.data).totalResidual = pool := by rw [hRdD1, hDRes0]
  have hDCap : (dRd d1.data).totalCapital = 100 := by rw [hRdD1, hDCap0]
  have hMRp : (mRd m1.data).realizedPool = pool := by rw [hM1Val, hMRp0]
  have hPflCap : (pRd wPflAcct.data).capital = 100 := hPF.2.2.2.1
  have h100 : (100 : UInt64).toNat = 100 := rfl
  obtain ⟨t17, hRun17, ⟨_, _, f17, _, _, hf17, _, _, _, _, _, _, _, _, _, _, _, _, hCap17⟩, _⟩ :=
    op17_claimResolved_final_general c1 wPid wDexKey wMktKey wPflKey d1 m1 wPflAcct hB17 (by decide)
      hd1 hm1 hf1 ⟨hd1O, hm1O, rfl⟩ ⟨hd1S.trans hDSz, hm1S.trans hMSz, hPF.1⟩
      ⟨hRdD1.symm ▸ hDMag, hM1Val.symm ▸ hMMag0, hPF.2.1⟩ ⟨hM1Val.symm ▸ hMDex0, hPF.2.2.1⟩
      hMSt 0 (by decide) (fun _ hj => absurd hj (Nat.not_lt_zero _))
      ⟨hPF.2.2.2.2.1, hPF.2.2.2.2.2.1.trans (by simp [hM1Val, hMId0]), hPF.2.2.2.2.2.2.1,
       hPF.2.2.2.2.2.2.2.1, hPF.2.2.2.2.2.2.2.2.1,
       by change 0 < (sRd wPflData 0).posPnl.toNat
          rw [hPF.2.2.2.2.2.2.2.2.2]
          decide⟩
      (hMDen.symm ▸ by decide) (hPayVal.symm ▸ UInt64.toNat_lt pool)
      (hPayVal.symm ▸ hMRp.symm ▸ Nat.le_refl _) (hPayVal.symm ▸ hDRes.symm ▸ Nat.le_refl _)
      (by rw [hPayVal, hPflCap, h100]
          omega)
      (by rw [hPayVal, hDCap, h100]
          omega)
      (hPF.2.2.2.2.2.2.2.2.2.trans (by simp [hM1Val, hMTot0]))
      ⟨hMRp.symm ▸ hDRes.symm ▸ Nat.le_refl _, hM1Val.symm ▸ hRdD1.symm ▸ hMIns0.symm ▸ hDIns0.symm ▸ Nat.le_refl _,
       hM1Val.symm ▸ hRdD1.symm ▸ hMBuf0.symm ▸ hDBuf0.symm ▸ Nat.le_refl _,
       hM1Val.symm ▸ hRdD1.symm ▸ hMIns0.symm ▸ hMBuf0.symm ▸ hMRew0.symm ▸ hDIns0.symm ▸ hDBuf0.symm ▸
         hDRew0.symm ▸ Nat.le_refl _,
       by rw [hDRes, hRdD1, hDIns0, hDBuf0, hDRew0]
          have : (0 : UInt64).toNat = 0 := rfl
          omega⟩
  refine ⟨t16, t17, m1, f17, hRun16, hm1, by rw [hM1Val], hMDen, hRun17, hf17, ?_⟩
  rw [hCap17, hPayVal, hPflCap, UInt64.ofNat_toNat]
private abbrev WinnerWitnessPost (pool cap : UInt64) (u : Nat) : Prop :=
  MarketDebtHistory (wChain pool) wPid (fun _ => []) (fun _ => u) ∧
  ∃ (t16 t17 : SvmState) (m16 f17 : ChainAcct),
    Core.dispatch ACC_MEM_LO (serializeTx (wChain pool) (resolveMetas wDexKey wMktKey) [] resolveIx wPid) = .ok () t16 ∧
    let c1 := commitTx (wChain pool) (resolveMetas wDexKey wMktKey) [] t16
    c1.accts wMktKey = some m16 ∧ (mRd m16.data).resolvedNum = pool ∧ (mRd m16.data).resolvedDen = 20 ∧
    Core.dispatch ACC_MEM_LO (serializeTx c1 (op17Metas wDexKey wMktKey wPflKey) [] op17Ix wPid) = .ok () t17 ∧
    (commitTx c1 (op17Metas wDexKey wMktKey wPflKey) [] t17).accts wPflKey = some f17 ∧
    (pRd f17.data).capital = cap
theorem concrete_zero_debt_full_payout_witness : WinnerWitnessPost 20 120 0 :=
  ⟨wChain_debtHistory 20 0 wDexData20_facts wMktData20_facts (by decide),
    wChain_exec 20 (by decide) wDexData20_facts wMktData20_facts⟩
theorem concrete_nonzero_debt_haircut_witness : WinnerWitnessPost 15 115 5 :=
  ⟨wChain_debtHistory 15 5 wDexData15_facts wMktData15_facts (by decide),
    wChain_exec 15 (by decide) wDexData15_facts wMktData15_facts⟩
end ResolveWinnerWitness
section RewardSinkWitness
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
  LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto Percolator
  Percolator.RewardModule Percolator.Verify.TypedRewardAccountDbTrace Percolator.Verify.TypedRewardAccountDbComplete
  Percolator.Verify.TypedRewardAccountDbOpPres Percolator.Verify.TypedRewardTraceInv
  Percolator.Verify.TypedRewardAccountDbClosureFinal Percolator.Verify.TypedRewardSettleAndTrace
  Percolator.Verify.TypedRewardSinkPre Percolator.Verify.TypedRewardSinkReachable
  Percolator.Verify.TypedRewardSinkFixture Percolator.Verify.TypedRewardSinkWitnessSetup
  Percolator.Verify.TypedRewardSinkWitnessPre
local notation "vCfg" => AccountView.dataPtr (wView wCfgKey)
local notation "vEp" => AccountView.dataPtr (wView wEpKey)
local notation "vEsc" => AccountView.dataPtr (wView wEscKey)
private theorem wState_facts :
    wS.readU8 (vCfg + RewOff.burnMode) = 1 ∧ wS.readU64 (vCfg + RewOff.activeQuote) = 1000 ∧
    readPubkey wS (vCfg + RewOff.activeEpochAcc) = wEpKey ∧ readPubkey wS (vCfg + RewOff.targetEscrow) = wEscKey ∧
    readPubkey wS (vCfg + RewOff.targetMint) = wMintKey ∧
    readPubkey wS (vCfg + RewOff.targetTokProg) = splTokenProgId ∧
    wS.readU32 (vCfg + RewOff.magic) = MAGIC_REWARD ∧ wS.readU64 (vEp + EpochOff.totalBids) = 100 ∧
    wS.readU64 (vEp + EpochOff.quotePot) = 1000 ∧ wS.readU64 (vEp + EpochOff.virtBids) = 100 ∧
    wS.readU64 (vEp + EpochOff.endSlot) = 1 ∧ wS.readU32 (vEp + EpochOff.magic) = MAGIC_EPOCH ∧
    readPubkey wS (vEp + EpochOff.cfg) = wCfgKey ∧ wS.readU64 (vEsc + SPL_TOKEN_AMOUNT_OFF) = 100 ∧
    wS.readU64 ((wPtr 6).dataPtr + SPL_TOKEN_AMOUNT_OFF) = 0 ∧ wS.readU32 (vEsc + 109) ≠ 0 := by
  simp only [wView_cfg, wView_ep, wView_esc, wReadU8 ⟨0, by decide⟩ wCfgKey RewOff.burnMode (wFitLt wSzCfg (by decide)),
    wReadU64 ⟨0, by decide⟩ wCfgKey RewOff.activeQuote (wFit wSzCfg (by decide)), wReadPk ⟨0, by decide⟩ wCfgKey
      RewOff.activeEpochAcc (wFit wSzCfg (by decide)), wReadPk ⟨0, by decide⟩ wCfgKey RewOff.targetEscrow
      (wFit wSzCfg (by decide)), wReadPk ⟨0, by decide⟩ wCfgKey RewOff.targetMint (wFit wSzCfg (by decide)),
    wReadPk ⟨0, by decide⟩ wCfgKey RewOff.targetTokProg (wFit wSzCfg (by decide)), wReadU32 ⟨0, by decide⟩ wCfgKey
      RewOff.magic (wFit wSzCfg (by decide)), wReadU64 ⟨1, by decide⟩ wEpKey EpochOff.totalBids
      (wFit wSzEp (by decide)), wReadU64 ⟨1, by decide⟩ wEpKey EpochOff.quotePot (wFit wSzEp (by decide)),
    wReadU64 ⟨1, by decide⟩ wEpKey EpochOff.virtBids (wFit wSzEp (by decide)), wReadU64 ⟨1, by decide⟩ wEpKey
      EpochOff.endSlot (wFit wSzEp (by decide)), wReadU32 ⟨1, by decide⟩ wEpKey EpochOff.magic (wFit wSzEp (by decide)),
    wReadPk ⟨1, by decide⟩ wEpKey EpochOff.cfg (wFit wSzEp (by decide)), wReadU64 ⟨3, by decide⟩ wEscKey
      SPL_TOKEN_AMOUNT_OFF (wFit wSzEsc (by decide)), wReadU64 ⟨6, by decide⟩ wSinkKey SPL_TOKEN_AMOUNT_OFF
      (wFit wSzSink (by decide)), wReadU32 ⟨3, by decide⟩ wEscKey 109 (wFit wSzEsc (by decide)), dbByte, dbPubkey,
    dbWord, show dbData wDb wCfgKey = wCfgData from wDb0_data_cfg, show dbData wDb wEpKey = wEpData from wDb0_data_ep,
    show dbData wDb wEscKey = wTokData wMintKey wAuth 100 1 from wDb0_data_esc,
    show dbData wDb wSinkKey = wTokData wMintKey wSinkKey 0 1 from wDb0_data_sink,
    wCfgData, wEpData, wTokData, byteArrayRead_wSparseBytes, wSparseReadU64, wSparseReadU32]
  decide
theorem completeRewardDbTrace_settleEpoch_liveness_wsol_sink_witness :
    CompleteRewardDbInv wAuth wLayout wDb0 ∧ CompleteRewardDbTrace wAuth wLayout wDb0 wLayout wDb ∧
    wS.readU8 (vCfg + RewOff.burnMode) = 1 ∧ wS.readU64 (vEp + EpochOff.totalBids) = 100 ∧
    ∃ w, RewardModule.dispatch ACC_MEM_LO wS = .ok () w ∧
      SettlePostNative (wView wCfgKey) (wView wEpKey) (wView wEscKey) (wPtr 4) (wPtr 6) wS w ∧
      (w.readU64 (vEp + EpochOff.quotePaid)).toNat = 500 ∧
      w.readU64 (vEsc + SPL_TOKEN_AMOUNT_OFF) = 0 ∧ w.readU64 ((wPtr 6).dataPtr + SPL_TOKEN_AMOUNT_OFF) = 100 ∧
      w.readU64 (wView wEscKey + 72) = 2039280 ∧ w.readU64 (wPtr 6 + 72) = 2039380 := by
  obtain ⟨hBurnMode, hActQ, hActEp, hTgtEsc, hTgtMint, hTgtTok, hCfgMag,
    hTotBids, hPot, hVirt, hEnd, hEpMag, hEpCfg, hEscBal, hSinkBal, hNative⟩ := wState_facts
  have hPid : readPubkey wS wB.progIdPtr = wProg :=
    wSer_eq ▸ serializeTx_progId_eq wDb wTx.metas wTx.signers wTx.ix wProg wSetup.bounds
  have hEscLam : wS.readU64 (wView wEscKey + 72) = 2039380 := by
    rw [wView_esc, wL ⟨3, by decide⟩ wEscKey]
    simp [Chain.acctOrEmpty, wDb, wDb0, wAcct, wEscKey, wRcKey, wEpKey, wCfgKey, wk]
  have hSinkLam : wS.readU64 (wPtr 6 + 72) = 2039280 := by
    rw [wL ⟨6, by decide⟩ wSinkKey]
    simp [Chain.acctOrEmpty, wDb, wDb0, wAcct, wSinkKey, wEscKey, wRcKey, wEpKey, wCfgKey, wk]
  have hReq : VerifiedSettleRequest wS (wView wCfgKey) (wView wEpKey) (wView wEscKey) (wPtr 4) (wPtr 5) :=
    ⟨by simp [hActQ], decide_eq_true ((wView_ep ▸ wK ⟨1, by decide⟩ wEpKey).trans hActEp.symm),
     by simp [hEnd, show wS.slot = 1 from rfl],
     decide_eq_true ((wView_esc ▸ wK ⟨3, by decide⟩ wEscKey).trans hTgtEsc.symm),
     decide_eq_true ((wK ⟨4, by decide⟩ wMintKey).trans hTgtMint.symm),
     decide_eq_true ((wK ⟨5, by decide⟩ splTokenProgId).trans hTgtTok.symm),
     ⟨by decide, by decide⟩, by decide, by simp [hVirt], by simp [hTotBids, hVirt]⟩
  let hDisp : DispatchAt ACC_MEM_LO wS (wView wCfgKey) 3 := by
    refine ⟨9, ixSlice wB, wB.progIdPtr, wSer_eq ▸ wView_cfg ▸ parseIxOnly_ok wB, by decide, ?_⟩
    rw [wSer_eq]
    have hix := readIxByte wB 0 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at hix
    rw [hix]
    decide
  have hGuards : SettleGuards wS hDisp.n (wView wCfgKey) (wView wEpKey) (wPtr 2)
      (wView wEscKey) (wPtr 4) (wPtr 5) hDisp.pid := by
    refine ⟨by decide, wView_cfg ▸ wNdMarker ⟨0, by decide⟩, wView_ep ▸ wNdMarker ⟨1, by decide⟩,
      wNdMarker ⟨2, by decide⟩, wView_esc ▸ wNdMarker ⟨3, by decide⟩, wNdMarker ⟨4, by decide⟩,
      wNdMarker ⟨5, by decide⟩, wView_cfg ▸ wWritable ⟨0, by decide⟩ (by decide),
      wView_ep ▸ wWritable ⟨1, by decide⟩ (by decide), ?_,
      by rw [wView_cfg, wSz ⟨0, by decide⟩ wCfgKey, wSzCfg]
         rfl,
      by simp [hCfgMag], ?_,
      by rw [wView_ep, wSz ⟨1, by decide⟩ wEpKey, wSzEp]
         rfl,
      by simp [hEpMag],
      by rw [wView_cfg, wView_ep,
           show readPubkey wS (wPtr 0).keyPtr = wCfgKey from wK ⟨0, by decide⟩ wCfgKey,
           wReadPk ⟨1, by decide⟩ wEpKey EpochOff.cfg (wFit wSzEp (by decide))]
         simp only [dbPubkey, dbWord, show dbData wDb wEpKey = wEpData from wDb0_data_ep,
           wEpData, wSparseReadU64, wSparseReadU32]
         decide⟩
    · rw [show hDisp.pid = wB.progIdPtr from rfl, wView_cfg,
        show readPubkey wS (wPtr 0).ownerPtr = (wDb.acctOrEmpty wCfgKey).owner from wO ⟨0, by decide⟩ wCfgKey, hPid]
      simp [Chain.acctOrEmpty, wDb, wDb0, wAcct]
    · rw [show hDisp.pid = wB.progIdPtr from rfl, wView_ep,
        show readPubkey wS (wPtr 1).ownerPtr = (wDb.acctOrEmpty wEpKey).owner from wO ⟨1, by decide⟩ wEpKey, hPid]
      simp [Chain.acctOrEmpty, wDb, wDb0, wAcct, wEpKey, wCfgKey, wk]
  have hCs : (wView wCfgKey).nextCursor wS = .ok (wView wEpKey) wS ∧
      (wView wEpKey).nextCursor wS = .ok (wPtr 2) wS ∧ (wPtr 2).nextCursor wS = .ok (wView wEscKey) wS ∧
      (wView wEscKey).nextCursor wS = .ok (wPtr 4) wS ∧ (wPtr 4).nextCursor wS = .ok (wPtr 5) wS := by
    rw [wView_cfg, wView_ep, wView_esc, wSer_eq]
    exact ⟨wB.nextCursor_at (i := 0) (by decide), wB.nextCursor_at (i := 1) (by decide),
      wB.nextCursor_at (i := 2) (by decide), wB.nextCursor_at (i := 3) (by decide),
      wB.nextCursor_at (i := 4) (by decide)⟩
  obtain ⟨w, hRun, hPost⟩ := completeRewardDbTrace_settleEpoch_liveness_wsol_sink wPre wInv0 wTrace hReq hDisp
    hGuards hCs (by decide) (by rw [hTotBids]
                                decide)
    (by rw [show wLayout.cfgKey = wCfgKey from rfl, hBurnMode]
        decide) hNative
  rw [show wLayout.targetEscrowKey = wEscKey from rfl, show wLayout.cfgKey = wCfgKey from rfl] at hPost
  exact ⟨wInv0, wTrace, hBurnMode, hTotBids, w, hRun, hPost,
    by rw [hPost.2.1, hPot, hTotBids, hVirt]
       decide,
    by simp [hPost.2.2.2.2.2.2.2.2.2.2.1, hEscBal, hTotBids],
    by simp [hPost.2.2.2.2.2.2.2.2.2.2.2.1, hSinkBal, hTotBids],
    by simp [hPost.2.2.2.2.2.2.2.2.2.2.2.2.1, hEscLam, hTotBids],
    by simp [hPost.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSinkLam, hTotBids]⟩
end RewardSinkWitness
end Percolator.Verify.AbstractResolveAndRewardWitnesses
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveAndRewardWitnesses."
