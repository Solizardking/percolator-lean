import Percolator.Verify.AbstractLiqMode1HeadlineB
namespace Percolator.Verify.AbstractLiqMode1HeadlineC
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
  Percolator.Verify.AbstractKernelInvPfl Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractLiqMode1Base
  Percolator.Verify.TypedLiqMeta Percolator.Verify.AbstractCoreExactRules Percolator.Verify.TypedOpenEquityKernels
  Percolator.Verify.TypedOpenSettleEquity Percolator.Verify.AbstractLiqMode1Helpers2
  Percolator.Verify.AbstractLiqMode1Exact Percolator.Verify.AbstractLiqMode1HeadlineA
  Percolator.Verify.AbstractLiqMode1HeadlineB
/-- **Issue #132 Deliverable 3 (compiled `handleLiquidate` mode-1 exactness):**
For every successful mode-1 `handleLiquidate` (partial `reqQty > 0` or full `reqQty = 0`,
arbitrary `liqFeeBps`): victim equity changes by `-liqFee`, keeper leg gains `rawClose` at
`entryK = kSide` with zero post-settle equity change, market OI/rawBasis/ADL are unchanged,
and every existential witness is tied directly to the compiled execution. -/
theorem handleLiquidate_mode1_exact {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) ∧
      SpanValid tokProg 88 ∧
      (∀ x, inSpanNat tokProg 88 x → ¬ inSpan (AccountView.dataPtr dex) Dex.size x ∧
        ¬ inSpan (AccountView.dataPtr mkt) Market.size x ∧ ¬ inSpan (AccountView.dataPtr victim) PflOff.size x) ∧
      (∀ n keeper, Input.numAccounts input s = .ok n s → 9 ≤ n → AccountView.nextCursor tokProg s = .ok keeper s →
        STACK_MEM_HI.toNat ≤ keeper.toNat ∧
        ∀ x, inSpanNat keeper 88 x → ¬ inSpan (AccountView.dataPtr dex) Dex.size x ∧
          ¬ inSpan (AccountView.dataPtr mkt) Market.size x ∧ ¬ inSpan (AccountView.dataPtr victim) PflOff.size x))
    (hMode1 : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode : UInt8),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      loadOptU8 slice.ptr slice.len 1 s = .ok mode s → mode = 1)
    (hKeepFrame : ∀ (dex mkt victim liqTok mint vault tokProg keeper owner : AccountView)
      (slice : LeanSVM.ByteSlice) (pid : Ptr) (n : UInt64) (sFee : SvmState),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      Input.numAccounts input s = .ok n s → 9 ≤ n → checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      AccountView.nextCursor tokProg s = .ok keeper s → AccountView.nextCursor tokProg sFee = .ok keeper sFee →
      AccountView.nextCursor keeper sFee = .ok owner sFee → AccountView.dataPtr mkt ≠ AccountView.dataPtr keeper →
      AccMemUnchanged s sFee keeper 88 →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) →
      TakerGuards dex victim keeper owner pid sFee →
      Mode1Frame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (AccountView.dataPtr keeper))
    (hCpiFrame : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView)
      (slice : LeanSVM.ByteSlice) (pid : Ptr) (n fee : UInt64) (dec bump : UInt8) (u sFee : SvmState),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      Input.numAccounts input s = .ok n s → 9 ≤ n → checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s →
      MemStackOr s u (PflFoot (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)) →
      MPq s u → StackRoom u 1600 →
      LeanSVM.CPI.tokenTransferCheckedSigned tokProg vault mint liqTok vault fee dec
        TAG_DEX_VAULT (AccountView.keyPtr dex) bump u = .ok () sFee →
      AccMemUnchanged u sFee tokProg 88 ∧
      ∀ keeper, AccountView.nextCursor tokProg s = .ok keeper s →
        AccMemUnchanged u sFee keeper 88 ∧
        (s.mem keeper = ABI.nonDupMarker → FeeCpiFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
            (AccountView.dataPtr victim) (AccountView.dataPtr keeper) u sFee))
    (hRun : handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg keeper owner : AccountView)
      (slice : LeanSVM.ByteSlice) (pid : Ptr) (side : UInt8)
      (n reqQty rawB slotIdx curSlot mid freshCtx liqFee rawClose keeperSlot : UInt64)
      (sIn sSettle sFresh sFeeIn sFee sKAlloc sKSet : SvmState),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s ∧
      Input.numAccounts input s = .ok n s ∧ loadOptU8 slice.ptr slice.len 1 s = .ok 1 s ∧
      loadOptU64 slice.ptr slice.len 2 s = .ok reqQty s ∧ Core.Kernels.getClockSlot s = .ok curSlot sIn ∧
      Market.get_marketId (AccountView.dataPtr mkt) sIn = .ok mid sIn ∧
      findLegLoop (AccountView.dataPtr victim) mid 0 sIn = .ok slotIdx sIn ∧
      side = (Leg.read s (legPtrAt (AccountView.dataPtr victim) slotIdx)).side ∧
      rawB = (Leg.read s (legPtrAt (AccountView.dataPtr victim) slotIdx)).rawBasis ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) slotIdx curSlot false sIn = .ok 0 sSettle ∧
      liqFreshCheck mkt victim tokProg pid n curSlot 1 sSettle = .ok freshCtx sFresh ∧
      liqFeePrep mkt (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).posPnl
        rawClose (rawB - rawClose) (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).cachedMm
        0 1 side sFresh = .ok liqFee sFeeIn ∧
      MemStackOr sSettle sFeeIn (fun _ => False) ∧ MPq s sFeeIn ∧
      liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) slotIdx)
        (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
      liqTail dex mkt victim tokProg pid n 0 1 side rawClose curSlot mid freshCtx slotIdx sFee = .ok () sPost ∧
      AccountView.nextCursor tokProg s = .ok keeper s ∧ AccountView.nextCursor keeper sFee = .ok owner sFee ∧
      findOrAllocLegSlot (AccountView.dataPtr keeper) (AccountView.keyPtr mkt) mid sFee = .ok keeperSlot sKAlloc ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr keeper) keeperSlot curSlot false sKAlloc = .ok 0 sKSet ∧
      Mode1LiqSummary (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr keeper) side
        reqQty rawB slotIdx liqFee rawClose s sSettle sPost keeperSlot sKSet := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx, curSlot,
    mid, sf, freshCtx, liqFee, _, _, _, sIn, sSettle, sFresh, sFeeIn, sFee, hPre⟩ :=
    mode1_prefix_exact hSp (fun _ _ _ _ _ _ _ _ _ hu hc hm hp => (hPF _ _ _ _ _ _ _ _ _ hu hc hm hp).1) hRun
  obtain ⟨rfl, rfl, rfl, hUnpack, hNum, hModeLd, hReqLd, hDMP, hMD, hPD, hVM, hiV, hClock, hMidL, hLoc, hSideIn,
    hRawIn, hInStk, hSettleRun, hFreshRun, hPrepRun, hFreshStk, hAllStep, hFeeStep, hMpqFeeIn,
    hTrig, hFeeEq, hFeeBound, hFeeRun, hTailRun⟩ := hPre
  obtain rfl : mode = 1 := hMode1 dex mkt victim liqTok mint vault tokProg slice pid mode hUnpack hModeLd
  obtain ⟨pfV, hTokV, hTokDisj, hKeepDisj⟩ :=
    hPF dex mkt victim liqTok mint vault tokProg slice pid hUnpack hDMP hMD hPD
  let d := AccountView.dataPtr dex
  let m := AccountView.dataPtr mkt
  let v := AccountView.dataPtr victim
  have hRmIn : StackRoom sIn 56 := hInStk.2.room_after (hSp.mono (by omega))
  obtain ⟨hVSetPort, hVSetLeg, hVSetAb, _, hVSetMkt, _, _, _⟩ :=
    settleAndRefreshLeg_equity pfV hiV hRmIn hSettleRun
  obtain rfl : sf = 0 := Decidable.byContradiction fun hz => Bool.noConfusion (hVSetAb hz)
  obtain ⟨hNine, keeper, owner, hCurTokFee, hCurKeepFee, hGuards, oiSide, hMode1Run⟩ :=
    liqTail_mode1_split dex mkt victim tokProg pid n 0 side _ curSlot mid freshCtx slotIdx hTailRun
  have hMktIn : Market.read sIn m = Market.read s m :=
    Market.read_eq_of_memStackOr pfV.vm hInStk.1 (fun _ _ bad => bad)
  have hVIn := equity_eq_of_memStackOr pfV.vp hiV hInStk.1 (fun _ _ bad => bad)
  have hSetToFeeIn : MemStackOr sSettle sFeeIn (fun _ => False) := hFreshStk.1.trans_same hFeeStep.2.1
  have hVFeeIn := equity_eq_of_memStackOr pfV.vp hiV hSetToFeeIn (fun _ _ bad => bad)
  have hMktFresh : Market.read sFresh m = Market.read sSettle m :=
    Market.read_eq_of_memStackOr pfV.vm hFreshStk.1 (fun _ _ bad => bad)
  have hMktFeeIn : Market.read sFeeIn m = Market.read sSettle m :=
    Market.read_eq_of_memStackOr pfV.vm hSetToFeeIn (fun _ _ bad => bad)
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m v slotIdx false
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctxVSet, _⟩, _⟩ :=
    settleAndRefreshLeg_spec pfV hiV curSlot false sIn sSettle 0 rfl rfl rfl rfl hRmIn hSF hRW hSettleRun
  have hMktMagicS : (Market.read s m).magic = MAGIC_MARKET := by
    have hD := hDMP
    unfold checkDMP AbstractTradeWire1.DMPChecks at hD
    iterate 4 obtain ⟨_, _, hD⟩ := SvmPeel.bind_pureM_ok hD
    obtain ⟨⟨_, _, hMag⟩, _⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok hD
    simpa only [Market.read, Market.magicOff, UInt64.add_zero, m, AccountView.dataPtr] using hMag
  have hVSetPres := AbstractTradeWire3.settleAndRefreshLeg_pres pfV hiV curSlot
    ((findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun bad => absurd (bad.1 ▸ hiV) (by decide)) hRmIn hSettleRun
  obtain ⟨hCurTokS, hFeeMkt, fr, hFeeVPort, hFeeVLeg, hFeeKHdr, hFeeKLegs, hFeeKPort, hRmFee⟩ :=
    feeStage pfV hiV hTokV hTokDisj (hKeepDisj n keeper hNum hNine)
      (fun a b c => hKeepFrame dex mkt victim liqTok mint vault tokProg keeper owner slice pid n sFee
        hUnpack hNum hNine hDMP hMD hPD a hCurTokFee hCurKeepFee b c pfV hGuards)
      (fun dec bump u => hCpiFrame dex mkt victim liqTok mint vault tokProg slice pid n liqFee dec bump u sFee
        hUnpack hNum hNine hDMP hMD hPD hVM)
      (((hInStk.1.weaken fun _ b => b.elim).trans_same ctxVSet.w).trans_same (hSetToFeeIn.weaken fun _ b => b.elim))
      ((congrArg Market.magic hMktFeeIn).trans
        (hVSetPres.2.1.1.trans ((congrArg Market.magic hMktIn).trans hMktMagicS))) hMpqFeeIn
      ((hAllStep.trans hFeeStep.1).room_after (hSp.mono (by omega))) hGuards hCurTokFee
      (congrArg PortfolioHeader.capital hVFeeIn.1) (congrArg Leg.lockedMm (hVFeeIn.2.1 slotIdx hiV))
      hFeeBound hFeeRun
  obtain ⟨keeperSlot, sKAlloc, sKSet, hKAlloc, hKSet, hRes, hRestVLeg⟩ := mode1Rest_exact fr hiV hRmFee hMode1Run
  have hMS : MktTradeFieldsEq (Market.read sSettle m) (Market.read s m) :=
    hVSetMkt.trans (hMktIn ▸ MktTradeFieldsEq.refl _)
  have hMktS : MktTradeFieldsEq (Market.read sFee m) (Market.read s m) := (hFeeMkt.trans hMktFeeIn) ▸ hMS
  have hMktBps : (Market.read sFresh m).liqFeeBps = (Market.read s m).liqFeeBps := by
    rw [hMktFresh]
    exact (congrArg (fun x => x.2.liqFeeBps) hVSetPres.2.1.2.2.2.2.2.2.1).trans (congrArg Market.liqFeeBps hMktIn)
  have hMktFrS : MktTradeFieldsEq (Market.read sFresh m) (Market.read s m) := hMktFresh ▸ hMS
  have hKLegEq := hFeeKLegs keeperSlot hRes.keeperSlotLt
  have hKLegEqS : legEquityState sFee keeper.dataPtr keeperSlot = legEquityState s keeper.dataPtr keeperSlot := by
    simp only [legEquityState, hFeeKHdr, hKLegEq]
  refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, keeper, owner, slice, pid, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, freshCtx, liqFee, _, keeperSlot, sIn, sSettle, sFresh, sFeeIn, sFee, sKAlloc, sKSet,
    hUnpack, hNum, hModeLd, hReqLd, hClock, hMidL, hLoc, hSideIn.trans (congrArg Leg.side (hVIn.2.1 slotIdx hiV)),
    hRawIn.trans (congrArg Leg.rawBasis (hVIn.2.1 slotIdx hiV)), hSettleRun, hFreshRun, hPrepRun,
    hSetToFeeIn, hMpqFeeIn, hFeeRun, hTailRun, hCurTokS, hCurKeepFee, hKAlloc, hKSet,
    hiV, hRes.keeperSlotLt, rfl, hTrig.resolve_left (by decide), ?_, ?_, ?_,
    hRes.victimPortEq.symm ▸ (hFeeVPort.trans hVFeeIn.2.2.1), hRestVLeg.symm ▸ (hFeeVLeg.trans hVFeeIn.2.2.2),
    hRes.mktUnchanged.trans hMktS, hRes.keeperSide, ?_, fun hValid => ?_,
    hRes.keeperPostSettlePortEq, hRes.keeperPostSettleLegEq,
    ⟨fun hA0 => hFeeKPort ▸ hKLegEq ▸ hRes.keeperEntrySettlePort.1 (hKLegEq.symm ▸ hA0),
      fun hAnz => (markSettle_congr hMktS).mp
        (hFeeKPort ▸ hKLegEq ▸ hRes.keeperEntrySettlePort.2 (hKLegEq.symm ▸ hAnz))⟩,
    ⟨fun hA0 => hFeeKHdr ▸ hRes.keeperEntrySettleLeg.1 (hKLegEq.symm ▸ hA0),
      fun hAnz => (markSettle_congr hMktS).mp
        (hKLegEqS ▸ hKLegEq ▸ hRes.keeperEntrySettleLeg.2 (hKLegEq.symm ▸ hAnz))⟩⟩
  · rw [hFeeEq]
    unfold sideEffQtyNat
    rw [hMktFrS.1, hMktFrS.2.1, hMktFrS.2.2.1, hMktFrS.2.2.2.1, hMktFrS.2.2.2.2.2.2.2.2, hMktBps]
  · rwa [hMktIn, hVIn.2.1 slotIdx hiV, hVIn.2.2.1] at hVSetPort
  · rwa [hMktIn, hVIn.2.1 slotIdx hiV, hVIn.2.2.2] at hVSetLeg
  · simpa only [hKLegEq] using hRes.keeperRawGain
  · rw [hRes.keeperEntryK (by simpa only [hKLegEq] using hValid), hMktS.2.2.2.2.2.2.1, hMktS.2.2.2.2.2.2.2.1]
end Percolator.Verify.AbstractLiqMode1HeadlineC
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMode1HeadlineC."
