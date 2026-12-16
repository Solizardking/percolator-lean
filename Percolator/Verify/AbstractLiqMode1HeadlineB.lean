import Percolator.Verify.AbstractLiqMode1HeadlineA
namespace Percolator.Verify.AbstractLiqMode1HeadlineB
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
  Percolator.Verify.AbstractKernelInvPfl Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractLiqMode1Base
  Percolator.Verify.TypedLiqMeta Percolator.Verify.AbstractCoreExactRules Percolator.Verify.TypedOpenEquityKernels
  Percolator.Verify.TypedOpenSettleEquity Percolator.Verify.AbstractLiqMode1Helpers2
  Percolator.Verify.AbstractLiqMode1Exact Percolator.Verify.AbstractLiqMode1HeadlineA
private theorem liqPostFresh_mode1_mpq (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8) (tail : SolanaM Unit)
    {s0 sPost : SvmState} (hSp : StackRoom s0 64) (hvm : SpanValid mkt.dataPtr Market.size)
    (h : liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap legLock legMm
      shortfall mode side tail s0 = .ok () sPost) :
    (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
    ∃ (liqFee : UInt64) (sFeeIn sFee : SvmState), StepOK s0 sFeeIn 56 ∧ MPq s0 sFeeIn ∧
      liqFeePrep mkt posPnl rawClose remRaw freeCap legLock legMm shortfall mode side s0 = .ok liqFee sFeeIn ∧
      liqFee.toNat = liqFeeExact (sideEffQtyNat (Market.read s0 mkt.dataPtr) side rawClose)
        (Market.read s0 mkt.dataPtr).markPrice.toNat (Market.read s0 mkt.dataPtr).liqFeeBps.toNat
        (freeCap.toNat + legLock.toNat) ∧ liqFee.toNat ≤ freeCap.toNat + legLock.toNat ∧
      liqFeeBlock dex.dataPtr victim.dataPtr lp freeCap legLock liqFee tokProg vault mint liqTok dex.keyPtr sFeeIn =
        .ok () sFee ∧ tail sFee = .ok () sPost := by
  replace h : (liqFeePrep mkt posPnl rawClose remRaw freeCap legLock legMm shortfall mode side >>= fun fee =>
      liqFeeBlock dex.dataPtr victim.dataPtr lp freeCap legLock fee tokProg vault mint liqTok dex.keyPtr >>=
        fun _ => tail) s0 = .ok () sPost := by
    unfold liqPostFresh at h
    unfold liqFeePrep
    simp only [liqFeeThen_eq, ite_bind_solana, bind_assoc, pure_bind] at h ⊢
    exact h
  obtain ⟨feeOut, sFeeIn0, hPrep, hAfterPrep⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, sFee0, hFee0, hTail0⟩ := (bind_ok_iff ..).mp hAfterPrep
  have hPrepOrig := hPrep
  unfold liqFeePrep at hPrep
  revert hSp
  svm_peel_body hPrep
  intro hSp
  have hAv := MathAuto.toNat_add_eq hadd
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hreq hreq_1
  have hTrig : 0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat :=
    hreq.imp UInt64.lt_iff_toNat_lt.mp fun hlt => by
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
  obtain ⟨closeEff, s1, hSEff, hPrep⟩ := (bind_ok_iff ..).mp hPrep
  have hEffVal : closeEff.toNat = sideEffQtyNat (Market.read s0 mkt.dataPtr) side rawClose := by
    unfold sideEffQty at hSEff
    replace hSEff := SvmPeel.bind_loadU64_ok (SvmPeel.bind_loadU64_ok hSEff)
    have hE := (effQtyCeil_spec (hSp.mono (by omega)) hSEff).1
    unfold sideEffQtyNat
    by_cases hl : side = SIDE_LONG
    all_goals simp only [hl, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hE ⊢
    all_goals exact hE
  have steps1 : StepOK s0 s1 8 ∧ MPq s0 s1 :=
    ⟨sideEffQty_stepOK _ _ _ _ (hSp.mono (by omega)) hSEff, MPq.of_pres (mp_sEff _ _ _) (pp_sEff _ _ _) hSEff⟩
  obtain ⟨notional, s2, hNot, hPrep⟩ := (bind_ok_iff ..).mp hPrep
  have hNotSp := mulDiv64Ceil_step (steps1.1.1.room_after (need := 8) (hSp.mono (by omega))) hNot
  have steps2 : StepOK s0 s2 (8 + 8) ∧ MPq s0 s2 :=
    ⟨steps1.1.trans hNotSp.2.2, steps1.2.trans (MPq.of_pres (SvmMetaPres.mdc _ _ _) (PrivPres.mdc _ _ _) hNot)⟩
  replace hPrep := bind_loadU64_ok hPrep
  have hBpsEq : s2.readU64 (mkt.dataPtr + Market.liqFeeBpsOff) = (Market.read s0 mkt.dataPtr).liqFeeBps :=
    congrArg Market.liqFeeBps (Market.read_eq_of_memStackOr hvm steps2.1.2.1 (fun _ _ b => b))
  obtain ⟨maxFee, s3, hMax, hPrep⟩ := (bind_ok_iff ..).mp hPrep
  have hMaxSp := mulDiv64_step (steps2.1.1.room_after (need := 8) (hSp.mono (by omega))) hMax
  have steps3 : StepOK s0 s3 (8 + 8 + 8) ∧ MPq s0 s3 :=
    ⟨steps2.1.trans hMaxSp.2.2, steps2.2.trans (MPq.of_pres (SvmMetaPres.md _ _ _) (PrivPres.md _ _ _) hMax)⟩
  have hFeeDef : (if maxFee < freeCap + legLock then maxFee else freeCap + legLock).toNat =
      liqFeeExact (sideEffQtyNat (Market.read s0 mkt.dataPtr) side rawClose)
        (Market.read s0 mkt.dataPtr).markPrice.toNat (Market.read s0 mkt.dataPtr).liqFeeBps.toNat
        (freeCap.toNat + legLock.toNat) := by
    have hM := minU_toNat maxFee (freeCap + legLock)
    unfold minU at hM
    rw [hM, hMaxSp.2.1, hNotSp.2.1, hEffVal, hBpsEq, hAv]
    rfl
  obtain ⟨sX, st, hP⟩ : ∃ sX, (StepOK s0 sX 56 ∧ MPq s0 sX) ∧ (pure (if maxFee < freeCap + legLock then maxFee
      else freeCap + legLock) : SolanaM UInt64) sX = .ok feeOut sFeeIn0 := by
    by_cases more : remRaw > 0
    all_goals simp only [more, ↓reduceIte] at hPrep
    case neg => exact ⟨_, ⟨steps3.1.mono (by decide), steps3.2⟩, hPrep⟩
    svm_peel_body hPrep
    obtain ⟨_, s4, h4, hP4⟩ := (bind_ok_iff ..).mp hPrep
    have steps4 : StepOK s0 s4 (8 + 8 + 8 + 8) ∧ MPq s0 s4 :=
      ⟨steps3.1.trans (effQtyCeil_spec (steps3.1.1.room_after (need := 8) (hSp.mono (by omega))) h4).2,
        steps3.2.trans (MPq.of_pres (mp_eqc _ _ _) (pp_eqc _ _ _) h4)⟩
    obtain ⟨_, s5, h5, hP5⟩ := (bind_ok_iff ..).mp hP4
    have steps5 : StepOK s0 s5 (8 + 8 + 8 + 8 + 8) ∧ MPq s0 s5 :=
      ⟨steps4.1.trans (legCloseCap_spec (steps4.1.1.room_after (need := 8) (hSp.mono (by omega))) h5).2,
        steps4.2.trans (MPq.of_pres (mp_lcc _ _ _) (pp_lcc _ _ _) h5)⟩
    obtain ⟨_, s6, h6, hP6⟩ := (bind_ok_iff ..).mp hP5
    have steps6 : StepOK s0 s6 (8 + 8 + 8 + 8 + 8 + 16) ∧ MPq s0 s6 :=
      ⟨steps5.1.trans (computeMarginWithAdlFloor_spec (steps5.1.1.room_after (need := 16) (hSp.mono (by omega))) h6).2,
        steps5.2.trans (MPq.of_pres (mp_cmaf _ _ _ _ _ _) (pp_cmaf _ _ _ _ _ _) h6)⟩
    obtain ⟨_, hP7⟩ := bind_checkedAdd64_ok hP6
    exact ⟨_, ⟨steps6.1.mono (by decide), steps6.2⟩, (bind_require_ok hP7).2⟩
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hP
  exact ⟨hTrig, _, _, sFee0, st.1, st.2, hPrepOrig, hFeeDef, hFeeDef ▸ Nat.min_le_right _ _, hFee0, hTail0⟩
theorem mode1_prefix_exact {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex mkt.dataPtr dex.keyPtr PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex victim.dataPtr dex.keyPtr PErr.dexMismatch s = .ok () s →
      PFrame dex.dataPtr mkt.dataPtr victim.dataPtr)
    (h : handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx liqFee cap close : UInt64) (L : Leg)
      (sIn sSettle sFresh sFeeIn sFee : SvmState),
      cap = (PortfolioHeader.read sSettle victim.dataPtr).capital ∧
      L = Leg.read sSettle (legPtrAt victim.dataPtr slotIdx) ∧
      close = liqRawClose shortfall cap L.lockedMm reqQty rawB ∧
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s ∧
      Input.numAccounts input s = .ok n s ∧ loadOptU8 slice.ptr slice.len 1 s = .ok mode s ∧
      loadOptU64 slice.ptr slice.len 2 s = .ok reqQty s ∧ checkDMP dex mkt victim pid s = .ok () s ∧
      Market.require_dex mkt.dataPtr dex.keyPtr PErr.dexMismatch s = .ok () s ∧
      PortfolioHeader.require_dex victim.dataPtr dex.keyPtr PErr.dexMismatch s = .ok () s ∧
      checkDexVaultAndMint dex.dataPtr mint vault tokProg s = .ok () s ∧ slotIdx.toNat < 8 ∧
      Core.Kernels.getClockSlot s = .ok curSlot sIn ∧ Market.get_marketId mkt.dataPtr sIn = .ok mid sIn ∧
      findLegLoop victim.dataPtr mid 0 sIn = .ok slotIdx sIn ∧
      side = (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).side ∧
      rawB = (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).rawBasis ∧ Stk s sIn 40 ∧
      settleAndRefreshLeg dex.dataPtr mkt.dataPtr victim.dataPtr slotIdx curSlot (mode == 0) sIn =
        .ok shortfall sSettle ∧
      liqFreshCheck mkt victim tokProg pid n curSlot mode sSettle = .ok freshCtx sFresh ∧
      liqFeePrep mkt L.posPnl close (rawB - close) cap L.lockedMm L.cachedMm shortfall mode side sFresh =
        .ok liqFee sFeeIn ∧
      Stk sSettle sFresh (48 + 192) ∧ StackStep s sFresh 336 ∧ StepOK sFresh sFeeIn 56 ∧ MPq s sFeeIn ∧
      (0 < shortfall.toNat ∨ legEquityState sSettle victim.dataPtr slotIdx < L.cachedMm.toNat) ∧
      liqFee.toNat = liqFeeExact (sideEffQtyNat (Market.read sFresh mkt.dataPtr) side close)
        (Market.read sFresh mkt.dataPtr).markPrice.toNat (Market.read sFresh mkt.dataPtr).liqFeeBps.toNat
        (cap.toNat + L.lockedMm.toNat) ∧
      liqFee.toNat ≤ cap.toNat + L.lockedMm.toNat ∧
      liqFeeBlock dex.dataPtr victim.dataPtr (legPtrAt victim.dataPtr slotIdx) cap L.lockedMm liqFee
        tokProg vault mint liqTok dex.keyPtr sFeeIn = .ok () sFee ∧
      liqTail dex mkt victim tokProg pid n shortfall mode side close curSlot mid freshCtx slotIdx sFee =
        .ok () sPost := by
  unfold handleLiquidate at h
  obtain ⟨⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩, hParse, h⟩ := bind_pureM_ok (liqUnpack_pure _) h
  obtain ⟨n, hn, h⟩ := bind_pureM_ok (PureM.numAccounts _) h
  obtain ⟨mode, hModeLd, h⟩ := bind_pureM_ok (loadOptU8_pure _ _ _) h
  obtain ⟨_, h⟩ := bind_require_ok h
  obtain ⟨reqQty, hReqLd, h⟩ := bind_pureM_ok (loadOptU64_pure _ _ _) h
  obtain ⟨⟨⟩, hDMP, h⟩ := bind_pureM_ok (checkDMP_pure dex mkt victim pid) h
  obtain ⟨⟨⟩, hMD, h⟩ := bind_pureM_ok (PureM.requireKeyEq _ _ _) h
  obtain ⟨⟨⟩, hPD, h⟩ := bind_pureM_ok (PureM.requireKeyEq _ _ _) h
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP hMD hPD
  obtain ⟨⟨⟩, hVM, h⟩ := bind_pureM_ok (vaultMint_pure _ _ _ _) h
  obtain ⟨⟨⟩, _, h⟩ := bind_pureM_ok (PureM.requireKeyNe _ _ _) h
  obtain ⟨_, h⟩ := bind_require_ok (bind_loadU8_ok h)
  obtain ⟨curSlot, sIn, hClock, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨cm, cs, _⟩ := getClockSlot_stk (hSp.mono (by omega)) hClock
  have hSpIn := cs.room_after (need := 2008) hSp
  obtain ⟨⟨⟩, _, h⟩ := bind_pureM_ok (oracleFresh_pure _ _) h
  obtain ⟨mid, hMidL, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨slotIdx, hLoc, h⟩ := bind_pureM_ok (findLegLoop_pureM _ _ _) h
  obtain ⟨hIndex, h⟩ := bind_require_ok h
  obtain ⟨⟨⟩, _, h⟩ := bind_pureM_ok (legRequireMarket_pure _ _ _) h
  obtain ⟨side, hSideL, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨rawB, hRawL, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, h⟩ := bind_require_ok h
  obtain ⟨-, h⟩ := bind_require_ok (bind_loadU64_ok h)
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
  obtain ⟨shortfall, sSettle, hSettle, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hStS⟩ := settle_keeps pf hi curSlot (mode == 0) (hSpIn.mono (by omega)) hSettle
  have hSpS := hStS.room_after (need := 1952) hSpIn
  unfold PortfolioHeader.get_capital Leg.get_lockedMm Leg.get_cachedMm Leg.get_posPnl at h
  svm_peel_ext_all h
  let cap := (PortfolioHeader.read sSettle victim.dataPtr).capital
  let leg := Leg.read sSettle (legPtrAt victim.dataPtr slotIdx)
  let close := liqRawClose shortfall cap leg.lockedMm reqQty rawB
  let tail ctx := liqPostFresh dex mkt victim liqTok mint vault tokProg (legPtrAt victim.dataPtr slotIdx) leg.posPnl
    close (rawB - close) cap leg.lockedMm leg.cachedMm shortfall mode side
    (liqTail dex mkt victim tokProg pid n shortfall mode side close curSlot mid ctx slotIdx)
  suffices joined : ∃ ctx u, liqFreshCheck mkt victim tokProg pid n curSlot mode sSettle = .ok ctx u ∧
      Stk sSettle u 240 ∧ MPq sSettle u ∧ tail ctx u = .ok () sPost by
    obtain ⟨ctx, u, hFreshRun, total, metadata, rest⟩ := joined
    have steps : StackStep s u 336 := (cs.trans (hStS.trans (k2 := 240) total.2)).mono (by decide)
    obtain ⟨hTrig, fee, feeIn, feeOut, mathStep, meta', hPrepRun, hFeeEq, hBound, hFeeRun, hTailRun⟩ :=
      liqPostFresh_mode1_mpq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (steps.room_after (hSp.mono (by decide))) pf.vm rest
    unfold Leg.get_side at hSideL
    unfold Leg.get_rawBasis at hRawL
    exact ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, ctx, fee, _, _, _, sIn, sSettle, u, feeIn, feeOut, rfl, rfl, rfl, hParse, hn,
      hModeLd, hReqLd, hDMP, hMD, hPD, hVM, hi, hClock, hMidL, hLoc, ((loadU8_ok_iff ..).mp hSideL).1,
      ((loadU64_ok_iff ..).mp hRawL).1, ⟨cm, cs⟩, hSettle, hFreshRun, hPrepRun, total, steps, mathStep,
      (((MPq.of_pres mp_clock pp_clock hClock).trans
        (MPq.of_pres (mp_settle _ _ _ _ _ _) (pp_settle _ _ _ _ _ _) hSettle)).trans metadata).trans meta',
      hTrig, hFeeEq, hBound, hFeeRun, hTailRun⟩
  have hFreshBind : (liqFreshCheck mkt victim tokProg pid n curSlot mode >>= fun ctx => tail ctx) sSettle =
      .ok () sPost := by
    unfold liqFreshCheck
    simp only [ite_bind_solana, bind_assoc, pure_bind] at h ⊢
    exact h
  obtain ⟨ctx0, u0, hFresh0, rest0⟩ := (bind_ok_iff ..).mp hFreshBind
  have hFreshCopy := hFresh0
  unfold liqFreshCheck at hFreshCopy
  svm_symexec +split hFreshCopy
  all_goals
    change (checkAllLegsFreshLoop victim.dataPtr freshCtx curSlot 0 false >>= fun _ => pure freshCtx) sSettle₈ =
      .ok ctx0 u0 at hFreshCopy
    obtain ⟨⟨⟩, u1, loop, hPure⟩ := (bind_ok_iff ..).mp hFreshCopy
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hPure
    have before : MPq sSettle sSettle₈ := by
      rw [hsSettle₈, hsSettle₇, hsSettle₆, hsSettle₅, hsSettle₄, hsSettle₃, hsSettle₂, hsSettle₁]
      exact ⟨rfl, rfl, rfl⟩
    exact ⟨_, u0, hFresh0, Stk.trans (k1 := 48) (k2 := 192) ⟨by svm_frame_close, hstack⟩
        (checkAllLegsFreshLoop_stack _ _ _ 0 false (hstack.room_after (hSpS.mono (by decide))) loop),
      before.trans (MPq.of_pres (mp_cafl _ _ _ _ _ 0 rfl) (pp_cafl _ _ _ _ _ 0 rfl) loop), rest0⟩
theorem feeStage {dex mkt victim keeper owner tokProg vault mint liqTok : AccountView} {pid : Ptr}
    {slotIdx cap lock fee : UInt64} {s sFeeIn sFee : SvmState}
    (pfV : PFrame dex.dataPtr mkt.dataPtr victim.dataPtr) (hiV : slotIdx.toNat < 8) (hTokV : SpanValid tokProg 88)
    (hTokDisj : ∀ x, inSpanNat tokProg 88 x → ¬ inSpan dex.dataPtr Dex.size x ∧
      ¬ inSpan mkt.dataPtr Market.size x ∧ ¬ inSpan victim.dataPtr PflOff.size x)
    (hKeepDisj : AccountView.nextCursor tokProg s = .ok keeper s → STACK_MEM_HI.toNat ≤ keeper.toNat ∧
      ∀ x, inSpanNat keeper 88 x → ¬ inSpan dex.dataPtr Dex.size x ∧
        ¬ inSpan mkt.dataPtr Market.size x ∧ ¬ inSpan victim.dataPtr PflOff.size x)
    (hKeepFrame : AccountView.nextCursor tokProg s = .ok keeper s → mkt.dataPtr ≠ keeper.dataPtr →
      AccMemUnchanged s sFee keeper 88 → Mode1Frame dex.dataPtr mkt.dataPtr victim.dataPtr keeper.dataPtr)
    (hCpiFrame : ∀ (dec bump : UInt8) (u : SvmState),
      MemStackOr s u (PflFoot dex.dataPtr mkt.dataPtr victim.dataPtr) → MPq s u → StackRoom u 1600 →
      LeanSVM.CPI.tokenTransferCheckedSigned tokProg vault mint liqTok vault fee dec
        TAG_DEX_VAULT dex.keyPtr bump u = .ok () sFee →
      AccMemUnchanged u sFee tokProg 88 ∧ ∀ kp : AccountView, AccountView.nextCursor tokProg s = .ok kp s →
        AccMemUnchanged u sFee kp 88 ∧ (s.mem kp = ABI.nonDupMarker →
          FeeCpiFrame dex.dataPtr mkt.dataPtr victim.dataPtr kp.dataPtr u sFee))
    (hW : MemStackOr s sFeeIn (Wall dex.dataPtr mkt.dataPtr victim.dataPtr (legPtrAt victim.dataPtr slotIdx)))
    (hMag : (Market.read sFeeIn mkt.dataPtr).magic = MAGIC_MARKET) (hMpq : MPq s sFeeIn)
    (hRm : StackRoom sFeeIn 1656) (hGuards : TakerGuards dex victim keeper owner pid sFee)
    (hCurTokFee : AccountView.nextCursor tokProg sFee = .ok keeper sFee)
    (hCap : (PortfolioHeader.read sFeeIn victim.dataPtr).capital = cap)
    (hLock : (Leg.read sFeeIn (legPtrAt victim.dataPtr slotIdx)).lockedMm = lock)
    (hLe : fee.toNat ≤ cap.toNat + lock.toNat)
    (hRun : liqFeeBlock dex.dataPtr victim.dataPtr (legPtrAt victim.dataPtr slotIdx) cap lock fee
      tokProg vault mint liqTok dex.keyPtr sFeeIn = .ok () sFee) :
    AccountView.nextCursor tokProg s = .ok keeper s ∧
    Market.read sFee mkt.dataPtr = Market.read sFeeIn mkt.dataPtr ∧
    Mode1Frame dex.dataPtr mkt.dataPtr victim.dataPtr keeper.dataPtr ∧
    portfolioEquityState sFee victim.dataPtr + fee.toNat = portfolioEquityState sFeeIn victim.dataPtr ∧
    legEquityState sFee victim.dataPtr slotIdx + fee.toNat = legEquityState sFeeIn victim.dataPtr slotIdx ∧
    PortfolioHeader.read sFee keeper.dataPtr = PortfolioHeader.read s keeper.dataPtr ∧
    (∀ j : UInt64, j.toNat < 8 →
      Leg.read sFee (legPtrAt keeper.dataPtr j) = Leg.read s (legPtrAt keeper.dataPtr j)) ∧
    portfolioEquityState sFee keeper.dataPtr = portfolioEquityState s keeper.dataPtr ∧ StackRoom sFee 600 := by
  obtain ⟨u, hWu, hMktU, hPortU, hLegU, hTok, hKeepFn⟩ : ∃ u : SvmState,
      MemStackOr s u (Wall dex.dataPtr mkt.dataPtr victim.dataPtr (legPtrAt victim.dataPtr slotIdx)) ∧
      Market.read u mkt.dataPtr = Market.read sFeeIn mkt.dataPtr ∧
      portfolioEquityState u victim.dataPtr + fee.toNat = portfolioEquityState sFeeIn victim.dataPtr ∧
      legEquityState u victim.dataPtr slotIdx + fee.toNat = legEquityState sFeeIn victim.dataPtr slotIdx ∧
      AccMemUnchanged u sFee tokProg 88 ∧ ∀ kp : AccountView, AccountView.nextCursor tokProg s = .ok kp s →
        AccMemUnchanged u sFee kp 88 ∧ (s.mem kp = ABI.nonDupMarker →
          FeeCpiFrame dex.dataPtr mkt.dataPtr victim.dataPtr kp.dataPtr u sFee) := by
    rcases liqFeeBlock_equity_mpq pfV hiV hCap hLock hLe hRun with
      ⟨rfl, rfl⟩ | ⟨_, u, hUPort, hULeg, hUMkt, hUW, hUMpq, hUSp, hUCpi⟩
    · exact ⟨_, hW, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => ⟨fun _ _ => rfl, fun _ =>
        ⟨fun _ _ => rfl, hRm.mono (by omega)⟩⟩⟩
    · exact ⟨u, hW.trans_same hUW, hUMkt, hUPort, hULeg, hCpiFrame _ _ u
        ((hW.trans_same hUW).weaken fun _ => wall_pflFoot pfV hiV) (hMpq.trans hUMpq)
        (StackRoom.of_sp_eq (hRm.mono (by omega)) hUSp) hUCpi⟩
  have hFootU := hWu.weaken fun _ => wall_pflFoot pfV hiV
  have hCurTokS := nextCursor_of_accMemUnchanged hTokV (fun x hx =>
    (accMemUnchanged_of_pflFoot pfV hTokV.1 hTokDisj hFootU x hx).trans (hTok x hx)) hCurTokFee
  obtain ⟨hKeepV, hKeepDisj'⟩ := hKeepDisj hCurTokS
  obtain ⟨hKeepCpi, hCpiMemFn⟩ := hKeepFn keeper hCurTokS
  have hKeepUnch : AccMemUnchanged s sFee keeper 88 := fun x hx =>
    (accMemUnchanged_of_pflFoot pfV hKeepV hKeepDisj' hFootU x hx).trans (hKeepCpi x hx)
  obtain ⟨hCpiMem, hRmFee⟩ := hCpiMemFn <|
    (hKeepUnch keeper ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide)⟩).trans
      ((requireNonDup_ok_iff ..).mp hGuards.1).1
  have hMCpi := Market.read_eq_of_memStackOr pfV.vm hCpiMem (fun _ hx hw => hw.2.1 hx)
  have fr := hKeepFrame hCurTokS (fun hEq => by
    have h2 : sFee.readU32 mkt.dataPtr = MAGIC_MARKET := by
      simpa only [Market.read, Market.magicOff, UInt64.add_zero] using
        (congrArg Market.magic (hMCpi.trans hMktU)).trans hMag
    exact (by decide : MAGIC_MARKET ≠ MAGIC_PORTFOLIO)
      (h2.symm.trans (hEq ▸ checkOwnedMagic_magic hGuards.2.2.2.2.2.1))) hKeepUnch
  have hKU := equity_eq_of_memStackOr fr.pfK.vp (i := 0) (by decide) hWu (wall_disj_keeper fr hiV)
  have hVCpi := equity_eq_of_memStackOr pfV.vp hiV hCpiMem (fun _ hx hw => hw.2.2.1 hx)
  have hKCpi := equity_eq_of_memStackOr fr.pfK.vp (i := 0) (by decide) hCpiMem (fun _ hx hw => hw.2.2.2 hx)
  exact ⟨hCurTokS, hMCpi.trans hMktU, fr, hVCpi.2.2.1 ▸ hPortU, hVCpi.2.2.2 ▸ hLegU, hKCpi.1.trans hKU.1,
    fun j hj => (hKCpi.2.1 j hj).trans (hKU.2.1 j hj), hKCpi.2.2.1.trans hKU.2.2.1, hRmFee⟩
end Percolator.Verify.AbstractLiqMode1HeadlineB
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMode1HeadlineB."
