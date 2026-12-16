import Percolator.Verify.AbstractLiqMode1HeadlineA
import LeanSVM.Verify.Hygiene
/-!
# Exact factorization of `handleLiquidate` (Op 12) (Issue #171, keystone)

`handleLiquidate_split` steps the compiled handler ONCE, for an arbitrary input pointer and state
(same hypotheses as the legacy prefix splits). It returns every decoded value, every guard of the
common prefix, and the exact sub-programs in source order: clock read, victim
`settleAndRefreshLeg`, the freshness block `liqFreshCheck`, the fee computation `liqFeePrep`, the
fee write and SPL transfer block `liqFeeBlock`, and the mode tail `liqTail`, with stack facts for
each link up to the fee computation. Later leaves refine the fee blocks and the two mode tails.
-/
namespace Percolator.Verify.AbstractExactCoreSpecLiquidate
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedLiqPhases AbstractLiqMode1Base AbstractLiqMode1HeadlineA TypedLiqMeta

/-- The victim leg pointer of a liquidation. -/
abbrev vLeg (victim : AccountView) (slotIdx : UInt64) : Ptr := legPtrAt (AccountView.dataPtr victim) slotIdx

/-- The raw quantity closed by the liquidation, decided right after the victim settle at `sSettle`. -/
abbrev closeQty (victim : AccountView) (slotIdx reqQty rawB shortfall : UInt64) (sSettle : SvmState) : UInt64 :=
  liqRawClose shortfall (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
    (Leg.read sSettle (vLeg victim slotIdx)).lockedMm reqQty rawB

/-- The handler body after the freshness block: fee computation, fee block, mode tail. -/
theorem liqPostFresh_eq_prep (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (tail : SolanaM Unit) :
    liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap legLock legMm
      shortfall mode side tail =
    (liqFeePrep mkt posPnl rawClose remRaw freeCap legLock legMm shortfall mode side >>= fun fee =>
      liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock fee
        tokProg vault mint liqTok (AccountView.keyPtr dex) >>= fun _ => tail) := by
  unfold liqPostFresh liqFeePrep
  simp only [liqFeeThen_eq, ite_bind_solana, bind_assoc, pure_bind]

/-- The freshness block of the handler followed by a continuation, as one bind. -/
theorem liqFreshCheck_eq_bind (mkt victim tokProg : AccountView) (pid n curSlot : UInt64) (mode : UInt8)
    (k : Ptr → SolanaM Unit) :
    (liqFreshCheck mkt victim tokProg pid n curSlot mode >>= k) =
    (do
      let mktArr ← LeanSVM.stackAlloc 8
      LeanSVM.storeU64 mktArr 0 mkt
      let (trailStart, trailCnt) ← if mode == 1 then do
          SolanaM.require (n >= 9) Err.notEnoughAccountKeys
          let lpTmp ← AccountView.nextCursor tokProg
          let loTmp ← AccountView.nextCursor lpTmp
          let tc := if n > 9 then n - 9 else 0
          let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure 0
          pure (ts, tc)
        else do
          let tc := if n > 7 then n - 7 else 0
          let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure 0
          pure (ts, tc)
      let freshCtx ← LeanSVM.stackAlloc 40
      LeanSVM.storeU64 freshCtx 0 pid
      LeanSVM.storeU64 freshCtx 8 mktArr
      LeanSVM.storeU64 freshCtx 16 1
      LeanSVM.storeU64 freshCtx 24 trailStart
      LeanSVM.storeU64 freshCtx 32 trailCnt
      checkAllLegsFreshLoop (AccountView.dataPtr victim) freshCtx curSlot 0 false
      k freshCtx) := by
  unfold liqFreshCheck
  simp only [ite_bind_solana, bind_assoc, pure_bind]

/-- Exact factorization of a successful `handleLiquidate` run from `s` to `sPost`: decoded values,
    prefix guards, and the sub-program calls in source order with the intermediate states. -/
structure LiqSplit (input : Ptr) (s sPost : SvmState) (dex mkt victim liqTok mint vault tokProg : AccountView)
    (slice : LeanSVM.ByteSlice) (pid : Ptr) (mode side : UInt8)
    (n reqQty rawB slotIdx curSlot mid shortfall freshCtx liqFee : UInt64)
    (sIn sSettle sFresh sFeeIn sFee : SvmState) : Prop where
  unpack : LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s
  num : Input.numAccounts input s = .ok n s
  modeLoad : loadOptU8 slice.ptr slice.len 1 s = .ok mode s
  modeLe : mode ≤ 1
  reqLoad : loadOptU64 slice.ptr slice.len 2 s = .ok reqQty s
  dmp : checkDMP dex mkt victim pid s = .ok () s
  mktDex : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s
  pflDex : PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s =
    .ok () s
  vaultMint : checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s
  tokNe : requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s
  status : (Market.read s (AccountView.dataPtr mkt)).status = STATUS_ACTIVE
  clock : Core.Kernels.getClockSlot s = .ok curSlot sIn
  clockStk : Stk s sIn 40
  slotEq : curSlot = s.slot
  oracle : checkOracleFresh (AccountView.dataPtr mkt) curSlot sIn = .ok () sIn
  midEq : mid = (Market.read sIn (AccountView.dataPtr mkt)).marketId
  find : findLegLoop (AccountView.dataPtr victim) mid 0 sIn = .ok slotIdx sIn
  hi : slotIdx.toNat < 8
  legMarket : Leg.require_market (vLeg victim slotIdx) (AccountView.keyPtr mkt) PErr.marketMismatch sIn = .ok () sIn
  sideEq : side = (Leg.read sIn (vLeg victim slotIdx)).side
  rawEq : rawB = (Leg.read sIn (vLeg victim slotIdx)).rawBasis
  sideNe : side ≠ SIDE_FLAT
  rawPos : 0 < rawB.toNat
  oiPos : 0 < (if side == SIDE_LONG then (Market.read sIn (AccountView.dataPtr mkt)).oiLong
    else (Market.read sIn (AccountView.dataPtr mkt)).oiShort).toNat
  roomIn : StackRoom sIn 2008
  settle : settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    slotIdx curSlot (mode == 0) sIn = .ok shortfall sSettle
  settleStep : StackStep sIn sSettle 56
  fresh : liqFreshCheck mkt victim tokProg pid n curSlot mode sSettle = .ok freshCtx sFresh
  freshStk : Stk sSettle sFresh 240
  steps : StackStep s sFresh 336
  roomFresh : StackRoom sFresh 1712
  metaFresh : MPq s sFresh
  prep : liqFeePrep mkt (Leg.read sSettle (vLeg victim slotIdx)).posPnl
    (closeQty victim slotIdx reqQty rawB shortfall sSettle)
    (rawB - closeQty victim slotIdx reqQty rawB shortfall sSettle)
    (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
    (Leg.read sSettle (vLeg victim slotIdx)).lockedMm (Leg.read sSettle (vLeg victim slotIdx)).cachedMm
    shortfall mode side sFresh = .ok liqFee sFeeIn
  feeRun : liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) (vLeg victim slotIdx)
    (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
    (Leg.read sSettle (vLeg victim slotIdx)).lockedMm liqFee
    tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee
  tail : liqTail dex mkt victim tokProg pid n shortfall mode side
    (closeQty victim slotIdx reqQty rawB shortfall sSettle) curSlot mid freshCtx slotIdx sFee = .ok () sPost

/-- Op 12 (`liquidate`), stepped once: every successful run factors as a `LiqSplit`. -/
theorem handleLiquidate_split {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx liqFee : UInt64)
      (sIn sSettle sFresh sFeeIn sFee : SvmState),
      LiqSplit input s sPost dex mkt victim liqTok mint vault tokProg slice pid mode side n reqQty rawB slotIdx
        curSlot mid shortfall freshCtx liqFee sIn sSettle sFresh sFeeIn sFee := by
  unfold handleLiquidate at h
  obtain ⟨⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩, hParse, h⟩ :=
    bind_pureM_ok (liqUnpack_pure _) h
  obtain ⟨n, hn, h⟩ := bind_pureM_ok (PureM.numAccounts _) h
  obtain ⟨mode, hModeLd, h⟩ := bind_pureM_ok (loadOptU8_pure _ _ _) h
  obtain ⟨hMode, h⟩ := bind_require_ok h
  obtain ⟨reqQty, hReqLd, h⟩ := bind_pureM_ok (loadOptU64_pure _ _ _) h
  obtain ⟨⟨⟩, hDMP, h⟩ := bind_pureM_ok (checkDMP_pure dex mkt victim pid) h
  obtain ⟨⟨⟩, hMD, h⟩ := bind_pureM_ok (PureM.requireKeyEq _ _ _) h
  obtain ⟨⟨⟩, hPD, h⟩ := bind_pureM_ok (PureM.requireKeyEq _ _ _) h
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP hMD hPD
  obtain ⟨⟨⟩, hVM, h⟩ := bind_pureM_ok (vaultMint_pure _ _ _ _) h
  obtain ⟨⟨⟩, hKN, h⟩ := bind_pureM_ok (PureM.requireKeyNe _ _ _) h
  obtain ⟨hSt, h⟩ := bind_require_ok (bind_loadU8_ok h)
  obtain ⟨curSlot, sIn, hClock, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨cm, cs, cr⟩ := getClockSlot_stk (hSp.mono (by omega)) hClock
  have hSpIn := cs.room_after (need := 2008) hSp
  obtain ⟨⟨⟩, hOracle, h⟩ := bind_pureM_ok (oracleFresh_pure _ _) h
  obtain ⟨mid, hMidL, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨slotIdx, hLoc, h⟩ := bind_pureM_ok (findLegLoop_pureM _ _ _) h
  obtain ⟨hIndex, h⟩ := bind_require_ok h
  obtain ⟨⟨⟩, hLM, h⟩ := bind_pureM_ok (legRequireMarket_pure _ _ _) h
  obtain ⟨side, hSideL, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨rawB, hRawL, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨hOpen, h⟩ := bind_require_ok h
  obtain ⟨hOi, h⟩ := bind_require_ok (bind_loadU64_ok h)
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
  have hMidEq : mid = (Market.read sIn mkt.dataPtr).marketId := ((rawLoadU64_ok_iff ..).mp hMidL).1
  have hSideEq : side = (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).side :=
    ((rawLoadU8_ok_iff ..).mp hSideL).1
  have hRawEq : rawB = (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).rawBasis :=
    ((rawLoadU64_ok_iff ..).mp hRawL).1
  have hOiPos : 0 < (if side == SIDE_LONG then (Market.read sIn mkt.dataPtr).oiLong
      else (Market.read sIn mkt.dataPtr).oiShort).toNat := by
    have hOi' := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hOi)
    by_cases hl : (side == SIDE_LONG) = true
    all_goals simp only [hl, ↓reduceIte] at hOi' ⊢
    all_goals exact hOi'
  obtain ⟨shortfall, sSettle, hSettle, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hStS⟩ := settle_keeps pf hi curSlot (mode == 0) (hSpIn.mono (by omega)) hSettle
  have hSpS := hStS.room_after (need := 1952) hSpIn
  unfold PortfolioHeader.get_capital Leg.get_lockedMm Leg.get_cachedMm Leg.get_posPnl at h
  svm_peel_ext_all h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hOpen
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
    dsimp only [tail] at rest
    rw [liqPostFresh_eq_prep] at rest
    obtain ⟨fee, feeIn, hPrep, rest⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨⟨⟩, feeOut, hFee, hTail⟩ := (bind_ok_iff ..).mp rest
    exact ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, ctx, fee, sIn, sSettle, u, feeIn, feeOut,
      ⟨hParse, hn, hModeLd, of_decide_eq_true hMode, hReqLd, hDMP, hMD, hPD, hVM, hKN, beq_iff_eq.mp hSt, hClock,
        ⟨cm, cs⟩, cr, hOracle, hMidEq, hLoc, hi, hLM, hSideEq, hRawEq, hOpen.1, UInt64.lt_iff_toNat_lt.mp hOpen.2,
        hOiPos, hSpIn, hSettle, hStS, hFreshRun, total, steps, steps.room_after (hSp.mono (by decide)),
        ((MPq.of_pres mp_clock pp_clock hClock).trans
          (MPq.of_pres (mp_settle _ _ _ _ _ _) (pp_settle _ _ _ _ _ _) hSettle)).trans metadata,
        hPrep, hFee, hTail⟩⟩
  have hFreshBind : (liqFreshCheck mkt victim tokProg pid n curSlot mode >>= fun ctx => tail ctx) sSettle =
      .ok () sPost := by
    rw [liqFreshCheck_eq_bind]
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

end Percolator.Verify.AbstractExactCoreSpecLiquidate

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLiquidate."
