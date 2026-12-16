import Percolator.Verify.AbstractCoreExactRulesLiqAdl
/-! # Exact rules for the compiled Core handlers: liquidation trigger, exact fee, sibling freshness -/
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec
namespace Percolator.Verify.AbstractCoreExactRules
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Verify.TypedLiqPhases
  Percolator.Verify.AbstractLiqMode1Base LeanSVM.Verify.MathSpecs
/-- The exact compiled liquidation fee:
`min ⌊⌈closeEff · mark / POS_SCALE⌉ · liqFeeBps / BPS_DEN⌋ (freeCap + lockedMm)`. -/
def liqFeeExact (closeEff mark feeBps avail : Nat) : Nat :=
  min (((closeEff * mark + POS_SCALE.toNat - 1) / POS_SCALE.toNat * feeBps) / BPS_DEN.toNat) avail
private theorem cb_sEff {m : Ptr} {side : UInt8} {raw r : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (run : sideEffQty m side raw s = .ok r t) :
    sideEffQty m side raw s = .ok r t ∧ SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  refine ⟨run, AccountFrameAuto.StepFrame.iff_symFrame.mp ?_⟩
  svm_symexec +split run using [sideEffQty, effQtyCeil]
  all_goals first | exact .of_eq hpost _ _ | svm_step_compose
private theorem cb_postFresh (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (tail : SolanaM Unit) {s0 sPost : SvmState} (hSp : StackRoom s0 64)
    (hvm : SpanValid (AccountView.dataPtr mkt) Market.size)
    (h : liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap legLock
      legMm shortfall mode side tail s0 = .ok () sPost) :
    (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
    (mode = 1 ∨ 0 < shortfall.toNat) ∧ ∃ (liqFee closeEff : UInt64) (sE sFeeIn sFee : SvmState),
      sideEffQty (AccountView.dataPtr mkt) side rawClose s0 = .ok closeEff sE ∧
      liqFee.toNat = liqFeeExact closeEff.toNat (Market.read s0 (AccountView.dataPtr mkt)).markPrice.toNat
        (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps.toNat (freeCap.toNat + legLock.toNat) ∧
      StepOK s0 sFeeIn 56 ∧ liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧ tail sFee = .ok () sPost := by
  unfold liqPostFresh at h
  svm_symexec +split h using [cb_sEff, effQtyCeil, AbstractKernelInvPfl.closeCap_frame, margin_frame]
  all_goals
    have same : Market.read s0₂ mkt.dataPtr = Market.read s0 mkt.dataPtr := by svm_frame_close
    have hb : s0₂.readU64 (mkt.dataPtr + Market.liqFeeBpsOff) = _ := congrArg Market.liqFeeBps same
    rw [liqFeeThen_eq] at h
    obtain ⟨_, sFee, hBlock, hTail⟩ := (bind_ok_iff ..).mp h
    have e := MathAuto.toNat_add_eq hadd
    have e1 := MathAuto.toNat_add_eq hadd_1
    refine ⟨hreq.imp u64_pos_iff.mp fun h => ?_, hreq_1.imp_right u64_pos_iff.mp, _, closeEff, s0₁, _, sFee,
      hsideEffQty, (minU_toNat _ _).trans ?_, ?_, hBlock, hTail⟩
    · have := UInt64.lt_iff_toNat_lt.mp h
      omega
    · rw [liqFeeExact, hmulDiv_2_1, hb, hmulDiv_2, e]
      rfl
    · exact ⟨hstack.mono (by omega), hframe.to_memStackOr hSp.2, hframe.slotEq⟩
/-- The deterministic prefix of `handleLiquidate` up to the victim settle: every value (`mode`, `curSlot`,
`mid`, `slotIdx`, `shortfall`) and state (`sIn` after the clock read, `sSettle` after the settle) is named by
the execution equation of the compiled step that produces it. -/
def LiqSettled (input : Ptr) (s : SvmState)
    (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
    (mode side : UInt8) (slotIdx curSlot mid shortfall : UInt64) (sIn sSettle : SvmState) : Prop :=
  Percolator.Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
    .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s ∧
  loadOptU8 slice.ptr slice.len 1 s = .ok mode s ∧ Percolator.Core.Kernels.getClockSlot s = .ok curSlot sIn ∧
  Market.get_marketId (AccountView.dataPtr mkt) sIn = .ok mid sIn ∧
  findLegLoop (AccountView.dataPtr victim) mid 0 sIn = .ok slotIdx sIn ∧
  Leg.get_side (legPtrAt (AccountView.dataPtr victim) slotIdx) sIn = .ok side sIn ∧
  settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    slotIdx curSlot (mode == 0) sIn = .ok shortfall sSettle
/-- The prefix of `handleLiquidate` up to the end of the freshness loop (`LiqPrefix` without its fee/tail
conjunct): the compiled states `sIn` (after the clock read), `sSettle` (after the victim settle) and
`sFresh` (after the freshness loop) are named by their execution equations. -/
def LiqHead (input : Ptr) (s : SvmState)
    (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
    (mode side : UInt8) (n rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
    (sIn sSettle sD4 sFresh : SvmState) : Prop :=
  LiqSettled input s dex mkt victim liqTok mint vault tokProg slice pid mode side slotIdx curSlot mid
    shortfall sIn sSettle ∧
  Input.numAccounts input s = .ok n s ∧ checkDMP dex mkt victim pid s = .ok () s ∧
  Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
  PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
  checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s ∧
  requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s ∧
  mode ≤ 1 ∧ slotIdx.toNat < 8 ∧ side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ curSlot = s.slot ∧ Stk s sIn 40 ∧
  Stk sSettle sD4 48 ∧ StackRoom sD4 192 ∧
  checkAllLegsFreshLoop (AccountView.dataPtr victim) freshCtx curSlot 0 false sD4 = .ok () sFresh ∧
  Stk sSettle sFresh (48 + 192) ∧ StackStep s sFresh 336 ∧
  LiqKeeps (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) s sFresh
/-- Everything `liq_prefix_state_ext` adds to `LiqHead`: the unhealthy-victim trigger and the exact fee,
all read at the compiled states `sSettle` (settled leg) and `sFresh` (after the freshness loop). -/
def LiqExtras (dex mkt victim liqTok mint vault tokProg : AccountView) (pid : Ptr) (mode side : UInt8)
    (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64) (sSettle sFresh sPost : SvmState) : Prop :=
  let leg := Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)
  let capital := (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
  let market := Market.read sFresh (AccountView.dataPtr mkt)
  let rawClose := liqRawClose shortfall capital leg.lockedMm reqQty rawB
  (0 < shortfall.toNat ∨ capital.toNat + leg.lockedMm.toNat + leg.posPnl.toNat < leg.cachedMm.toNat) ∧
  (mode = 1 ∨ 0 < shortfall.toNat) ∧ ∃ (liqFee closeEff : UInt64) (sE sFeeIn sFee : SvmState),
    sideEffQty (AccountView.dataPtr mkt) side rawClose sFresh = .ok closeEff sE ∧
    liqFee.toNat = liqFeeExact closeEff.toNat market.markPrice.toNat market.liqFeeBps.toNat
      (capital.toNat + leg.lockedMm.toNat) ∧
    StepOK sFresh sFeeIn 56 ∧ liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) slotIdx)
      capital leg.lockedMm liqFee
      tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
    liqTail dex mkt victim tokProg pid n shortfall mode side rawClose curSlot mid freshCtx slotIdx sFee = .ok () sPost
variable {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      Percolator.Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s → checkDMP dex mkt victim pid s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
include hSp hPF

/-- **F-08 / Cx6 (trigger and exact fee).** A successful compiled `handleLiquidate` (on valid accounts,
`hPF`) saw an unhealthy victim leg at the compiled settled state `sSettle` and charges exactly
`liqFeeExact`. The fee is the amount of the vault-signed SPL transfer in `liqFeeBlock`. The victim's side
also had strictly positive open interest in the entry market state (`#56 #10`: dead legs are rejected). -/
theorem handleLiquidate_trigger_and_exact_fee
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sD4 sFresh : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧
      LiqExtras dex mkt victim liqTok mint vault tokProg pid mode side n reqQty rawB slotIdx curSlot mid
        shortfall freshCtx sSettle sFresh sPost ∧
      0 < (if side = SIDE_LONG then (Market.read s (AccountView.dataPtr mkt)).oiLong
        else (Market.read s (AccountView.dataPtr mkt)).oiShort).toNat := by
  obtain ⟨accounts, hParse, h⟩ := bind_pureM_ok (liqUnpack_pure input) h
  rcases accounts with ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩
  obtain ⟨n, hn, h⟩ := bind_pureM_ok (PureM.numAccounts input) h
  obtain ⟨mode, hmode, h⟩ := bind_pureM_ok (loadOptU8_pure _ _ _) h
  obtain ⟨hMode, h⟩ := bind_require_ok h
  obtain ⟨reqQty, hq, h⟩ := bind_pureM_ok (loadOptU64_pure _ _ _) h
  obtain ⟨u0, hDMP, h⟩ := bind_pureM_ok (checkDMP_pure _ _ _ _) h
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP
  obtain ⟨u1, hMD, h⟩ := bind_pureM_ok (requireDexM_pure _ _ _) h
  obtain ⟨u2, hPD, h⟩ := bind_pureM_ok (requireDexP_pure _ _ _) h
  obtain ⟨u3, hVM, h⟩ := bind_pureM_ok (vaultMint_pure _ _ _ _) h
  obtain ⟨u4, hKN, h⟩ := bind_pureM_ok (PureM.requireKeyNe _ _ _) h
  obtain ⟨hActive, h⟩ := bind_require_ok h
  obtain ⟨curSlot, sIn, hClock, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨cm, cs, cr⟩ := getClockSlot_stk (hSp.mono (by omega)) hClock
  have hIn : Stk s sIn 40 := ⟨cm, cs⟩
  obtain ⟨u5, hOr, h⟩ := bind_pureM_ok (oracleFresh_pure _ _) h
  obtain ⟨mid, hMid, h⟩ := bind_pureM_ok (PureM.loadU64 _ _) h
  obtain ⟨slotIdx, hLoc, h⟩ := bind_pureM_ok (findLegLoop_pureM _ _ _) h
  obtain ⟨hIndex, h⟩ := bind_require_ok h
  obtain ⟨u6, hLM, h⟩ := bind_pureM_ok (legRequireMarket_pure _ _ _) h
  obtain ⟨side, hSide, h⟩ := bind_pureM_ok (PureM.loadU8 _ _) h
  obtain ⟨rawB, hRaw, h⟩ := bind_pureM_ok (PureM.loadU64 _ _) h
  obtain ⟨hOpen, h⟩ := bind_require_ok h
  obtain ⟨oiV, hOiV, h⟩ := bind_pureM_ok (PureM.loadU64 _ _) h
  obtain ⟨hLive, h⟩ := bind_require_ok h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
  obtain ⟨shortfall, sSettle, hSettle, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hKS, hStS⟩ := settle_keeps pf hi curSlot (mode == 0) (cs.room_after (hSp.mono (by omega))) hSettle
  have hSpS : StackRoom sSettle 1952 := (cs.trans hStS).room_after (hSp.mono (by omega))
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hOpen
  svm_symexec +split h
  all_goals
    have hSetup : Stk sSettle sSettle₈ 48 := ⟨by svm_frame_close, hstack⟩
    have hSpD : StackRoom sSettle₈ 192 := StackStep.room_after (need := 192) (k := 48) (hSpS.mono (by omega)) hstack
    obtain ⟨u13, sFresh, hFresh, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hlm, hls⟩ := checkAllLegsFreshLoop_stack _ _ _ 0 false (by simpa using hSpD) hFresh
    have hFr : Stk sSettle sFresh (48 + 192) := hSetup.trans ⟨hlm, by simpa using hls⟩
    have hStAll : StackStep s sFresh 336 := StackStep.mono' (hIn.2.trans (hStS.trans hFr.2)) (by omega)
    have hSpF : StackRoom sFresh 64 := StackStep.room_after (need := 64) (k := 336) (hSp.mono (by omega)) hStAll
    refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, freshCtx, sIn, sSettle, sSettle₈, sFresh, ?_, ?_, ?_⟩
    · exact ⟨⟨hParse, hmode, hClock, hMid, hLoc, hSide, hSettle⟩, hn, hDMP, hMD, hPD, hVM, hKN,
        of_decide_eq_true hMode, hi, hOpen.1, UInt64.lt_iff_toNat_lt.mp hOpen.2, cr, hIn,
        hSetup, hSpD, hFresh, hFr, hStAll, (LiqKeeps.of_stk pf hIn).trans (hKS.trans (LiqKeeps.of_stk pf hFr))⟩
    · exact cb_postFresh dex mkt victim liqTok mint vault tokProg _ _ _ _ _ _ _ _ _ _
        (liqTail dex mkt victim tokProg pid n shortfall mode side _ curSlot mid freshCtx slotIdx) hSpF pf.vm h
    · rw [← Market.read_eq_of_memStackOr pf.vm hIn.1 (fun _ _ h => h)]
      have hV := ((loadU64_ok_iff ..).mp hOiV).1
      have hPos := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLive)
      by_cases hl : side = SIDE_LONG
      all_goals
        simp only [hl, beq_iff_eq, ↓reduceIte] at hV ⊢
        rwa [hV] at hPos
/-- **F-08 / Cx6 (healthy victims are rejected).** If the compiled prefix of `handleLiquidate` reaches
the settled state `sSettle` with `shortfall = 0` and `eq = freeCap + lockedMm + posPnl ≥ cachedMm`
(a healthy leg), then `handleLiquidate` returns an error. -/
theorem handleLiquidate_rejects_healthy_victim
    {dex mkt victim liqTok mint vault tokProg : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    {mode side : UInt8} {slotIdx curSlot mid shortfall : UInt64} {sIn sSettle : SvmState}
    (hSet : LiqSettled input s dex mkt victim liqTok mint vault tokProg slice pid mode side slotIdx curSlot
      mid shortfall sIn sSettle) (hZero : shortfall = 0)
    (hHealthy : (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).cachedMm.toNat ≤
      (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital.toNat +
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm.toNat +
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).posPnl.toNat) :
    ∃ (code : UInt64) (st : SvmState), Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .err code st := by
  cases hres : Percolator.Core.TradeAndLiqOps.handleLiquidate input s with
  | err c st => exact ⟨c, st, rfl⟩
  | ok u sPost =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨⟨hU', hMo', hCl', hMid', hFi', hSi', hSe'⟩, _⟩, hExt, -⟩ := handleLiquidate_trigger_and_exact_fee hSp hPF hres
    obtain ⟨hU, hMo, hCl, hMid, hFi, hSi, hSe⟩ := hSet
    have := hExt.1
    grind only [SvmStep.ok.injEq, Prod.mk.injEq, UInt64.toNat_zero]
/-! ### Op 12 anti-selective liquidation: siblings are fresh -/
open Percolator.Core.TradeAndLiqOps Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractKernelInvPfl
/-- **F-08 (Op 12 anti-selective liquidation).** On a successful compiled `handleLiquidate` over
valid accounts, every *other* open leg `j ≠ slotIdx` of the victim's portfolio — read from the
**pre-execution** memory `s` — was refreshed in the current slot: `lastRefreshSlot = curSlot`.
(The freshness loop ran on the post-settle state `sD4`, so the sibling bytes are carried back to `s`
through the stack-only prefix, the settle's `Wall` footprint and the stack-only setup.) -/
theorem op12_anti_selective_sibling_fresh
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n rawB slotIdx curSlot mid shortfall freshCtx : UInt64) (sIn sSettle sD4 sFresh : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧ ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
        (Leg.read s (legPtrAt (AccountView.dataPtr victim) j)).active ≠ 0 →
        (Leg.read s (legPtrAt (AccountView.dataPtr victim) j)).side ≠ SIDE_FLAT →
        (Leg.read s (legPtrAt (AccountView.dataPtr victim) j)).lastRefreshSlot = curSlot := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, -, rawB, slotIdx, curSlot, mid,
    shortfall, freshCtx, sIn, sSettle, sD4, sFresh, hHead, -⟩ := handleLiquidate_trigger_and_exact_fee hSp hPF h
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHead, fun j hj hne => ?_⟩
  obtain ⟨⟨hU, -, -, -, -, -, hSe⟩, -, hDMP, -, -, -, -, -, hi, -, -, -, hIn, hSetup, hRoomD4, hFreshEq, -⟩ := hHead
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hU hDMP
  obtain ⟨_, _, _, _, c, -⟩ := Percolator.Verify.AbstractTradeWire1.o10_core pf hi curSlot (mode == 0) sIn sSettle
    shortfall rfl rfl rfl rfl (StackStep.room_after (need := 40 + 8 + 8) (hSp.mono (by omega)) hIn.2) hSe
  have e := (Leg.read_eq_of_memStackOr (pf.leg hj).vl hSetup.1 fun _ _ h => h).trans
    ((Ctx.other_leg pf hi hj (Ne.symm hne) c).trans (Leg.read_eq_of_memStackOr (pf.leg hj).vl hIn.1 fun _ _ h => h))
  rw [← e]
  exact AbstractTradeAndLiqSpecs.checkAllLegsFreshLoop_snapshot (portfolio_frame pf.vp) hRoomD4 hFreshEq j hj
/-- **Issue #46 (compiled `handleLiquidate`, mode 0): the ADL floor is never violated on a live market.**
For a successful compiled `handleLiquidate` with `mode = 0`, let `M` be the market at the tail entry `sFee`
(after the vault-signed fee CPI) and `M'` the market at `sPost`. Then, with `rawClose` the exact compiled close
quantity (`liqRawClose`), either
* `WdArm`: the market is `STATUS_WINDDOWN` and **only the liquidated leg** was closed (`closeSingleLegSide`,
  `rawBasis` of the liquidated side dropped by exactly `rawClose`. The opposite side's `oi` / `rawBasis` / `adl`
  are untouched — nothing is snapped to `0`), or
* `ActArm` (market not wound down, `status' = status`): the liquidated side satisfies the `ADL_MIN` healthy-leg
  invariant (`rawBasis = 0 ∧ oi = 0`, or `rawBasis > 0 ∧ oi · ADL_ONE / rawBasis ≥ ADL_MIN`), so a healthy
  same-side leg is never zeroed or made dead. Whenever any liquidated-side `rawBasis` remains, **both** sides
  satisfy the invariant.
The second conjunct specialises this to `M.status = STATUS_ACTIVE` (`status' = STATUS_ACTIVE`).
Scope (honest): the opposite side is *not* guarded when the liquidation drains the liquidated side completely
(`eff = minOi ∧ sameSideRem = 0`): the compiled code then stores `oiOpp − minOi` with `rawOpp` untouched, which can
leave `rawOpp > 0 ∧ oiOpp = 0` (the designed full-ADL path to a dead leg, cleared by Op 13). The stack premise
`StackRoom sFee 128` and the tail-entry status `M.status = STATUS_ACTIVE` are premises because the fee CPI is
opaque here. `ADL_ONE = 10⁹` is the ADL scale (`Layout.lean`). -/
theorem handleLiquidate_active_preserves_adl_min_or_winddown
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx rawClose : UInt64)
      (sIn sSettle sD4 sFresh sFee : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧
      rawClose = liqRawClose shortfall (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB ∧
      liqTail dex mkt victim tokProg pid n shortfall mode side rawClose curSlot mid freshCtx slotIdx sFee =
        .ok () sPost ∧ (mode = 0 → StackRoom sFee 128 →
        LiqTailPost side rawClose (Market.read sFee (AccountView.dataPtr mkt))
          (Market.read sPost (AccountView.dataPtr mkt)) ∧
        ((Market.read sFee (AccountView.dataPtr mkt)).status = STATUS_ACTIVE →
          WdArm side rawClose (Market.read sFee (AccountView.dataPtr mkt))
            (Market.read sPost (AccountView.dataPtr mkt)) ∨
          ((Market.read sPost (AccountView.dataPtr mkt)).status = STATUS_ACTIVE ∧
            ActArm side (Market.read sPost (AccountView.dataPtr mkt))))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHead,
    ⟨-, -, _, _, _, _, sFee, -, -, -, -, hTail⟩, -⟩ := handleLiquidate_trigger_and_exact_fee hSp hPF h
  obtain ⟨⟨hU, -⟩, -, hDMP, -, -, -, -, -, hi, -⟩ := id hHead
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sFee, hHead, rfl, hTail, ?_⟩
  intro hm0 hRoom
  subst hm0
  rw [liqTail_mode0 _ _ _ _ _ _ _ 0 _ _ _ _ _ _ (by decide)] at hTail
  have hP := cb_mode0 (hPF _ _ _ _ _ _ _ _ _ hU hDMP) hi _ _ _ hRoom hTail
  exact ⟨hP, fun ha => hP.imp id fun h => ⟨h.2.1.trans ha, h.2.2⟩⟩
end Percolator.Verify.AbstractCoreExactRules
/-! Hygiene (no unconstrained existentials, strictly standard axioms) for this file's namespace. -/
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreExactRules."
