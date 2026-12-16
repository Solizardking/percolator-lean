import Percolator.Verify.AbstractCoreExactRulesLiqFee
/-! # Exact rules for the compiled Core handlers: liquidation, matcher and trade rules -/
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec
namespace Percolator.Verify.AbstractCoreExactRules
open SvmPeel (PureOp)
set_option hygiene false in
local macro "peel " h:ident " with " v:rcasesPat st:rcasesPat run:rcasesPat : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff ..).mp $h)
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractKernelInvPfl LeanSVM.Verify.MathSpecs
/-! ## Section F-12: Op 23 (`TradeWithMatcher`) and Op 11 (`Trade`) -/
/-- Per-leg facts of the Op 23 settlement loop, read at the loop's visit state `s`:
the instruction bytes `(mode, takerIsLong, maxQty, limitPrice)` of leg `i`, the economic direction
`buy` derived from them, and the matcher's returned `(execPrice, fillQty)`. -/
def MatcherLegFacts (s : SvmState) (ctx : Ptr) (i : UInt64) : Prop :=
  let ix := s.readU64 (ctx + 0)
  let off := 2 + i * 18
  let mode := s.readU8 (ix + off)
  let takerIsLong := s.readU8 (ix + (off + 1))
  let maxQty := s.readU64 (ix + (off + 2))
  let limit := s.readU64 (ix + (off + 10))
  let buy : UInt8 := if (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0) then 1 else 0
  let quote := s.readU64 (ctx + 16) + 16 + i * 16
  let price := s.readU64 (quote + 0)
  let qty := s.readU64 (quote + 8)
  0 < price.toNat ∧ price ≤ MAX_PRICE ∧ 0 < qty.toNat ∧ qty ≤ maxQty ∧
    (limit ≠ 0 → buy ≠ 0 → price ≤ limit) ∧ (limit ≠ 0 → buy = 0 → limit ≤ price)
/-- The statement of one loop step (see `settleMatcherOffersLoop_leg_step`). -/
def MatcherLoopStep (dData takerData lpData ctx : Ptr) (i : UInt64) (s post : SvmState) : Prop :=
  ((i < MAX_LEGS ∧ i < s.readU64 (ctx + 24)) → MatcherLegFacts s ctx i ∧ ∃ sNext : SvmState,
        (let argsBuf := s.readU64 (ctx + 32)
         let ixPtr := s.readU64 (ctx + 0)
         let mode := s.readU8 (ixPtr + (2 + i * 18))
         let takerIsLong := s.readU8 (ixPtr + (2 + i * 18 + 1))
         let limitPrice := s.readU64 (ixPtr + (2 + i * 18 + 10))
         let mkt := s.readU64 (s.readU64 (ctx + 8) + i * 8)
         let execPrice := s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0)
         let fillQty := s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 8)
         let sA := ((((s.writeU64 (argsBuf + 0) (AccountView.keyPtr mkt)).writeU64 (argsBuf + 8)
           mode.toUInt64).writeU8 (argsBuf + 9) (if limitPrice != 0 then 1 else 0)).writeU64
           (argsBuf + 16) fillQty).writeU64 (argsBuf + 24) execPrice
         (mode = 4 ∧ tradeNettedCore dData (AccountView.dataPtr mkt)
            (if takerIsLong != 0 then takerData else lpData)
            (if takerIsLong != 0 then lpData else takerData) argsBuf sA = .ok () sNext) ∨
         (mode ≠ 4 ∧ tradeCore dData (AccountView.dataPtr mkt)
            (if takerIsLong != 0 then takerData else lpData)
            (if takerIsLong != 0 then lpData else takerData) argsBuf sA = .ok () sNext)) ∧
        settleMatcherOffersLoop dData takerData lpData ctx (i + 1) sNext = .ok () post) ∧
    (¬ (i < MAX_LEGS ∧ i < s.readU64 (ctx + 24)) → post = s)
/-- **One step of the Op 23 settlement loop.** If the loop runs from visit state `s` and leg `i` is
inside the loop guard, then leg `i`'s matcher quote satisfies `MatcherLegFacts`, and `tradeCore`
(`tradeNettedCore` for `mode = 4`) is called on the exact argument buffer
`[mktKey, mode, allowWideClose = (limitPrice ≠ 0), qty = fillQty, execPrice]`. The rest of the loop
runs from the state that call produced. -/
theorem settleMatcherOffersLoop_leg_step {dData takerData lpData ctx : Ptr} {i : UInt64} {s post : SvmState}
    (h : settleMatcherOffersLoop dData takerData lpData ctx i s = .ok () post) :
    MatcherLoopStep dData takerData lpData ctx i s post := by
  rw [settleMatcherOffersLoop] at h
  svm_symexec +split h using [AbstractTradeAndLiqSpecs.matcherLeg_valid]
  rotate_left 2
  · exact ⟨fun hh => absurd hh.2 hc_1, fun _ => hpost⟩
  · exact ⟨fun hh => absurd hh.1 hc, fun _ => hpost⟩
  all_goals
    obtain ⟨⟨⟩, sN, hT, hN⟩ := (bind_ok_iff ..).mp h
    subst_vars
    refine ⟨fun _ => ⟨⟨UInt64.lt_iff_toNat_lt.mp hvalidateMatcherLeg_3, hvalidateMatcherLeg_4,
      UInt64.lt_iff_toNat_lt.mp hvalidateMatcherLeg_5, hvalidateMatcherLeg_6, by simpa using hvalidateMatcherLeg_7,
      by simpa using hvalidateMatcherLeg_8⟩, sN, ?_, hN⟩, fun hn => absurd ⟨hc, hc_1⟩ hn⟩
    first | exact Or.inl ⟨hc_2, hT⟩ | exact Or.inr ⟨hc_2, hT⟩
private theorem cc_twmUnpack {input : Ptr} {β : Type} {f : _ → SolanaM β} {s s' : SvmState} {r : β}
    (h : (Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack input >>= f) s = .ok r s') :
    ∃ n, Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack input s = .ok n s ∧ f n s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := ⟨PureM.bind (PeelFrameAuto.instUnpack6 input _).pureM fun _ => PureM.pure _⟩) h
private theorem cc_clock {β : Type} {f : UInt64 → SolanaM β} {s s' : SvmState} {r : β}
    (h : (Percolator.Core.Kernels.getClockSlot >>= f) s = .ok r s') : (LeanSVM.getClockSlot >>= f) s = .ok r s' := by
  obtain ⟨v, t, h1, h2⟩ := (bind_ok_iff ..).mp h
  exact (bind_ok_iff ..).mpr ⟨v, t, (kernelClock_iff v s t).mp h1, h2⟩
private theorem cc_prep {β : Type} {a b i : Ptr} {f : Ptr → SolanaM β} {s s' : SvmState} {r : β}
    (h : (prepMatcherOffersLoop a b i >>= f) s = .ok r s') :
    ∃ x t, prepMatcherOffersLoop a b i s = .ok x t ∧ f x t = .ok r s' := (bind_ok_iff ..).mp h
/-- **F-12 (Op 23 binds `limit` and `buy`).** A successful compiled `handleTradeWithMatcher` unpacks its
accounts, bounds `k` by the instruction byte, validates the matcher header (`afterCpi`, the state after the
matcher CPI, is tied through `validateMatcherHeader`), writes the settlement context
`ctxBuf = s.stackSp − 40 − 64 − 416 − 56` (`+0 = ix.ptr`, `+16 = matcher data`, `+24 = k`) and runs the
loop from `settlePre`. Because `settlePre.readU64 (ctxBuf + 24) = k ≥ 1`, leg `0` runs, and
`MatcherLoopStep` (proved by `settleMatcherOffersLoop_leg_step` for *every* visit state of the loop)
gives, per leg, the instruction-byte-derived `buy` direction, `execPrice` respecting `limitPrice`
(`buy → execPrice ≤ limitPrice`, `¬buy → execPrice ≥ limitPrice`, when `limitPrice ≠ 0`),
`0 < fillQty ≤ maxQty`, `0 < execPrice ≤ MAX_PRICE`, and the exact `tradeCore` argument buffer. -/
theorem handleTradeWithMatcher_binds_limit_and_buy {input : Ptr} {s post : SvmState}
    (hLo : 700 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (h : handleTradeWithMatcher input s = .ok () post) :
    ∃ (dex taker owner lp prog mctx : AccountView) (n first : UInt64) (ix : LeanSVM.ByteSlice)
      (pid : Ptr) (oix : LeanSVM.ByteSlice) (oprog : Ptr) (k : UInt64) (ctxBuf : Ptr)
      (afterCpi hdrSt settlePre : SvmState), Input.parseIxOnly input s = .ok (n, first, ix, pid) s ∧
      k = (s.readU8 (ix.ptr + 1)).toUInt64 ∧ 1 ≤ k ∧ k ≤ MAX_LEGS ∧
      Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack input s =
        .ok (dex, taker, owner, lp, prog, mctx, oix, oprog) s ∧ validateMatcherHeader (AccountView.dataPtr mctx)
        (s.readU64 (AccountView.dataPtr mctx + MatcherRetHeader.seqOff) + 1) afterCpi = .ok () hdrSt ∧
      ctxBuf = s.stackSp - 40 - 64 - 416 - 56 ∧ settlePre.readU64 (ctxBuf + 0) = ix.ptr ∧
      settlePre.readU64 (ctxBuf + 16) = AccountView.dataPtr mctx ∧
      settlePre.readU64 (ctxBuf + 24) = k ∧ (0 : UInt64) < settlePre.readU64 (ctxBuf + 24) ∧
      MatcherLoopStep (AccountView.dataPtr dex) (AccountView.dataPtr taker) (AccountView.dataPtr lp)
        ctxBuf 0 settlePre post ∧ settleMatcherOffersLoop (AccountView.dataPtr dex) (AccountView.dataPtr taker)
        (AccountView.dataPtr lp) ctxBuf 0 settlePre = .ok () post := by
  unfold handleTradeWithMatcher at h
  svm_symexec +split h using [cc_twmUnpack, Percolator.Core.Kernels.pubkeyIsZero, cc_clock, cc_prep,
    LeanSVM.Verify.isNonDupAcc]
  all_goals
    peel h with _ afterCpi hCpi
    peel h with _ hdrSt hHeader
    iterate 8 peel h with _ _ _
    svm_symexec h
    obtain ⟨-, hSpCk, -⟩ := getClockSlot_ok_spec _ s _ (by omega) hNe hgetClockSlot
    have hCtx : ctxBuf = s.stackSp - 40 - 64 - 416 - 56 := by simp only [*, withStackSp_stackSp]
    have rb : w₅.readU64 (ctxBuf + 24) = (s.readU8 (ix.ptr + 1)).toUInt64 := by svm_frame_close
    refine ⟨_, _, _, _, _, _, n, _, ix, progId, _, _, _, ctxBuf, afterCpi, hdrSt, w₅, hparse, rfl, hreq_1.1, hreq_1.2,
      hunpack, hHeader, hCtx, ?_, ?_, rb, rb ▸ UInt64.lt_of_lt_of_le (by decide) hreq_1.1,
      settleMatcherOffersLoop_leg_step h, h⟩
    all_goals svm_frame_close
/-- Exact compiled trade-fee formula (`computeMarginReq`): `⌈⌈qty·mark / POS_SCALE⌉ · bps / BPS_DEN⌉`
(and `0` for a zero quantity). -/
theorem computeMarginReq_exact (effQty markPrice bps r : UInt64) (s s' : SvmState)
    (hsp : 16 ≤ s.stackSp.toNat) (h : computeMarginReq effQty markPrice bps s = .ok r s') : (effQty = 0 ∧ r = 0) ∨
    (effQty ≠ 0 ∧ r.toNat = (((effQty.toNat * markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * bps.toNat +
        BPS_DEN.toNat - 1) / BPS_DEN.toNat) := by
  unfold computeMarginReq at h
  svm_symexec +split h
  · exact Or.inl ⟨hc, hret⟩
  · exact Or.inr ⟨hc, by rw [hret, hmulDiv_2_1, hmulDiv_2]⟩
/-- Exact compiled spread clamp (`applyExecSpread` with `clampSpread = true`): a successful call with a
non-zero `execPrice ≠ markPrice` satisfies `|execPrice − markP| ≤ ⌊markP · (imBps − mmBps) / BPS_DEN⌋`,
with `markP`, `imBps`, `mmBps` read from the market at the call state `s`. -/
theorem applyExecSpread_clamp_band (mData fL fS qty execPrice : UInt64) (s s' : SvmState) (hsp : 8 ≤ s.stackSp.toNat)
    (h : applyExecSpread mData fL fS qty execPrice true s = .ok () s') :
    execPrice = 0 ∨ execPrice = (Market.read s mData).markPrice ∨
    (if execPrice > (Market.read s mData).markPrice then execPrice - (Market.read s mData).markPrice
      else (Market.read s mData).markPrice - execPrice).toNat ≤ (Market.read s mData).markPrice.toNat *
        ((Market.read s mData).imBps - (Market.read s mData).mmBps).toNat / BPS_DEN.toNat := by
  unfold applyExecSpread at h
  svm_symexec +split h 8
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc_1)
  · exact Or.inr (Or.inr (hmulDiv_2 ▸ UInt64.le_iff_toNat_le.mp hreq))
private theorem cc_tradeUnpack {input : Ptr} {β : Type} {f : _ → SolanaM β} {s s' : SvmState} {r : β}
    (h : (Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input >>= f) s = .ok r s') :
    ∃ n, Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input s = .ok n s ∧ f n s = .ok r s' := by
  refine SvmPeel.bind_pureM_ok (hm := ⟨?_⟩) h
  exact PureM.bind (PureM.parse6 input) fun ⟨_, _, _, _, _, _, _, _⟩ => (PureOp.instBind (m := requireNonDup _ _)).pureM
/-- **F-12 (Op 11, argument wiring only — no band, no fee bound).** A successful compiled `handleTrade` reads
`mode`, `qty`
and `execPrice` from the instruction bytes (`execPrice = 0` when the instruction is shorter than 18 bytes,
which disables the spread), rejects `execPrice > MAX_PRICE`, and calls `tradeCore`
(`tradeNettedCore` for `mode = 4`) on an argument buffer carrying `allowWideClose = 1`,
`qty` and `execPrice`. Hence `applyExecSpread` is invoked with `clampSpread = false` in mode 1
(`allowWideClose ≠ 0`), and with the default clamp (`applyExecSpread_clamp_band`) in the open and
hand-off arms. The fee is `computeMarginReq` (`computeMarginReq_exact`). This theorem itself states only the
argument buffer wiring and the dispatch to `tradeCore` / `tradeNettedCore`. The band and fee facts are the
separate theorems named above. -/
theorem handleTrade_arg_wiring {input : Ptr} {s post : SvmState}
    (hLo : 128 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleTrade input s = .ok () post) :
    ∃ (dex mkt pflL ownerL pflS ownerS : AccountView) (ix : LeanSVM.ByteSlice) (pid args : Ptr) (sA : SvmState),
      Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input s =
        .ok (dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid) s ∧ 10 ≤ ix.len.toNat ∧ args = s.stackSp - 8 - 40 - 40 ∧
      (if ix.len ≥ 18 then s.readU64 (ix.ptr + 10) else 0) ≤ MAX_PRICE ∧
      sA.stackSp = args ∧ sA.readU8 (args + 8) = s.readU8 (ix.ptr + 1) ∧
      sA.readU8 (args + 9) = 1 ∧ sA.readU64 (args + 16) = s.readU64 (ix.ptr + 2) ∧
      sA.readU64 (args + 24) = (if ix.len ≥ 18 then s.readU64 (ix.ptr + 10) else 0) ∧ ((s.readU8 (ix.ptr + 1) = 4 ∧
          tradeNettedCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
            (AccountView.dataPtr pflS) args sA = .ok () post) ∨ (s.readU8 (ix.ptr + 1) ≠ 4 ∧
          tradeCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
            (AccountView.dataPtr pflS) args sA = .ok () post)) := by
  unfold handleTrade at h
  svm_symexec +split h using [cc_tradeUnpack]
  all_goals
    have hB : args = s.stackSp - 8 - 40 - 40 := by simp only [*, writeU64_stackSp, withStackSp_stackSp]
    have hM : s₁₁.readU8 (args + 8) = s.readU8 (ix.ptr + 1) := by
      simp [hs₁₁, SvmState.readU8, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
        UInt64.add_assoc]
    refine ⟨_, _, _, _, _, _, _, _, args, s₁₅, hunpack, UInt64.le_iff_toNat_le.mp hreq, hB,
      by simpa only [hc, ↓reduceIte] using hreq_1, by simp only [*, writeU64_stackSp, writeU8_stackSp,
        withStackSp_stackSp], hM ▸ by svm_frame_close, by svm_frame_close, by svm_frame_close, ?_, ?_⟩
    · simp only [hc, ↓reduceIte]
      svm_frame_close
    · first | exact Or.inl ⟨hc_2, h⟩ | exact Or.inr ⟨hc_2, h⟩
/-! ### `tradeCore` open arm (`mode = 0`): the exec-price spread clamp -/
/-- The open-arm (`mode = 0`) spread facts of `tradeCore`, in terms of the compiled chain: the clock read,
the two leg allocations, the two settles (named by their execution equations), then the exec-price spread
step `applyExecSpread` (default clamp) on the market at the call state `s15`: either `execPrice = 0`
(no spread), `execPrice = markP`, or `|execPrice − markP| ≤ ⌊markP · (imBps − mmBps) / BPS_DEN⌋`. -/
def Mode0Spread (d m pL pS args : Ptr) (s : SvmState) : Prop :=
  ∃ (curSlot : UInt64) (sCk s12 s13 s14 s15 sS' : SvmState) (slotL slotS r1 r2 : UInt64),
    Percolator.Core.Kernels.getClockSlot s = .ok curSlot sCk ∧
    findOrAllocLegSlot pL (s.readU64 (args + TradeArgs.mktKeyOff)) (Market.read sCk m).marketId sCk = .ok slotL s12 ∧
    findOrAllocLegSlot pS (s.readU64 (args + TradeArgs.mktKeyOff)) (Market.read sCk m).marketId s12 = .ok slotS s13 ∧
    settleAndRefreshLeg d m pL slotL curSlot false s13 = .ok r1 s14 ∧
    settleAndRefreshLeg d m pS slotS curSlot false s14 = .ok r2 s15 ∧ StackRoom s15 16 ∧
    applyExecSpread m pL pS (s.readU64 (args + TradeArgs.qtyOff))
      (s.readU64 (args + TradeArgs.execPriceOff)) true s15 = .ok () sS' ∧
    (s.readU64 (args + TradeArgs.execPriceOff) = 0 ∨
      s.readU64 (args + TradeArgs.execPriceOff) = (Market.read s15 m).markPrice ∨
      (if s.readU64 (args + TradeArgs.execPriceOff) > (Market.read s15 m).markPrice then
          s.readU64 (args + TradeArgs.execPriceOff) - (Market.read s15 m).markPrice
        else (Market.read s15 m).markPrice - s.readU64 (args + TradeArgs.execPriceOff)).toNat ≤
        (Market.read s15 m).markPrice.toNat *
          ((Market.read s15 m).imBps - (Market.read s15 m).mmBps).toNat / BPS_DEN.toNat)
/-- **F-12 (open arm of `tradeCore`).** For a successful compiled `tradeCore` with `mode = 0` on valid
accounts, the exec-price spread step is the default-clamped `applyExecSpread` on the market at the
call state `sS` (after both legs were allocated and settled): either `execPrice = 0` (no spread),
`execPrice = markP`, or `|execPrice − markP| ≤ ⌊markP · (imBps − mmBps) / BPS_DEN⌋`. -/
theorem tradeCore_mode0_spread_band {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s s' : SvmState} (hSp : StackRoom s 800) (hMode : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore d m pL pS args s = .ok () s') : Mode0Spread d m pL pS args s := by
  unfold tradeCore at h
  svm_symexec h using [cc_clock, checkOracleFresh]
  peel h with slotL s12 hAllocL
  obtain ⟨hiL, -, -, -, -, -, sp12, -⟩ := findOrAllocLegSlot_pres qf.pfL _ _ hAllocL
  peel h with slotS s13 hAllocS
  obtain ⟨hiS, -, -, -, -, -, sp13, -⟩ := findOrAllocLegSlot_pres qf.pfS _ _ hAllocS
  have hSp13 := InvMkt.sr_of_sp (InvMkt.sr_of_sp (hstack.room_after (need := 760) hSp) sp12) sp13
  svm_symexec h
  peel h with r1 s14 hSetL
  have frL := settleAndRefreshLeg_frame qf.pfL hiL (hSp13.mono (by omega)) hSetL
  have hSp14 := frL.stack.room_after (need := 704) hSp13
  peel h with r2 s15 hSetS
  have frS := settleAndRefreshLeg_frame qf.pfS hiS (hSp14.mono (by omega)) hSetS
  have hRoom : StackRoom s15 16 := frS.stack.room_after (hSp14.mono (by decide))
  peel h with ⟨⟩ s16 hSpr
  exact ⟨_, _, s12, s13, s14, s15, s16, slotL, slotS, r1, r2, (kernelClock_iff _ _ _).mpr hgetClockSlot, hAllocL,
    hAllocS, hSetL, hSetS, hRoom, hSpr,
    applyExecSpread_clamp_band _ _ _ _ _ _ _ (Nat.le_trans (by decide) hRoom.1) hSpr⟩
/-- **F-12 (Op 11, open arm end-to-end).** The arguments used by the selected Core call to produce
`post` carry the instruction mode, quantity, and execution price. In mode `0`, `Mode0Spread` identifies
the successful `applyExecSpread` call on that execution prefix and gives the price band at its call state. -/
theorem handleTrade_open_arm_spread_band {input : Ptr} {s post : SvmState}
    (hLo : 1000 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hQF : ∀ (dex mkt pflL ownerL pflS ownerS : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input s =
        .ok (dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid) s →
      QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
        (AccountView.dataPtr pflS)) (h : Percolator.Core.TradeAndLiqOps.handleTrade input s = .ok () post) :
    ∃ (dex mkt pflL ownerL pflS ownerS : AccountView) (ix : LeanSVM.ByteSlice) (pid args : Ptr) (sA : SvmState),
      Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input s =
        .ok (dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid) s ∧
      args = s.stackSp - 8 - 40 - 40 ∧
      sA.readU8 (args + TradeArgs.modeOff) = s.readU8 (ix.ptr + 1) ∧
      sA.readU64 (args + TradeArgs.qtyOff) = s.readU64 (ix.ptr + 2) ∧
      sA.readU64 (args + TradeArgs.execPriceOff) = (if ix.len ≥ 18 then s.readU64 (ix.ptr + 10) else 0) ∧
      ((s.readU8 (ix.ptr + 1) = 4 ∧
          tradeNettedCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
            (AccountView.dataPtr pflS) args sA = .ok () post) ∨
        (s.readU8 (ix.ptr + 1) ≠ 4 ∧
          tradeCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
            (AccountView.dataPtr pflS) args sA = .ok () post)) ∧
      (s.readU8 (ix.ptr + 1) = 0 →
        Mode0Spread (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
          (AccountView.dataPtr pflS) args sA) := by
  obtain ⟨_, _, _, _, _, _, _, _, args, sA, hU, -, hargs, -, hSpA, hM8, -, hQty, hPrice, hCore⟩ :=
    handleTrade_arg_wiring (by omega) hHi h
  refine ⟨_, _, _, _, _, _, _, _, args, sA, hU, hargs, hM8, hQty, hPrice, hCore, fun hmode => ?_⟩
  have hSp800 : StackRoom sA 800 := ⟨hSpA ▸ hargs ▸ by u64_arith, hSpA ▸ hargs ▸ by u64_arith⟩
  rcases hCore with ⟨h4, -⟩ | ⟨-, hTC⟩
  · exact absurd (hmode.symm.trans h4) (by decide)
  · exact tradeCore_mode0_spread_band (hQF _ _ _ _ _ _ _ _ hU) hSp800 (hM8.trans hmode) hTC
end Percolator.Verify.AbstractCoreExactRules
/-! Hygiene (no unconstrained existentials, strictly standard axioms) for this file's namespace. -/
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreExactRules."
