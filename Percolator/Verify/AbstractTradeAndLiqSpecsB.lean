import Percolator.Verify.AbstractTradeAndLiqSpecsA
/-! Liquidation, resolved-claim, refresh and dead-leg handler specs, the bankruptcy-probe readback and the
matcher CPI frames. -/
namespace Percolator.Verify.AbstractTradeAndLiqSpecs
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open WireAuto.CpiBufAuto Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs (succ_toNat lt8_of_not_ge ge8_of_ge)
open Lean in
local elab "ta_priv% " id:ident : term => pure (mkConst (mkPrivateNameCore `Percolator.Core.TradeAndLiqOps
    (`Percolator.Core.TradeAndLiqOps ++ id.getId)))
theorem conditionalRead {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {x y : α} {r : β} (run : (if c then a >>= f else b >>= f) s = .ok r t)
    (ha : a s = .ok x s) (hb : b s = .ok y s) : f (if c then x else y) s = .ok r t := by
  by_cases hc : c
  all_goals simpa only [hc, ↓reduceIte, Bind.bind, SolanaM.bind, ha, hb] using run
private theorem ta_alloc {β : Type} {n : UInt64} {f : Ptr → SolanaM β} {r : β} {s s' : SvmState}
    (h : (stackAlloc n >>= f) s = .ok r s') : ∃ s₁, s₁ = withStackSp s (s.stackSp - ((n + 7) &&&
      0xFFFFFFFFFFFFFFF8)) ∧ f (s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8)) s₁ = .ok r s' := by
  obtain ⟨p, s₁, h1, h2⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (stackAlloc_ok_iff ..).mp h1
  exact ⟨_, rfl, h2⟩
private theorem ta_k : (8 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8 = 8 ∧ (40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by
  decide
private theorem ta_xfer {β : Type} {tp src mint dst auth : AccountView} {amt : UInt64} {dec : UInt8} {tag : UInt32}
    {seed : Ptr} {bump : UInt8} {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (CPI.tokenTransferCheckedSigned tp src mint dst auth amt dec tag seed bump >>= f) s = .ok r s') :
    ∃ s₁, CPI.tokenTransferCheckedSigned tp src mint dst auth amt dec tag seed bump s = .ok () s₁ :=
  let ⟨_, s₁, h1, _⟩ := (bind_ok_iff ..).mp h
  ⟨s₁, h1⟩
private theorem ta_fee {a b m : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (if m < a + b then m else a + b).toNat = liquidationFee m.toNat a.toNat b.toNat := by
  unfold liquidationFee
  split
  all_goals u64_arith
private theorem findLeg_readOnly {f mid i found : UInt64} {s t : SvmState}
    (h : findLegLoop f mid i s = .ok found t) : t = s := (Specs.findLegLoop_spec _ _ _ _ _ _ h).1
/-- THE one symbolic execution of a successful `handleLiquidate` (Op 12), chained from `input` and `s`: the
parsed accounts, the clock sample `slot`, the leg `i` its `findLegLoop` selects, and `settled` after that leg is
settled with bankruptcy flag `mode == 0` (`mode` is instruction byte 1). `trail`/`trailCnt` are the outputs of the
source's own block `liqTrail` on the instruction's account count and mode. The freshness loop succeeds on
`liqFreshState`, the two equity sums do not overflow, the liquidatable guard holds, and the fee is capped. -/
theorem handleLiquidate_spec {input : Ptr} {s post : SvmState} (h : handleLiquidate input s = .ok () post) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid trail : Ptr)
    (parsed clockPost settled afterFresh : SvmState) (slot i shortfall trailCnt maxFee fee : UInt64),
    LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) parsed ∧
    Percolator.Core.Kernels.getClockSlot parsed = .ok slot clockPost ∧
    findLegLoop victim.dataPtr (clockPost.readU64 (mkt.dataPtr + Market.marketIdOff)) 0 clockPost = .ok i clockPost ∧
    i < MAX_LEGS ∧ settleAndRefreshLeg dex.dataPtr mkt.dataPtr victim.dataPtr i slot
      ((if slice.len > 1 then parsed.readU8 (slice.ptr + 1) else 0) == 0) clockPost = .ok shortfall settled ∧
    liqTrail (parsed.readU64 input) (if slice.len > 1 then parsed.readU8 (slice.ptr + 1) else 0) tokProg
      (liqArrState settled mkt) = .ok (trail, trailCnt) (liqArrState settled mkt) ∧
    checkAllLegsFreshLoop victim.dataPtr (settled.stackSp - 8 - 40) slot 0 false
      (liqFreshState settled mkt pid trail trailCnt) = .ok () afterFresh ∧
    (PortfolioHeader.read settled victim.dataPtr).capital.toNat + (legAt settled victim.dataPtr i).lockedMm.toNat <
      2 ^ 64 ∧ ((PortfolioHeader.read settled victim.dataPtr).capital +
      (legAt settled victim.dataPtr i).lockedMm).toNat + (legAt settled victim.dataPtr i).posPnl.toNat < 2 ^ 64 ∧
    (shortfall > 0 ∨ (PortfolioHeader.read settled victim.dataPtr).capital + (legAt settled victim.dataPtr i).lockedMm +
      (legAt settled victim.dataPtr i).posPnl < (legAt settled victim.dataPtr i).cachedMm) ∧
    fee.toNat = liquidationFee maxFee.toNat (PortfolioHeader.read settled victim.dataPtr).capital.toNat
      (legAt settled victim.dataPtr i).lockedMm.toNat ∧ LiquidationFeeTransfer dex liqTok mint vault tokProg fee := by
  unfold handleLiquidate at h
  peel h with ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩ parsed hParse
  iterate 2
    svm_symexec h
    replace h := conditionalRead (HandlerStepAuto.step_if_bind h) rfl rfl
  svm_symexec h using [ta_priv% checkDexMarketPortfolio,
    Percolator.Core.Kernels.checkDexVaultAndMint, Percolator.Core.Kernels.checkTokenProg]
  peel h with slot clockPost hClock
  svm_symexec h using [Percolator.Core.Kernels.checkOracleFresh, findLeg_readOnly]
  subst_vars
  peel h with shortfall settled hSettle
  svm_symexec +split h using [ta_alloc]
  all_goals
    subst_vars
    simp only [ta_k, UInt64.add_zero] at *
    peel h with _ afterFresh hFresh
    svm_symexec h using [Percolator.Core.Kernels.sideEffQty]
    iterate 3 skipStep h
    peel h with maxFee s3 hM
    refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, _, parsed, _, settled, afterFresh, slot, _,
      shortfall, _, maxFee, _, hParse, hClock, hfindLegLoop, hreq_3, hSettle, ?_, hFresh, hadd, hadd_1,
      by assumption, ta_fee hadd, ?_⟩
    · simp [liqTrail, liqArrState, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, Pure.pure, *]
    rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    all_goals
      first
      | svm_symexec h
        iterate 3 skipStep h
        svm_symexec h
      | skip
    all_goals
      rcases ifRun h with ⟨_, h⟩ | ⟨hz, -⟩
      · svm_symexec +split h using [ta_xfer]
        all_goals exact Or.inr ⟨_, _, _, _, htokenTransferCheckedSigned⟩
      · exact Or.inl (Percolator.Core.Kernels.Specs.u64_eq_zero_of_not_pos hz)
def resolvedPayout (market : Market) (leg : Leg) : Nat :=
  leg.posPnl.toNat * market.resolvedNum.toNat / market.resolvedDen.toNat
open Percolator.Core.Kernels.Specs (PFrame Ctx freeLegIfEmpty_spec u64_add_toNat u64_eq_zero_of_not_pos) in
/-- A successful claim (Op 17), chained from `input` and `s`: the leg `i` its `findLegLoop` selects on the resolved
market is flat. Under the account layout and 8 bytes of stack, `resolvedPayout` fits the market's realized pool,
the portfolio's capital at `post` (after the dust sweep) is its entry capital plus that payout, and the claimed
leg's `posPnl` and `resolvedPayout` at `post` are both `0` (post-state of this run only). -/
theorem handleClaimResolved_spec {input : Ptr} {s post : SvmState} (h : handleClaimResolved input s = .ok () post) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr) (parsed : SvmState) (i : UInt64),
    DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) parsed ∧
    findLegLoop pfl.dataPtr (Market.read parsed mkt.dataPtr).marketId 0 parsed = .ok i parsed ∧ i.toNat < 8 ∧
    (Market.read parsed mkt.dataPtr).status = STATUS_RESOLVED ∧ (legAt parsed pfl.dataPtr i).side = SIDE_FLAT ∧
    (legAt parsed pfl.dataPtr i).rawBasis = 0 ∧ (PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr → StackRoom parsed 8 →
      resolvedPayout (Market.read parsed mkt.dataPtr) (legAt parsed pfl.dataPtr i) ≤
        (Market.read parsed mkt.dataPtr).realizedPool.toNat ∧
      (PortfolioHeader.read post pfl.dataPtr).capital.toNat = (PortfolioHeader.read parsed pfl.dataPtr).capital.toNat +
        resolvedPayout (Market.read parsed mkt.dataPtr) (legAt parsed pfl.dataPtr i) ∧
      (legAt post pfl.dataPtr i).posPnl = 0 ∧
      resolvedPayout (Market.read post mkt.dataPtr) (legAt post pfl.dataPtr i) = 0) := by
  unfold handleClaimResolved at h
  peel h with ⟨dex, mkt, pfl, slice, pid⟩ parsed hParse
  svm_symexec h using [ta_priv% checkDexMarketPortfolio, findLeg_readOnly]
  subst_vars
  have hi := UInt64.lt_iff_toNat_lt.mp hreq_1
  refine ⟨dex, mkt, pfl, slice, pid, _, _, hParse, hfindLegLoop, hi, hreq, hreq_2.1, hreq_2.2, fun pf room => ?_⟩
  have f := pf.leg hi
  obtain ⟨pay, beforePay, hPay, h⟩ := KernelSpecs.do_if_val_jp_ok h
  obtain ⟨hp, c⟩ : pay.toNat = resolvedPayout (Market.read parsed₁ mkt.dataPtr) (legAt parsed₁ pfl.dataPtr slotIdx) ∧
      Ctx parsed₁ beforePay dex.dataPtr mkt.dataPtr pfl.dataPtr (legPtrAt pfl.dataPtr slotIdx) (Dex.read parsed₁ _)
        (Market.read parsed₁ _) (PortfolioHeader.read parsed₁ _) (Leg.read parsed₁ _) := by
    split at hPay
    · rename_i hZero
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hPay
      refine ⟨?_, Ctx.init⟩
      change (_ == 0 || (legAt _ _ _).posPnl == 0) = true at hZero
      rcases (Bool.or_eq_true ..).mp hZero with h0 | h0
      all_goals simp [resolvedPayout, Market.read, beq_iff_eq.mp h0]
    · exact ⟨(MathAuto.mulDiv64_lift room.1 hPay).2.1, Ctx.init.stackOnly f (Specs.mulDiv64_step room hPay).2.2.2.1⟩
  split at h
  all_goals ctx_peel h
  all_goals split at h
  all_goals ctx_peel h
  all_goals
    bdn _ _ hFree
    obtain ⟨hSwH, hSwL⟩ := sweepResolvedDust_preserves_pfl pf h
    obtain ⟨-, hClr, hKeep, -, hFrH, -⟩ := freeLegIfEmpty_spec pf _ hi _ _ hFree
    have hPos : (legAt post pfl.dataPtr slotIdx).posPnl = 0 := by
      change (Leg.read post (legPtrAt pfl.dataPtr slotIdx)).posPnl = 0
      rw [hSwL slotIdx hi]
      exact if he : _ then (hClr he).symm ▸ rfl else (hKeep he).symm ▸ c.rl.symm ▸ rfl
    rw [hSwH, hFrH, c.rh, ← hp]
    exact ⟨by first | assumption | exact u64_eq_zero_of_not_pos ‹¬pay > 0› ▸ Nat.zero_le _,
      by first | exact u64_add_toNat (by assumption) | exact u64_eq_zero_of_not_pos ‹¬pay > 0› ▸ rfl,
      hPos, by simp [resolvedPayout, hPos]⟩
/-- The selected slot and the clock sample are shared by both successful
refresh branches. A normal refresh may subsequently free the slot. -/
theorem handleRefreshLeg_spec {input : Ptr} {s post : SvmState} (h : handleRefreshLeg input s = .ok () post) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
    (parsed clockPre clockPost afterFind : SvmState) (slot i : UInt64) (flag : UInt8),
    DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) parsed ∧
    Percolator.Core.Kernels.getClockSlot clockPre = .ok slot clockPost ∧ i.toNat < 8 ∧
    flag = (if slice.len ≥ 2 then afterFind.readU8 (slice.ptr + 1) else 0) ∧ ((flag = 2 ∧ ∃ probePre marked : SvmState,
    Leg.set_bankruptMark (legPtrAt (AccountView.dataPtr pfl) i) 1 probePre = .ok () marked ∧
    Leg.set_lastRefreshSlot (legPtrAt (AccountView.dataPtr pfl) i) slot marked = .ok () post) ∨
    (flag = 0 ∧ ∃ shortfall : UInt64, ∃ settled : SvmState,
    settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
    (AccountView.dataPtr pfl) i slot false afterFind = .ok shortfall settled ∧
    freeLegIfEmpty (AccountView.dataPtr pfl) i settled = .ok () post)) := by
  unfold handleRefreshLeg at h
  peel h with ⟨dex, mkt, pfl, slice, pid⟩ parsed hParse
  iterate 3 skipStep h
  svm_symexec h
  peel h with slot clockPost hClock
  svm_symexec h using [findLeg_readOnly]
  svm_symexec +split h 2
  all_goals
    refine ⟨dex, mkt, pfl, slice, pid, parsed, _, clockPost, clockPost₁, slot, _, _, hParse, hClock,
      UInt64.lt_iff_toNat_lt.mp hreq_1, by first | exact (ite_eq_left hc).symm | exact (ite_eq_right hc).symm, ?_⟩
    rcases ifRun h with ⟨probe, h⟩ | ⟨_, h⟩
    · refine Or.inl ⟨beq_iff_eq.mp probe, ?_⟩
      iterate 3 skipStep h
      obtain ⟨_, _, _, h⟩ := KernelSpecs.do_if_val_jp_ok h
      iterate 9 skipStep h
      exact ((bind_ok_iff _ _ _ _ _).mp h).elim fun _ ⟨m, h1, h2⟩ => ⟨_, m, h1, h2⟩
    · obtain ⟨zero, h⟩ := bind_require_ok h
      exact Or.inr ⟨beq_iff_eq.mp zero, (bind_ok_iff _ _ _ _ _).mp h⟩
/-- Typed record readback and array frame for the two stores of a bankruptcy probe. The frame hypotheses describe the
account layout, independently of the probe's arithmetic checks. -/
theorem bankruptProbe_readback {d f i slot : Ptr} {pre marked post : SvmState}
    (hf : SpanValid f portfolioLayout.totalSize) (hd : SpanValid d Dex.size)
    (hdf : spansDisjoint d Dex.size f portfolioLayout.totalSize) (hi : i.toNat < 8)
    (hMark : Leg.set_bankruptMark (legPtrAt f i) 1 pre = .ok () marked)
    (hStamp : Leg.set_lastRefreshSlot (legPtrAt f i) slot marked = .ok () post) :
    legAt post f i = { legAt pre f i with bankruptMark := 1, lastRefreshSlot := slot } ∧
    PortfolioHeader.read post f = PortfolioHeader.read pre f ∧ Dex.read post d = Dex.read pre d ∧
    ∀ j : UInt64, j.toNat < 8 → j ≠ i → legAt post f j = legAt pre f j := by
  have hArray := portfolioLayout.frame_of_spanValid hf
  have hv : SpanValid (legPtrAt f i) Leg.size := portfolioLayout.slot_spanValid hArray hi
  have mark := Leg.set_bankruptMark_memStackOr_struct _ _ _ _ hv hMark
  have stamp := Leg.set_lastRefreshSlot_memStackOr_struct _ _ _ _ hv hStamp
  have writes := mark.trans_same stamp
  refine ⟨?_, portfolioLayout.header_read_after_slot_memStackOr hArray hi writes,
    Dex.read_eq_of_memStackOr hd writes (fun _ hx hw => not_inSpan_of_spansDisjoint hdf
      (Specs.legLayout.elemSpan_sub_totalSpan hf hi ((Specs.legLayout_ptr f i).symm ▸ hw)) hx), fun j hj hne => ?_⟩
  · change Leg.read post (legPtrAt f i) =
      { Leg.read pre (legPtrAt f i) with bankruptMark := 1, lastRefreshSlot := slot }
    svm_field_eq
  · exact Leg.read_eq_of_memStackOr (portfolioLayout.slot_spanValid hArray hj) writes
      (fun _ => not_inSpan_of_spansDisjoint (portfolioLayout.slot_disj_other hArray hi hj hne.symm))
private theorem packedMask (size tag : UInt64) (ht : tag &&& 3 = tag) : (((size <<< 8) ||| tag) &&& 3) = tag := by
  have h3 (x : UInt64) : (x &&& 3).toNat = x.toNat % 2 ^ 2 := by
    rw [UInt64.toNat_and, show (3 : UInt64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  apply UInt64.toNat_inj.mp
  rw [h3, UInt64.toNat_or, Nat.or_mod_two_pow, ← h3 tag, ht, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (8 : UInt64).toNat % 64 = 8 from rfl, show size.toNat * 2 ^ 8 % 2 ^ 64 % 2 ^ 2 = 0 by omega, Nat.zero_or]
/-- The two account counts used by this handler have the same executable CPI body as the TypedCpiExt wrapper. The
wrapper's additional count guard reduces to true in both cases. -/
theorem matcherCpi_single {prog ctx req : Ptr} {size : UInt64} : cpiCallMatcher prog ctx 0 0 req ((size <<< 8) ||| 1) =
    callExternalSigned1 prog ⟨req, ((size <<< 8) ||| 1) >>> 8⟩ ctx 1 := by
  unfold cpiCallMatcher callExternalSigned1 callExternalSigned
  simp (config := { decide := true }) only [packedMask size 1 (by decide), ↓reduceIte, beq_self_eq_true, Bool.true_or,
    show SolanaM.require true Err.invalidInstructionData = pure () by rfl, pure_bind]
theorem matcherCpi_three {prog ctx extra lp req : Ptr} {size : UInt64} :
    cpiCallMatcher prog ctx extra lp req ((size <<< 8) ||| 3) =
    callExternalSigned3 prog ⟨req, ((size <<< 8) ||| 3) >>> 8⟩ ctx 1 extra 0 lp 0 := by
  unfold cpiCallMatcher callExternalSigned3 callExternalSigned
  simp (config := { decide := true }) only [packedMask size 3 (by decide), ↓reduceIte, beq_self_eq_true, Bool.or_true,
    show SolanaM.require true Err.invalidInstructionData = pure () by rfl, pure_bind, bind_assoc]
section MatcherCpiFrame
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}
  (b : TxSlotBundle c metas signers ix progId n)
/-- Every canonical account other than the context keeps its account data across the one-account matcher call. The frame
applies to any CPI handler, including one governed by `CpiPolicyAgave`. -/
theorem matcherCpi_single_preserves {ctx : Fin n} {callee request size : Ptr} {pre post : SvmState} {dirty : List Nat}
    (hCtx : b.nonDup ctx = true) (hPre : MemStackOr b.sPre pre (b.inDirtySlots dirty))
    (hHeader : AccMemUnchanged b.sPre pre (b.slotPtr ctx.val) 88) (room : StackRoom pre 257)
    (h : cpiCallMatcher callee (b.slotPtr ctx.val) 0 0 request ((size <<< 8) ||| 1) pre = .ok () post) :
    ∀ j : Fin n, b.nonDup j = true → j ≠ ctx →
    AccMemUnchanged pre post (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := fun j hNd hNe =>
  ((b.callExternalSigned1_bundle_preserves_other_slots hCtx hPre hHeader room.1 room.2
    (matcherCpi_single ▸ h)).2.2.2.2.2.2 j hNd (by simpa using fun he => hNe (Fin.ext he))).2
/-- The same isolation holds with the extra account and the LP portfolio passed
read-only. The quantified slots include the DEX, both portfolios and the markets. -/
theorem matcherCpi_three_preserves {ctx extra lp : Fin n} {callee request size : Ptr}
    {pre post : SvmState} {dirty : List Nat}
    (hCtx : b.nonDup ctx = true) (hExtra : b.nonDup extra = true) (hLp : b.nonDup lp = true)
    (hPre : MemStackOr b.sPre pre (b.inDirtySlots dirty)) (hHeader : AccMemUnchanged b.sPre pre (b.slotPtr ctx.val) 88)
    (hExtraHeader : AccMemUnchanged b.sPre pre (b.slotPtr extra.val) 88)
    (hLpHeader : AccMemUnchanged b.sPre pre (b.slotPtr lp.val) 88) (room : StackRoom pre 257)
    (h : cpiCallMatcher callee (b.slotPtr ctx.val) (b.slotPtr extra.val) (b.slotPtr lp.val)
    request ((size <<< 8) ||| 3) pre = .ok () post) : ∀ j : Fin n, b.nonDup j = true → j ≠ ctx →
    AccMemUnchanged pre post (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := fun j hNd hNe =>
  ((b.callExternalSigned3_bundle_preserves_other_slots hCtx hExtra hLp hPre hHeader hExtraHeader hLpHeader room.1
    room.2 (matcherCpi_three ▸ h)).2.2.2.2.2.2 j hNd (by simpa using fun he => hNe (Fin.ext he))).2
end MatcherCpiFrame
/-- Successful clearing flattens the target position and decreases the market's active-position count by one at the
checked subtraction. In an active market, the close kernel additionally requires the selected side's OI to be zero. -/
theorem handleClearDeadLeg_spec {input : Ptr} {s post : SvmState} (h : handleClearDeadLeg input s = .ok () post) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
    (parsed beforeClose beforeFlat afterSide beforeCount afterCount : SvmState)
    (i slot raw count : UInt64) (status side : UInt8),
    DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) parsed ∧
    i.toNat < 8 ∧ (status = STATUS_ACTIVE ∨ status = STATUS_WINDDOWN) ∧ side ≠ SIDE_FLAT ∧ 0 < raw ∧
    closeSingleLegSide (AccountView.dataPtr mkt) (if side = SIDE_LONG then Market.oiLongOff else Market.oiShortOff)
    (if side = SIDE_LONG then Market.rawBasisLongOff else Market.rawBasisShortOff)
    (if side = SIDE_LONG then Market.adlLongOff else Market.adlShortOff)
    raw (status == STATUS_WINDDOWN) beforeClose = .ok () beforeFlat ∧
    Leg.set_side (legPtrAt (AccountView.dataPtr pfl) i) SIDE_FLAT beforeFlat = .ok () afterSide ∧
    Leg.set_rawBasis (legPtrAt (AccountView.dataPtr pfl) i) 0 afterSide = .ok () beforeCount ∧
    (Market.sub_activeLegs (AccountView.dataPtr mkt) 1) beforeCount = .ok count afterCount ∧
    count.toNat + 1 = (Market.read beforeCount (AccountView.dataPtr mkt)).activeLegs.toNat ∧ ∃ synced : SvmState,
    syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) i slot afterCount = .ok () synced ∧
    freeLegIfEmpty (AccountView.dataPtr pfl) i synced = .ok () post := by
  unfold handleClearDeadLeg at h
  peel h with ⟨dex, mkt, pfl, slice, pid⟩ parsed hParse
  iterate 3 skipStep h
  svm_symexec h
  peel h with slot clockPost hClock
  svm_symexec h using [findLeg_readOnly]
  peel h with sf settled hSettle
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  case' inl =>
    iterate 3 skipStep h
    rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    all_goals iterate 8 skipStep h
  all_goals svm_symexec +split h
  all_goals
    peel h with _ beforeFlat hClose
    peel h with _ afterSide hSetSide
    peel h with _ beforeCount hSetRaw
    peel h with count afterCount hCount
    peel h with _ synced hSync
    obtain ⟨hEnough, _, hCountNat, _⟩ := (subU64At_ok_iff ..).mp hCount
    exact ⟨dex, mkt, pfl, slice, pid, parsed, _, beforeFlat, afterSide, beforeCount, afterCount, _, slot, _, count,
      _, _, hParse, UInt64.lt_iff_toNat_lt.mp hreq_1, hreq, hreq_2.1, hreq_2.2, by simpa [hc] using hClose, hSetSide,
      hSetRaw, hCount, (congrArg (· + 1) hCountNat).trans (Nat.sub_add_cancel hEnough), synced, hSync, h⟩
end Percolator.Verify.AbstractTradeAndLiqSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeAndLiqSpecs."
