import LeanSVM.Verify
import LeanSVM.Verify.StructFrameAuto
import Percolator.Core.TradeAndLiqOps
import Percolator.Verify.AbstractKernelSpecs
/-! Successful executions of the typed trading handlers, at the states where handlers read/write:
quote validation, freshness walks, the IM check and the `handleTrade` signer prefix. -/
namespace Percolator.Verify.AbstractTradeAndLiqSpecs
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open WireAuto.CpiBufAuto
open Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels hiding getClockSlot
scoped macro "peel " h:ident " with " v:rcasesPat st:ident run:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)
scoped macro "skipStep " h:ident : tactic => `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)
theorem ifRun {α : Type} {p : Prop} [Decidable p] {a b : SolanaM α}
    {s t : SvmState} {v : α} (h : (if p then a else b) s = .ok v t) : (p ∧ a s = .ok v t) ∨ (¬ p ∧ b s = .ok v t) :=
  if hp : p then .inl ⟨hp, by simpa only [ite_eq_left hp] using h⟩
  else .inr ⟨hp, by simpa only [ite_eq_right hp] using h⟩
/-- A typed view of the portfolio slot at the runtime address. -/
abbrev legAt (s : SvmState) (portfolio i : Ptr) : Leg := portfolioLayout.readSlot s portfolio i
theorem nextIndex {i : UInt64} (hi : i.toNat < 8) : (i + 1).toNat = i.toNat + 1 :=
  Percolator.Core.Kernels.Specs.succ_toNat hi
/-- The quote header in any successful validation has the requested sequence. -/
theorem matcherHeader_valid {p seq : UInt64} {s t : SvmState} (h : validateMatcherHeader p seq s = .ok () t) :
    let hdr := MatcherRetHeader.read s p
    hdr.magic = MAGIC_MRET ∧ hdr.status = 0 ∧ hdr.seq = seq ∧ t = s := by
  svm_symexec h using [validateMatcherHeader]
  exact ⟨hreq.1.1, hreq.1.2, hreq.2, hpost⟩
/-- Exact bounds, including the economic buy/sell limit, on a returned quote. -/
theorem matcherLeg_valid {p maxQty limitPrice : UInt64} {buy : UInt8} {price qty : UInt64} {s t : SvmState}
    (h : validateMatcherLeg p maxQty limitPrice buy s = .ok (price, qty) t) :
    price = s.readU64 (p + 0) ∧ qty = s.readU64 (p + 8) ∧ 0 < price ∧ price ≤ MAX_PRICE ∧ 0 < qty ∧
    qty ≤ maxQty ∧ (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) ∧
    (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) ∧ t = s := by
  svm_symexec +split h using [validateMatcherLeg]
  all_goals
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret
    refine ⟨rfl, rfl, hreq.1.1.1, hreq.1.1.2, hreq.1.2, hreq.2, ?_, ?_, hpost⟩
    all_goals first | exact fun _ _ => hreq_1 | exact fun hl _ => absurd hl hc | exact fun _ hb => absurd hb hc_1
open Percolator.Core.Kernels.Specs (succ_toNat lt8_of_not_ge ge8_of_ge)
theorem findMktInArrLoop_pure (mktArr lpKey i count : UInt64) :
    PureM (findMktInArrLoop mktArr lpKey i count) := by
  intro s r t h
  unfold findMktInArrLoop at h
  svm_symexec +split h
  all_goals first | exact hpost | exact findMktInArrLoop_pure mktArr lpKey (i + 1) count s r t h
termination_by count.toNat - i.toNat
decreasing_by all_goals svm_u64_arith
/-- Trailing market lookup reads memory and identifies a matching canonical slot on a hit. -/
theorem findMktInTrailLoop_readback {cur key count m : Ptr} {s t : SvmState}
    (h : findMktInTrailLoop cur key count s = .ok m t) :
    t = s ∧ (m ≠ 0 → accKey s m = readPubkey s key ∧ s.mem m = ABI.nonDupMarker) := by
  unfold findMktInTrailLoop at h
  svm_symexec +split h
  all_goals first
    | exact findMktInTrailLoop_readback h
    | exact ⟨hpost, fun hn => absurd hret hn⟩
    | exact ⟨hpost, fun _ => hret ▸ ⟨hc_2, hc_1⟩⟩
termination_by count.toNat
decreasing_by all_goals svm_u64_arith
private theorem verifyLegMktFresh_rule {pflData lp freshCtx curSlot : UInt64} {rl : Bool} {s s' : SvmState}
    (h : verifyLegMktFresh pflData lp freshCtx curSlot rl s = .ok () s')
    (hSp : StackRoom s (if rl then 40 else 24)) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' (if rl then 40 else 24) := by
  unfold verifyLegMktFresh verifyLegFreshAgainstMkt at h
  cases rl
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true] at hSp h ⊢
    svm_symexec +split h using [findMktInArrLoop_pure, findMktInTrailLoop_readback, effQtyCeil, Specs.margin_frame,
      Specs.ceilSat_frame]
    all_goals
      subst_vars
      first
      | exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by svm_step_compose)
      | exact AccountFrameAuto.StepFrame.iff_symFrame.mp (.refl _ _ _)
theorem verifyLegMktFresh_spec (pflData lp freshCtx curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hSp : StackRoom s (if requireLocked then 40 else 24))
    (hok : verifyLegMktFresh pflData lp freshCtx curSlot requireLocked s = .ok () s') :
    KernelSpecs.AccMemUnchanged s s' ∧ StackStep s s' (if requireLocked then 40 else 24) := by
  have ⟨frame, stack⟩ := verifyLegMktFresh_rule hok hSp
  exact ⟨fun x hx => frame.mem x (not_or_intro (fun lt => hx (Nat.lt_of_lt_of_le lt hSp.2)) id), stack⟩
/-- Freshness of leg `j` of `p` at `s`, as enforced by one `checkAllLegsFreshLoop` iteration. -/
private def LegFreshAt (s : SvmState) (p cur j : UInt64) (rl : Bool) : Prop :=
  let L := Leg.read s (legPtrAt p j)
  L.active ≠ 0 → L.side ≠ SIDE_FLAT →
    L.lastRefreshSlot = cur ∧ (rl = true → L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm)
theorem freshLoop_frame {p : Ptr} (pf : portfolioLayout.frame p)
    (fc cur idx : UInt64) (rl : Bool) {s s' : SvmState}
    (hSp : StackRoom s ((8 - idx.toNat) * if rl then 40 else 24))
    (h : checkAllLegsFreshLoop p fc cur idx rl s = .ok () s') :
    AccountFrameAuto.StepFrame (fun _ => False) ((8 - idx.toNat) * if rl then 40 else 24) s s' ∧
    ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      let L := Leg.read s' (legPtrAt p j)
      L.active ≠ 0 → L.side ≠ SIDE_FLAT →
        L.lastRefreshSlot = cur ∧ (rl = true → L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm) := by
  induction idx using checkAllLegsFreshLoop.induct p generalizing s with
  | case1 idx hge =>
    rw [checkAllLegsFreshLoop, dite_eq_left hge] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨AccountFrameAuto.StepFrame.refl _ _ _, fun j hj hj8 => absurd (ge8_of_ge hge) (by omega)⟩
  | case2 idx hlt ih =>
    have h8 := lt8_of_not_ge hlt
    have hs := succ_toNat h8
    have room : StackRoom s (if rl then 40 else 24) := hSp.mono (by grind)
    have hfin {sMid} (hMid : AccountFrameAuto.StepFrame (fun _ => False) (if rl then 40 else 24) s sMid)
        (hNext : checkAllLegsFreshLoop p fc cur (idx + 1) rl sMid = .ok () s') (hIdx : LegFreshAt s p cur idx rl) := by
      obtain ⟨hRest, hAll⟩ := ih (hMid.stack.room_after (hSp.mono (by grind))) hNext
      have hTot := (hMid.trans_same hRest).relax (k₂ := (8 - idx.toNat) * if rl then 40 else 24) (by grind)
      have valid : SpanValid (legPtrAt p idx) Leg.size := portfolioLayout.slot_spanValid pf h8
      have eq := Leg.read_eq_of_mem_agree valid (hTot.accMemUnchanged (Nat.le_trans hSp.2 valid.1) (fun _ _ => id))
      have here : LegFreshAt s' p cur idx rl := by simpa only [LegFreshAt, ← eq] using hIdx
      exact And.intro hTot (Specs.legRange_step (Q := fun j => LegFreshAt s' p cur j rl) h8 here hAll)
    rw [checkAllLegsFreshLoop, dite_eq_right hlt] at h
    svm_symexec +split h using [verifyLegMktFresh_rule]
    all_goals
      apply hfin (by svm_step_compose) h
      first
      | exact fun hA => absurd hA ‹_›
      | exact fun _ hS => absurd hS ‹_›
      | exact fun _ _ => ⟨‹_›, fun _ => ‹_›⟩
      | exact fun _ _ => ⟨‹_›, fun hr => absurd hr ‹_›⟩
/-- On a portfolio account, the per-index observations refer to a single
snapshot whenever the freshness loop has its stack budget. -/
theorem checkAllLegsFreshLoop_snapshot {portfolio context slot : Ptr} {locked : Bool}
    {s post : SvmState} (hp : portfolioLayout.frame portfolio) (room : StackRoom s (if locked then 320 else 192))
    (h : checkAllLegsFreshLoop portfolio context slot 0 locked s = .ok () post) :
    ∀ j : UInt64, j.toNat < 8 → (legAt s portfolio j).active ≠ 0 →
    (legAt s portfolio j).side ≠ SIDE_FLAT → (legAt s portfolio j).lastRefreshSlot = slot :=
  fun j hj ha hs => by
    have ⟨frame, visited⟩ := freshLoop_frame hp context slot 0 locked (room.mono (by grind)) h
    have valid := portfolioLayout.slot_spanValid hp hj
    have eq := Leg.read_eq_of_mem_agree valid (frame.accMemUnchanged (Nat.le_trans room.2 valid.1) (fun _ _ => id))
    change legAt post portfolio j = legAt s portfolio j at eq
    rw [← eq] at ha hs ⊢
    exact (visited j (Nat.zero_le _) hj ha hs).1
/-- Successful IM checking yields the exact capital inequality on the header
read after the freshness walk. -/
theorem requirePortfolioIm_header {portfolio context slot : Ptr} {s post : SvmState}
    (h : requirePortfolioIm portfolio context slot s = .ok () post) :
    checkAllLegsFreshLoop portfolio context slot 0 true s = .ok () post ∧
    (PortfolioHeader.read post portfolio).totalIm.toNat ≤ (PortfolioHeader.read post portfolio).capital.toNat +
    (PortfolioHeader.read post portfolio).totalLockedMm.toNat := by
  unfold requirePortfolioIm at h
  peel h with ⟨⟩ checked hFresh
  svm_symexec h
  exact hpost ▸ ⟨hFresh, Specs.u64_add_toNat hadd ▸ UInt64.le_iff_toNat_le.mp hreq⟩
private theorem ta_mdc {β : Type} {a b d : UInt64} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (mulDiv64Ceil a b d >>= f) s = .ok r s') : ∃ q s₁, f q s₁ = .ok r s' :=
  let ⟨q, s₁, _, h2⟩ := (bind_ok_iff ..).mp h
  ⟨q, s₁, h2⟩
/-- An opening execution of the bilateral core runs both IM checks after
crediting both legs. This applies to a mode-zero matcher settlement. -/
theorem tradeCore_openImChecks {dex market long short args : Ptr} {s post : SvmState}
    (mode : s.readU8 (args + TradeArgs.modeOff) = 0) (h : tradeCore dex market long short args s = .ok () post) :
    ∃ (context slot : UInt64) (beforeLong beforeShort : SvmState),
    requirePortfolioIm long context slot beforeLong = .ok () beforeShort ∧
    requirePortfolioIm short context slot beforeShort = .ok () post := by
  unfold tradeCore at h
  iterate 13
    svm_symexec h using [checkOracleFresh, ta_mdc]
    skipStep h
  rcases ifRun h with ⟨hPos, h⟩ | ⟨_, h⟩
  all_goals svm_symexec h
  all_goals
    try
      have := hPos
      iterate 2 skipStep h
      svm_symexec h
    iterate 2 skipStep h
    peel h with ⟨⟩ beforeShort hLong
    exact ⟨_, _, _, beforeShort, hLong, h⟩
/-- The bilateral trail starts after the raw slot 5 cursor. Advancing from
the canonical short-owner pointer would be wrong in the self-owner case. -/
theorem tradeTrailingCursor {s pre : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} {W : Ptr → Prop} (hv : ValidSerializedInput pre input specs ixLen)
    (hf : MemStackOr pre s W) (h4 : 4 < specs.length) (h5 : 5 < specs.length)
    (hFrame4 : ∀ x, inSpan (nthCursorAt input specs 4) (accHeaderSize (specs[4]'h4)) x → ¬ W x)
    (hFrame5 : ∀ x, inSpan (nthCursorAt input specs 5) (accHeaderSize (specs[5]'h5)) x → ¬ W x) : (do
        let ownerRaw ← AccountView.nextCursor (nthCursorAt input specs 4)
        AccountView.nextCursor ownerRaw) s = .ok (nthCursorAt input specs 6) s :=
  (bind_ok_iff ..).mpr ⟨_, s, (hf.validInput_cursor_readback hv h4 hFrame4).1,
    (hf.validInput_cursor_readback hv h5 hFrame5).1⟩
/-- The signer and alias checks are consequences of the handler's own successful
prefix. The short owner is stated at the logical slot, including a slot-3 stub. -/
theorem handleTrade_spec {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {post : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (h : handleTrade ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ b : TradePrefixAccs.Bundle c metas signers ix progId, b.ownerLKey ∈ signers ∧ b.ownerSKey ∈ signers ∧
    (b.ownerSCanon.val = 5 ∨ b.ownerSCanon.val = 3) ∧ b.pflLKey ≠ b.pflSKey := by
  unfold handleTrade at h
  peel h with ⟨dex, mkt, pflL, ownerL, pflS, ownerS, slice, pid⟩ pre hParse
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := TradePrefixAccs.unpack_sound bounds hParse
  svm_symexec h
  refine ⟨b, ?_, ?_, b.ownerS_canon_cases, ?_⟩
  · exact (b.tx.slot_info b.ownerL_nonDup).2.2.2.2.2.2.2.1.mp (by assumption)
  · simpa only [TradePrefixAccs.Bundle.ownerSKey, ← b.ownerS_canon_key] using
      (b.tx.slot_info b.ownerS_canon_nonDup).2.2.2.2.2.2.2.1.mp (by assumption)
  · exact fun hEq => hkeyNe ((b.tx.lift_read_keyPtr b.pflL_nonDup).trans
      (hEq.trans (b.tx.lift_read_keyPtr b.pflS_nonDup).symm))
/-- Amount selected by the fee cap, using the checked sum read after settlement. -/
def liquidationFee (maxFee freeCap legLock : Nat) : Nat := min maxFee (freeCap + legLock)
/-- A zero fee skips the transfer. A positive fee is the exact requested SPL amount. -/
def LiquidationFeeTransfer (dex liqTok mint vault tokProg : AccountView)
    (fee : UInt64) : Prop :=
  fee = 0 ∨ ∃ (decimals bump : UInt8) (pre post : SvmState), LeanSVM.CPI.tokenTransferCheckedSigned tokProg vault mint
    liqTok vault fee decimals TAG_DEX_VAULT (AccountView.keyPtr dex) bump pre = .ok () post
/-- The trailing-account block of `handleLiquidate`, verbatim from its source: from the instruction's account
count `n` and `mode`, the cursor to and the count of the accounts after the fixed ones (7, or 9 for takeover). -/
def liqTrail (n : UInt64) (mode : UInt8) (tokProg : AccountView) : SolanaM (Ptr × UInt64) :=
  if mode == 1 then do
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
/-- `settled` plus the one-entry market array frame that `handleLiquidate` pushes before its freshness walk. -/
def liqArrState (settled : SvmState) (mkt : Ptr) : SvmState :=
  (withStackSp settled (settled.stackSp - 8)).writeU64 (settled.stackSp - 8) mkt
/-- State of the `handleLiquidate` freshness loop: `liqArrState` plus the 40-byte loop context frame. -/
def liqFreshState (settled : SvmState) (mkt pid trail : Ptr) (trailCnt : UInt64) : SvmState :=
  let ctx := settled.stackSp - 8 - 40
  (((((withStackSp (liqArrState settled mkt) ctx).writeU64 ctx pid).writeU64 (ctx + 8)
    (settled.stackSp - 8)).writeU64 (ctx + 16) 1).writeU64 (ctx + 24) trail).writeU64 (ctx + 32) trailCnt
/-- The IM check writes only stack scratch. With its 320 bytes of stack, any portfolio header is kept. -/
theorem requirePortfolioIm_keeps {p q context slot : Ptr} {s post : SvmState} (hp : portfolioLayout.frame p)
    (hq : SpanValid q PortfolioHeader.size) (room : StackRoom s 320)
    (h : requirePortfolioIm p context slot s = .ok () post) :
    PortfolioHeader.read post q = PortfolioHeader.read s q :=
  have ⟨frame, _⟩ := freshLoop_frame hp context slot 0 true (room.mono (by grind)) (requirePortfolioIm_header h).1
  PortfolioHeader.read_eq_of_mem_agree hq (frame.accMemUnchanged (Nat.le_trans room.2 hq.1) (fun _ _ => id))
/-- The resolved dust sweep writes only the DEX and market records, so the portfolio header and all 8 legs are kept. -/
theorem sweepResolvedDust_preserves_pfl {d m p : Ptr} (pf : Specs.PFrame d m p) {s post : SvmState}
    (h : sweepResolvedDust d m s = .ok () post) :
    PortfolioHeader.read post p = PortfolioHeader.read s p ∧
    ∀ i : UInt64, i.toNat < 8 → Leg.read post (legPtrAt p i) = Leg.read s (legPtrAt p i) := by
  have f := pf.leg (i := 0) (by decide)
  have vd := pf.vd
  have vm := pf.vm
  have w : MemStackOr s post (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size)]) := by
    unfold sweepResolvedDust at h
    svm_symexec +split h using [Percolator.Core.Kernels.pubkeyIsZero]
    all_goals
      subst_vars
      svm_dirty_frame
  refine ⟨PortfolioHeader.read_eq_of_memStackOr f.vp w fun x hx hw => hw.elim
    (fun h => not_inSpan_of_spansDisjoint f.dp hx h) fun hw => hw.elim
    (fun h => not_inSpan_of_spansDisjoint f.mp hx h) id, fun i hi => ?_⟩
  have fi := pf.leg hi
  exact Leg.read_eq_of_memStackOr fi.vl w fun x hx hw => hw.elim
    (fun h => not_inSpan_of_spansDisjoint fi.dl hx h) fun hw => hw.elim
    (fun h => not_inSpan_of_spansDisjoint fi.ml hx h) id
/-- Winner realization lowers the stack pointer by at most the 8 bytes of its one `mulDiv64`. -/
theorem realizeWinnerPnl_stack {d m p pos ret : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (h : realizeWinnerPnl d m p pos s = .ok ret t) : StackStep s t 8 := by
  svm_symexec +split h using [realizeWinnerPnl, realizeFrontedPnl]
  all_goals first
    | exact hstack
    | exact ⟨Nat.le_trans (Nat.sub_le _ _) hstack.1, hstack.2⟩
    | exact hpost ▸ StackStep.refl _ _
end Percolator.Verify.AbstractTradeAndLiqSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeAndLiqSpecs."
