import Percolator.Verify.AbstractTradeAndLiqSpecsA
/-! Compiled kit of the netted trade (mode 4): the hand-off IM check of `tradeCore`, the IM inequality and the
steps that keep it, the quantities and close phase of `tradeNettedCore`, and the staging block of `handleTrade`. -/
namespace Percolator.Verify.AbstractTradeAndLiqSpecs
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs (legLayout legLayout_ptr release_effect)
/-- A hand-off execution (mode 2 or 3) runs the IM check of the receiving portfolio `short` after crediting its
leg. From there it runs at most the IM check of `long` (if `long` paid a spread) and frees `long`'s slot `i`. -/
theorem tradeCore_handOffImCheck {dex market long short args : Ptr} {s post : SvmState}
    (mode : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (h : tradeCore dex market long short args s = .ok () post) :
    ∃ (context slot i : UInt64) (before after freed : SvmState), i.toNat < 8 ∧
    requirePortfolioIm short context slot before = .ok () after ∧
    (freed = after ∨ requirePortfolioIm long context slot after = .ok () freed) ∧
    freeLegIfEmpty long i freed = .ok () post := by
  unfold tradeCore at h
  svm_symexec h
  skipStep h
  svm_symexec h
  rcases mode with m | m
  all_goals
    simp (config := { decide := true }) only [m, ↓reduceIte, Bool.or_true, Bool.true_or, beq_self_eq_true] at h
    svm_symexec h
    rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals
    svm_symexec h using [checkOracleFresh]
    obtain ⟨i, _, _, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    iterate 4
      svm_symexec h
      skipStep h
    rcases ifRun h with ⟨hRem, h⟩ | ⟨_, h⟩
  all_goals
    try
      have := hRem
      skipStep h
    iterate 3
      svm_symexec h
      skipStep h
    rcases ifRun h with ⟨hFee, h⟩ | ⟨_, h⟩
  all_goals
    try
      have := hFee
      svm_symexec h
      iterate 2 skipStep h
    skipStep h
    peel h with ⟨⟩ after hIm
    rcases ifRun h with ⟨hPaid, h⟩ | ⟨_, h⟩
  all_goals
    try
      have := hPaid
      rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals first
    | exact ⟨_, _, i, _, after, after, UInt64.lt_iff_toNat_lt.mp ‹i < MAX_LEGS›, hIm, Or.inl rfl, h⟩
    | exact ((bind_ok_iff ..).mp h).elim fun _ ⟨freed, hLong, hFree⟩ =>
        ⟨_, _, i, _, after, freed, UInt64.lt_iff_toNat_lt.mp ‹i < MAX_LEGS›, hIm, Or.inr hLong, hFree⟩
/-- The inequality `requirePortfolioIm` enforces: initial margin covered by free capital plus locked margin. -/
def ImOk (s : SvmState) (p : Ptr) : Prop := (PortfolioHeader.read s p).totalIm.toNat ≤
  (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat
/-- ASSUMED layout of the two portfolio accounts of a trade: valid and disjoint account data. -/
structure Pair (a b : Ptr) : Prop where
  va : SpanValid a PflOff.size
  vb : SpanValid b PflOff.size
  disj : spansDisjoint a PflOff.size b PflOff.size
theorem Pair.symm {a b : Ptr} (pr : Pair a b) : Pair b a := ⟨pr.vb, pr.va, spansDisjoint_symm pr.disj⟩
theorem Pair.hdr {a b : Ptr} (pr : Pair a b) : SpanValid b PortfolioHeader.size := legLayout.hdrSpan_valid pr.vb
/-- **Compiled (`requirePortfolioIm`).** The check of `a` is read-only on account data: it writes only stack
    scratch, so with its 320 bytes of stack the inequality of `b` survives it. -/
theorem im_after_check {a b ctx slot : Ptr} {s t : SvmState} (pr : Pair a b)
    (h : requirePortfolioIm a ctx slot s = .ok () t) (room : StackRoom s 320) (im : ImOk s b) : ImOk t b := by
  unfold ImOk
  rw [requirePortfolioIm_keeps (portfolioLayout.frame_of_spanValid pr.va) pr.hdr room h]
  exact im
/-- **Compiled (`freeLegIfEmpty`).** Freeing a slot of `a` writes inside that slot, so `b`'s inequality survives. -/
theorem im_after_free {a b i : Ptr} {s t : SvmState} (pr : Pair a b) (hi : i.toNat < 8)
    (h : freeLegIfEmpty a i s = .ok () t) (im : ImOk s b) : ImOk t b := by
  have vl : SpanValid (legPtrAt a i) Leg.size := legLayout_ptr a i ▸ legLayout.elemSpan_valid pr.va hi
  have d : (legLayout.totalSpan a).Disjoint (legLayout.totalSpan b) := pr.disj
  have d := legLayout.hdrSpan_within_totalSpan.disjoint ((legLayout.elemSpan_within_totalSpan pr.va hi).disjoint d).symm
  unfold ImOk
  rw [PortfolioHeader.read_eq_of_mem_agree pr.hdr fun x hx =>
    ((release_effect vl h).memory x (legLayout_ptr a i ▸ d.symm.not_mem hx)).symm]
  exact im
/-- Quantity closed bilaterally: `min qty (min closeB closeS)`, as `tradeNettedCore` computes it. -/
def nettedBoth (qty closeB closeS : UInt64) : UInt64 :=
  if qty < (if closeB < closeS then closeB else closeS) then qty else if closeB < closeS then closeB else closeS
/-- Quantity handed off after the close: against the seller's long if it has one, else the buyer's short. -/
def nettedHandOff (rem remS remB : UInt64) : UInt64 :=
  if remS > 0 then (if rem < remS then rem else remS) else if remB > 0 then (if rem < remB then rem else remB) else 0
/-- The close phase of `tradeNettedCore`, transcribed from the source: stage the sub-argument block, then run the
    mode-1 `tradeCore` when `both > 0`. Used only to pin the state `netted` in which the handler probes again. -/
def nettedClose (d m buyer seller args : Ptr) (both : UInt64) (s : SvmState) : SolanaM Unit := do
  let sub ← stackAlloc TradeArgs.size
  TradeArgs.set_mktKey sub (s.readU64 (args + TradeArgs.mktKeyOff))
  TradeArgs.set_execPrice sub (s.readU64 (args + TradeArgs.execPriceOff))
  TradeArgs.set_freshCtx sub (s.readU64 (args + TradeArgs.freshCtxOff))
  if both > 0 then
    TradeArgs.set_mode sub 1
    TradeArgs.set_allowWideClose sub (s.readU8 (args + TradeArgs.allowWideCloseOff))
    TradeArgs.set_qty sub both
    tradeCore d m seller buyer sub
/-- The staging block of `handleTrade`, transcribed from the source: the trailing-account cursor, the market
    array, the freshness context and the 40-byte argument block it returns. -/
def tradeStage (input : Ptr) (mkt pflS : AccountView) (pid : Ptr) (mode : UInt8) (qty price : UInt64) :
    SolanaM Ptr := do
  let nAccs ← numAccounts input
  let trailCnt := if nAccs > 6 then nAccs - 6 else 0
  let trailStart ← if trailCnt > 0 then do
      let ownerSRaw ← AccountView.nextCursor pflS
      AccountView.nextCursor ownerSRaw
    else pure 0
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 mkt
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 pid
  storeU64 freshCtx 8 mktArr
  storeU64 freshCtx 16 1
  storeU64 freshCtx 24 trailStart
  storeU64 freshCtx 32 trailCnt
  let args ← stackAlloc 40
  storeU64 args 0 (AccountView.keyPtr mkt)
  storeU64 args 8 mode.toUInt64
  storeU8 args 9 1
  storeU64 args 16 qty
  storeU64 args 24 price
  storeU64 args 32 freshCtx
  pure args
/-- **Compiled (`tradeStage`).** The staged block carries the quantity it was given. -/
theorem tradeStage_qty {input pid args : Ptr} {mkt pflS : AccountView} {mode : UInt8} {qty price : UInt64}
    {s entry : SvmState} (h : tradeStage input mkt pflS pid mode qty price s = .ok args entry) :
    entry.readU64 (args + TradeArgs.qtyOff) = qty := by
  have keep (w : SvmState) (a k v : UInt64) (hk : k = 24 ∨ k = 32) :
      (w.writeU64 (a + k) v).readU64 (a + 16) = w.readU64 (a + 16) := by
    rcases hk with rfl | rfl
    all_goals simp [SvmState.readU64, SvmState.readU32, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16,
      SvmState.writeU8, UInt64.add_assoc]
  unfold tradeStage at h
  skipStep h
  rcases ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  case' inl => skipStep h
  all_goals
    iterate 13 skipStep h
    svm_symexec h
    subst_vars
    exact (keep _ _ _ _ (.inr rfl)).trans ((keep _ _ _ _ (.inl rfl)).trans (SvmState.readU64_writeU64_same ..))
end Percolator.Verify.AbstractTradeAndLiqSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeAndLiqSpecs."
