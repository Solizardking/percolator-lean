import Percolator.LimitMatcher
import Percolator.OracleAmmMatcher
import Percolator.PercolatorVault
import Percolator.Core.Dispatch
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.Hygiene

/-!
# Compiled companion handler specifications
-/

namespace Percolator.Verify.AbstractCompanionSuite

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open LeanSVM.Verify.SvmPeel LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.MathAuto
open LeanSVM.Math LeanSVM.Verify.MathSpecs

local macro "pure_auto" : tactic => `(tactic| repeat (first
  | exact PureM.pure _ | exact PureM.require _ _ | exact PureM.rawLoadU8 _ | exact PureM.rawLoadU64 _
  | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _ | exact PureM.pubkeyEq _ _ | exact PureM.dataLen _
  | exact PureM.isWritable _ | exact PureM.numAccounts _ | exact PureM.skipAccounts _ _
  | exact PureM.parseStrict7 _ _ | exact PureM.nextCursor _ | exact PureM.isExecutable _
  | exact PureM.requireNonDup _ _ | exact PureM.requireKeyEq _ _ _ | refine PureM.bind ?_ fun _ => ?_))

instance (a : AccountView) : PureOp (AccountView.nextCursor a) := ⟨PureM.nextCursor a⟩
instance (a : AccountView) : PureOp (AccountView.isExecutable a) := ⟨PureM.isExecutable a⟩
instance (i e : Ptr) : PureOp (parseStrict7Trail i e) := ⟨by pure_auto⟩
instance (a : AccountView) : PureOp (PercolatorVault.requireNonDup a) := ⟨by pure_auto⟩
instance (v : AccountView) (p : Ptr) : PureOp (PercolatorVault.checkPvVault v p) := ⟨by pure_auto⟩
instance (t : AccountView) : PureOp (PercolatorVault.checkSplTokenProg t) := ⟨by pure_auto⟩
instance (p : Ptr) : PureOp (PercolatorVault.checkSplTokenOwnerPtr p) := ⟨by pure_auto⟩
instance (t : AccountView) : PureOp (Core.Kernels.checkTokenProg t) := ⟨by pure_auto⟩
instance (p : Ptr) : PureOp (Core.Kernels.pubkeyIsZero p) := ⟨by pure_auto⟩
instance (i : Ptr) : PureOp (Core.VaultOps.VaultTransferAccs.unpack i) := ⟨by pure_auto⟩
instance (i : Ptr) : PureOp (Core.VaultOps.RewardTransferAccs.unpack i) := ⟨by pure_auto⟩

local macro "step " h:ident " with " v:rcasesPat st:rcasesPat hr:rcasesPat : tactic =>
  `(tactic| obtain ⟨$v, $st, $hr, $h⟩ := (bind_ok_iff ..).mp $h)
local macro "skipStep " h:ident : tactic => `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff ..).mp $h)

section Limit
open Percolator.LimitMatcher

theorem limitMatcher_place_requires_owner_signer {input : Ptr} {s t : SvmState}
    (h : handlePlaceOrder input s = .ok () t) :
    ∃ (book owner : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (book, owner, ix, prog) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s owner = readPubkey s (book.dataPtr + BookOff.owner) ∧
      s.readU32 (book.dataPtr + BookOff.magic) = MAGIC_MRET ∧
      (s.readU8 (ix.ptr + 1)).toUInt64 < MAX_ORDERS := by
  unfold handlePlaceOrder at h
  obtain ⟨⟨book, owner, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  dsimp only at h
  svm_peel_ext_all h
  exact ⟨book, owner, ix, prog, hp, ‹_›, ‹_›, ‹_›, ‹_›⟩

private def sysvarInstructionsId : Pubkey :=
  { w0 := SYSVAR_IX_W0, w1 := SYSVAR_IX_W1, w2 := SYSVAR_IX_W2, w3 := SYSVAR_IX_W3 }

theorem limitMatcher_match_checks_lpPfl_and_caller {input : Ptr} {s s' : SvmState}
    (h : LimitMatcher.handleFillOrders input s = .ok () s') :
    ∃ (ctx sysvarIx lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, sysvarIx, lpPfl, ix, progId) s ∧
      accOwner s ctx = readPubkey s progId ∧
      s.readU64 (ctx + ABI.accDataLenOffset) = BookOff.size ∧
      s.readU32 (AccountView.dataPtr ctx + BookOff.magic) = MAGIC_MRET ∧
      s.readU8 (AccountView.dataPtr ctx + BookOff.paused) = 0 ∧
      accOwner s lpPfl = readPubkey s (AccountView.dataPtr ctx + BookOff.percolatorProg) ∧
      s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr lpPfl + PflOff.magic) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.dex) =
        readPubkey s (AccountView.dataPtr ctx + BookOff.dex) ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.owner) =
        readPubkey s (AccountView.dataPtr ctx + BookOff.owner) ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) = accKey s ctx ∧
      (let sysLen   := s.readU64 (sysvarIx + ABI.accDataLenOffset)
       let sysData  := AccountView.dataPtr sysvarIx
       let curIdx   := (s.readU16 (sysData + (sysLen - 2))).toUInt64
       let ixStart  := (s.readU16 (sysData + (2 + curIdx * 2))).toUInt64
       let p        := sysData + ixStart
       let numAccs  := (s.readU16 (p + 0)).toUInt64
       let accBytes := numAccs * 33
       accKey s sysvarIx = sysvarInstructionsId ∧
       readPubkey s (p + 3) = readPubkey s (AccountView.dataPtr ctx + BookOff.dex) ∧
       readPubkey s (p + 102) = accKey s lpPfl ∧ readPubkey s (p + 168) = accKey s ctx ∧
       readPubkey s (p + 2 + accBytes) = readPubkey s (AccountView.dataPtr ctx + BookOff.percolatorProg) ∧
       s.readU8 (p + (36 + accBytes)) = IxOp.tradeWithMatcher) := by
  unfold LimitMatcher.handleFillOrders at h
  obtain ⟨⟨ctx, sysvarIx, lpPfl, ix, progId⟩, hP, k⟩ := bind_pureM_ok h
  dsimp only at k
  svm_peel_ext_all k
  rename_i _ hOwn hDL hMag hPau hLpOwn hLpLen hLpMag hLpDex hLpOwner
  have hCtxKey := hg
  step k with _ _ hCaller
  unfold LimitMatcher.checkCallerIsPercolatorTradeWithMatcher at hCaller
  svm_peel_ext_all hCaller
  rename_i hSysKeyB _ _ _ _ _ hDex hLp hCtx hProg
  rcases hSysKeyB with ⟨⟨⟨hw0, hw1⟩, hw2⟩, hw3⟩
  rw [u64_add_0] at hw0
  have hSysKey : accKey s sysvarIx = sysvarInstructionsId := by
    unfold accKey readPubkey sysvarInstructionsId
    rw [hw0, hw1, hw2, hw3]
  exact ⟨ctx, sysvarIx, lpPfl, ix, progId, hP, hOwn, hDL, hMag, hPau, hLpOwn, hLpLen, hLpMag, hLpDex, hLpOwner,
    hCtxKey, hSysKey, hDex, hLp, hCtx, hProg, beq_iff_eq.mp ((do_require_ok_iff ..).mp hCaller).1⟩

theorem u64_min_toNat (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  grind

theorem limitMatcher_trigger_price_sound
    {buy : Bool} {mark maxDelta limit bps price : UInt64} {s t : SvmState}
    (room : bps ≠ 0 → 8 ≤ s.stackSp.toNat)
    (h : computeTriggerExecPrice buy mark maxDelta limit bps s = .ok price t) :
    let slip := min (mark.toNat * bps.toNat / BPS_DEN.toNat) maxDelta.toNat
    let raw := if buy then mark.toNat + slip else max 1 (mark.toNat - slip)
    let expected :=
      if limit = 0 then raw
      else if buy then if raw ≤ limit.toNat then raw else if mark.toNat ≤ limit.toNat then limit.toNat else 0
      else if limit.toNat ≤ raw then raw else if limit.toNat ≤ mark.toNat then limit.toNat else 0
    price.toNat = expected ∧ (bps = 0 → t = s) ∧ (t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8) ∧
    (∀ x : UInt64, x < s.stackSp - 8 ∨ s.stackSp ≤ x → t.mem x = s.mem x) := by
  unfold computeTriggerExecPrice at h
  obtain ⟨rawSlip, st, hSlip, hZero, hSp, hMem, hTail⟩ :
      ∃ (rawSlip : UInt64) (st : SvmState), rawSlip.toNat = mark.toNat * bps.toNat / BPS_DEN.toNat ∧
        (bps = 0 → st = s) ∧ (st.stackSp = s.stackSp ∨ st.stackSp = s.stackSp - 8) ∧
        (∀ x : UInt64, x < s.stackSp - 8 ∨ s.stackSp ≤ x → st.mem x = s.mem x) ∧ _ := by
    by_cases hb : 0 < bps
    all_goals simp only [hb, ↓reduceIte] at h
    · step h with rawSlip st hSlip
      have hn : bps ≠ 0 := fun e => (by decide : ¬ (0 : UInt64) > 0) (e ▸ hb)
      have ⟨_, he, hs, hm⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ (room hn) hSlip
      exact ⟨rawSlip, st, he, fun hz => (hn hz).elim, hs, hm, h⟩
    · step h with _ _ hp
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
      have hn : bps = 0 := by simpa using hb
      exact ⟨0, _, by simp [hn], fun _ => rfl, Or.inl rfl, fun _ _ => rfl, h⟩
  let slip := if rawSlip < maxDelta then rawSlip else maxDelta
  have hSlipNat : slip.toNat = min (mark.toNat * bps.toNat / BPS_DEN.toNat) maxDelta.toNat :=
    hSlip ▸ u64_min_toNat _ _
  obtain ⟨raw, he, hTail'⟩ : ∃ raw : UInt64,
      raw.toNat = (if buy then mark.toNat + slip.toNat else max 1 (mark.toNat - slip.toNat)) ∧
      ((if (limit == 0) = true then pure raw
        else if buy = true then if raw ≤ limit then pure raw else if mark ≤ limit then pure limit else pure 0
        else if raw ≥ limit then pure raw else if mark ≥ limit then pure limit else pure 0) :
          SolanaM UInt64) st = .ok price t := by
    cases hb : buy
    all_goals simp only [hb, Bool.false_eq_true, ↓reduceIte] at hTail ⊢
    · obtain ⟨_, _, hp, hT0⟩ := (bind_ok_iff ..).mp hTail
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
      refine ⟨_, ?_, hT0⟩
      by_cases hc : slip < mark
      · have hn := lt_iff_toNat.mp hc
        rw [ite_eq_left hc, toNat_sub_eq (Nat.le_of_lt hn), Nat.max_eq_right (by omega)]
      · have hn := Nat.le_of_not_lt fun x => hc (lt_iff_toNat.mpr x)
        rw [ite_eq_right hc, Nat.sub_eq_zero_of_le hn]
        rfl
    · obtain ⟨raw0, st0, hAdd, hT0⟩ := (bind_ok_iff ..).mp hTail
      obtain ⟨he, _, rfl⟩ := checkedAdd64_lift hAdd
      exact ⟨raw0, he, hT0⟩
  simp only [← apply_ite (pure : UInt64 → SolanaM UInt64)] at hTail'
  obtain ⟨hPrice, rfl⟩ := (pure_ok_iff ..).mp hTail'
  refine ⟨?_, hZero, hSp, hMem⟩
  rw [← hSlipNat, ← he, hPrice]
  simp only [beq_iff_eq, ge_iff_le, le_iff_toNat]
  repeat (first | split | rfl)

end Limit

section Amm
open OracleAmmMatcher OracleAdapter

def AmmFeedAccepted (slot : Ptr) (feed : AccountView) (afterConfidence : SvmState) : Prop :=
  ∃ (beforeClock beforeParse afterParse : SvmState)
    (clockSlot clockTs feedPrice confidence maxConfidence : UInt64),
    getClockSlotAndTs beforeClock = .ok (clockSlot, clockTs) beforeParse ∧
    parseOracleFeed feed (slot + AmmSlotOff.feedAccount) (slot + AmmSlotOff.feedOwner)
      (slot + AmmSlotOff.feedId) (beforeParse.readU8 (slot + AmmSlotOff.feedType))
      ((beforeParse.readU8 (slot + AmmSlotOff.flags) &&& 1) != 0) false
      (beforeParse.readU64 (slot + AmmSlotOff.maxFeedAge)) clockSlot clockTs beforeParse =
        .ok (feedPrice, confidence) afterParse ∧
    mulDiv64 feedPrice (beforeParse.readU64 (slot + AmmSlotOff.maxConfBps)) BPS_DEN afterParse =
      .ok maxConfidence afterConfidence ∧ confidence ≤ maxConfidence

private theorem findPflLegSlotLoop_pure (fData mid i : UInt64) :
    PureM (OracleAmmMatcher.findPflLegSlotLoop fData mid i) := by
  intro s r s' h
  unfold OracleAmmMatcher.findPflLegSlotLoop at h
  by_cases hi : i < MAX_LEGS
  all_goals simp only [hi, ↓reduceDIte] at h
  · svm_peel_ext_all h
    by_cases hm : ((s.readU8 (fData + PflOff.headerSize + i * PflOff.legStride + LegOff.active) != 0 &&
        s.readU64 (fData + PflOff.headerSize + i * PflOff.legStride + LegOff.marketId) == mid) = true)
    · simp only [hm, ↓reduceIte] at h
      exact ((pure_ok_iff ..).mp h).2
    · simp only [hm] at h
      exact findPflLegSlotLoop_pure fData mid (i + 1) _ r s' h
  · exact ((pure_ok_iff ..).mp h).2
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by
  have hMax : MAX_LEGS.toNat = 8 := rfl
  svm_u64_arith

instance (fData mid i : UInt64) : PureOp (OracleAmmMatcher.findPflLegSlotLoop fData mid i) :=
  ⟨findPflLegSlotLoop_pure fData mid i⟩

def AmmQuoteBounds (d slot portfolio : Ptr) (mid maxQty mark maxMove : UInt64)
    (mode takerLong : UInt8) (s t maxFillState : SvmState) : Prop :=
    ∃ (invSlot : UInt64) (deltaState afterDelta : SvmState) (delta : UInt64),
      findPflLegSlotLoop portfolio mid 0 s = .ok invSlot s ∧
      mulDiv64 mark maxMove BPS_DEN deltaState = .ok delta afterDelta ∧
      let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
      let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
      let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
      let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
      let reducing := (buying && side == SIDE_LONG && inv > 0) || (!buying && side == SIDE_SHORT && inv > 0)
      let cap := (maxFillState.readU64 (slot + AmmSlotOff.maxFillQty)).toNat
      let raw := min maxQty.toNat cap
      let qty := (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat
      let price := (t.readU64 (d + AmmOff.quotesBase)).toNat
      let lo := if delta.toNat < mark.toNat then mark.toNat - delta.toNat else 1
      0 < price ∧ price ≤ MAX_PRICE.toNat ∧
      (8 ≤ deltaState.stackSp.toNat → delta.toNat = mark.toNat * maxMove.toNat / BPS_DEN.toNat) ∧
      (reducing = true → qty = min raw inv.toNat ∧ 0 < qty) ∧
      (reducing = false → qty = raw ∧
        (buying = true → mark.toNat ≤ price) ∧ (buying = false → price ≤ mark.toNat) ∧
        (mode ≠ 1 → lo ≤ price ∧ price ≤ mark.toNat + delta.toNat))

/-- `AmmFeedAccepted` with the clock read run from the quote's own entry state `s`. -/
def AmmFeedAcceptedFrom (s : SvmState) (slot : Ptr) (feed : AccountView) (afterConfidence : SvmState) : Prop :=
  ∃ (beforeParse afterParse : SvmState) (clockSlot clockTs feedPrice confidence maxConfidence : UInt64),
    getClockSlotAndTs s = .ok (clockSlot, clockTs) beforeParse ∧
    parseOracleFeed feed (slot + AmmSlotOff.feedAccount) (slot + AmmSlotOff.feedOwner)
      (slot + AmmSlotOff.feedId) (beforeParse.readU8 (slot + AmmSlotOff.feedType))
      ((beforeParse.readU8 (slot + AmmSlotOff.flags) &&& 1) != 0) false
      (beforeParse.readU64 (slot + AmmSlotOff.maxFeedAge)) clockSlot clockTs beforeParse =
        .ok (feedPrice, confidence) afterParse ∧
    mulDiv64 feedPrice (beforeParse.readU64 (slot + AmmSlotOff.maxConfBps)) BPS_DEN afterParse =
      .ok maxConfidence afterConfidence ∧ confidence ≤ maxConfidence

end Amm

end Percolator.Verify.AbstractCompanionSuite

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompanionSuite."
