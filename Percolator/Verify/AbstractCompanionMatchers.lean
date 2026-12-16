import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.TypedMatcherSpecs
import Percolator.Verify.TypedCompanionFixes
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCompanionMatchers
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.Math Percolator Matcher PropOff TypedCompanionStrengthened

private theorem notionalZero (a : Notional) : (a.hi ||| a.lo) == 0 ↔ matcherNotional a = 0 := by
  simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_or, show (0 : UInt64).toNat = 0 from rfl,
    Nat.or_eq_zero_iff, matcherNotional]
  omega
private theorem spreadSides {half : UInt64} {lo hi : Notional} (hh : half.toNat ≤ 10000)
    (pos : 0 < matcherNotional lo) (le : matcherNotional lo ≤ matcherNotional hi)
    (fit : matcherNotional hi * 5000 < 2 ^ 128) :
    (half - half / 2).toNat = half.toNat - notionalDiscountNat half.toNat (matcherNotional lo) (matcherNotional lo) ∧
    (half - searchDiscount hi (lo.scale (half / 2)) (half / 2) 0 4096).toNat =
    half.toNat - notionalDiscountNat half.toNat (matcherNotional lo) (matcherNotional hi) := by
  have search := TypedCompanionFixes.matcher_searchDiscount_exact hi lo half (Nat.lt_of_lt_of_le pos le) le hh fit
  change _ = half.toNat / 2 * matcherNotional lo / matcherNotional hi at search
  have hd : half.toNat / 2 * matcherNotional lo / matcherNotional hi ≤ half.toNat / 2 :=
    Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ le) (Nat.le_of_eq (Nat.mul_comm _ _)))
  have h2 : (half / 2).toNat = half.toNat / 2 := rfl
  unfold notionalDiscountNat
  rw [MathAuto.toNat_sub_eq (by omega), MathAuto.toNat_sub_eq (by omega), search, h2, Nat.mul_div_cancel _ pos]
  exact ⟨rfl, rfl⟩
private theorem batchSpreadExact (half : UInt64) (buy sell : Notional) (side : Bool)
    (hh : half.toNat ≤ 10000) (hb : matcherNotional buy * 5000 < 2 ^ 128) (hs : matcherNotional sell * 5000 < 2 ^ 128) :
    let sideTotal := if side then matcherNotional buy else matcherNotional sell
    let discount := notionalDiscountNat half.toNat (min (matcherNotional buy) (matcherNotional sell)) sideTotal
    let actual := if side then (batchHalfSpreads half buy sell).1 else (batchHalfSpreads half buy sell).2
    actual.toNat = half.toNat - discount ∧ discount ≤ half.toNat / 2 ∧
    discount * sideTotal ≤ (half.toNat / 2) * min (matcherNotional buy) (matcherNotional sell) := by
  have bounds := TypedCompanionFixes.matcher_notional_weighted_discount_bound
    (matcherNotional buy) (matcherNotional sell) half.toNat side
  refine ⟨?_, bounds.1, bounds.2.2⟩
  unfold batchHalfSpreads
  by_cases hzero : (((buy.hi ||| buy.lo) == 0) || ((sell.hi ||| sell.lo) == 0)) = true
  · rw [ite_eq_left hzero]
    simp only [Bool.or_eq_true, notionalZero] at hzero
    rcases hzero with hz | hz
    all_goals simp [hz, notionalDiscountNat]
  · rw [ite_eq_right hzero]
    simp only [Bool.or_eq_true, notionalZero, not_or] at hzero
    by_cases hc : buy.le sell = true
    · have hle : matcherNotional buy ≤ matcherNotional sell := (TypedCompanionFixes.notional_compare ..).mp hc
      have P := spreadSides hh (Nat.pos_of_ne_zero hzero.1) hle hs
      rw [ite_eq_left hc, Nat.min_eq_left hle]
      cases side
      all_goals first | exact P.1 | exact P.2
    · have hle : matcherNotional sell ≤ matcherNotional buy :=
        Nat.le_of_lt (Nat.lt_of_not_ge (fun h => hc ((TypedCompanionFixes.notional_compare ..).mpr h)))
      have P := spreadSides hh (Nat.pos_of_ne_zero hzero.2) hle hb
      rw [ite_eq_right hc, Nat.min_eq_right hle]
      cases side
      all_goals first | exact P.1 | exact P.2

/-- On success, every compiled quote passes the allowlist and uses its exact half-spread. -/
theorem matcher_match_binds_allowed_and_notional_spread
    {input : Ptr} {s t : SvmState} {n : UInt64} {ctx : AccountView} {ix : LeanSVM.ByteSlice} {prog : Ptr}
    (parsed : parseIxOnly input s = .ok (n, ctx, ix, prog) s) (hd : ctx.dataPtr.toNat + 272 ≤ 2 ^ 64)
    (ha : STACK_MEM_HI.toNat ≤ ctx.dataPtr.toNat)
    (hlo : 128 ≤ s.stackSp.toNat) (hhi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ixNW : ∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 → (ix.ptr + 32 + j * 48).toNat + 48 ≤ 2 ^ 64)
    (ixSeparate : ∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 →
    ∀ x : UInt64, (ix.ptr + 32 + j * 48).toNat ≤ x.toNat →
    x.toNat < (ix.ptr + 32 + j * 48).toNat + 48 → STACK_MEM_HI.toNat ≤ x.toNat ∧
    (x.toNat < ctx.dataPtr.toNat ∨ ctx.dataPtr.toNat + 272 ≤ x.toNat)) (h : handlePropAmmQuote input s = .ok () t) :
    let d := ctx.dataPtr
    let k := (s.readU8 (ix.ptr + 1)).toUInt64
    let count := (s.readU8 (d + allowedCount)).toUInt64
    let half := s.readU64 (d + halfSpreadBps)
    let maxFill := s.readU64 (d + maxFillQty)
    ∃ buy sell, ((k = 1 ∧ (buy, sell) = (half, half)) ∨
    (k ≠ 1 ∧ ∃ b a, scanBatchNotionals ix.ptr 0 k maxFill ⟨0, 0⟩ ⟨0, 0⟩ s = .ok (b, a) s ∧
    (buy, sell) = batchHalfSpreads half b a ∧ (∀ side : Bool,
    let total := if side then matcherNotional b else matcherNotional a
    let discount := notionalDiscountNat half.toNat (min (matcherNotional b) (matcherNotional a)) total
    (if side then buy else sell).toNat = half.toNat - discount ∧ discount ≤ half.toNat / 2 ∧
    discount * total ≤ (half.toNat / 2) * min (matcherNotional b) (matcherNotional a)))) ∧
    ∀ j, j < k → ExactLeg s t d ix.ptr j count maxFill buy sell := by
  have sep : ∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 →
      STACK_MEM_HI.toNat ≤ (ix.ptr + 32 + j * 48).toNat ∧ (ix.ptr + 32 + j * 48).toNat + 48 ≤ 2 ^ 64 ∧
      ((ix.ptr + 32 + j * 48).toNat + 48 ≤ ctx.dataPtr.toNat ∨
        ctx.dataPtr.toNat + 272 ≤ (ix.ptr + 32 + j * 48).toNat) := fun j hj => by
    have nw := ixNW j hj
    have e := UInt64.toNat_ofNat_of_lt' (n := (ix.ptr + 32 + j * 48).toNat + 47) (show _ < 2 ^ 64 by omega)
    obtain ⟨lo, s1⟩ := ixSeparate j hj _ (Nat.le_refl _) (by omega)
    obtain ⟨_, s2⟩ := ixSeparate j hj (UInt64.ofNat ((ix.ptr + 32 + j * 48).toNat + 47)) (by omega) (by omega)
    omega
  unfold handlePropAmmQuote at h
  svm_symexec +split h
  all_goals
    cases parsed.symm.trans hparse
    have hkn : (s.readU8 (ix.ptr + 1)).toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_6.1.2
    obtain ⟨_, q, hq, h⟩ := step_bind h
    svm_symexec h
    obtain ⟨-, legs⟩ := exactQuoteLoop hd ha hkn (UInt64.le_iff_toNat_le.mp hreq_7.2)
      (by omega) hhi sep rfl (fun _ _ => rfl) hq
    first
      | refine ⟨_, _, Or.inl ⟨hc, rfl⟩, fun j hj => ?_⟩
      | refine ⟨_, _, Or.inr ⟨hc, _, _, hscanBatchNotionals, Prod.eta _, fun side => batchSpreadExact _ _ _ side
          (UInt64.le_iff_toNat_le.mp hreq_8) (scanFits hkn hscanBatchNotionals).1
          (scanFits hkn hscanBatchNotionals).2⟩, fun j hj => ?_⟩
    have leg := legs j (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hj
    have := UInt64.lt_iff_toNat_lt.mp hj
    have m16 : (j * 16).toNat = j.toNat * 16 := MathAuto.toNat_mul_eq (show j.toNat * 16 < 2 ^ 64 by omega)
    unfold ExactLeg at leg ⊢
    rw [show t.readU64 (ctx.dataPtr + (quotesBase + j * 16)) =
      q.readU64 (ctx.dataPtr + (quotesBase + j * 16)) by svm_frame_close]
    exact leg.1

open OracleAmmMatcher OracleAdapter TypedOracleAmmSpecs
/-- AMM quotes enforce the selected market's inventory and utilization caps, close modes and price band. -/
theorem oracleAmm_match_enforces_paused_allowed_and_caps
    {input : Ptr} {s t : SvmState} (h : handleOracleAmmQuote input s = .ok () t) :
    ∃ (ctx feed ply : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr) (index : UInt64),
    parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feed, ply, ix, prog) s ∧ let d := ctx.dataPtr
    let o := ix.ptr + 32
    let mid := s.readU64 (o + 8)
    let mark := s.readU64 (o + 32)
    let move := s.readU64 (o + 40)
    let qty := s.readU64 (o + 16)
    let count := (s.readU8 (d + AmmOff.allowedCount)).toUInt64
    let slot := d + AmmOff.slotsBase + index * AmmOff.slotStride
    (s.readU8 (ix.ptr + 1)).toUInt64 = 1 ∧ index < count ∧ s.readU64 (d + (AmmOff.allowedMarkets + index * 8)) = mid ∧
    AmmRiskCaps d slot ply.dataPtr feed mid qty mark count (s.readU8 (o + 0)) (s.readU8 (o + 1)) (s.readU8 (o + 2)) s ∧
    (d.toNat + 32 ≤ 2 ^ 64 → ∃ afterConfidence, AbstractCompanionSuite.AmmFeedAccepted slot feed afterConfidence ∧
    AbstractCompanionSuite.AmmQuoteBounds d slot ply.dataPtr mid qty mark move
    (s.readU8 (o + 0)) (s.readU8 (o + 1)) s t afterConfidence) := by
  unfold handleOracleAmmQuote at h
  svm_symexec h
  obtain ⟨index, _, loop, h⟩ := step_bind h
  obtain ⟨rfl, allowed⟩ := ammMarketSlot loop
  svm_symexec h
  refine ⟨ctx, feedAcc, lpPfl, ix, progId, index, hparse, hreq_5, hreq_8, allowed hreq_8 hreq_7.2,
    (quoteBody_risk_and_header h).1, fun span =>
    AbstractCompanionSuite.oracleAmm_nonReducing_clamp_exact span hreq_6.2 h⟩

end Percolator.Verify.AbstractCompanionMatchers

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompanionMatchers."
