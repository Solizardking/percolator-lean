import Percolator.Verify.AbstractExactCoreSpecSpread
import Percolator.Verify.AbstractPoolBucketTrace
import LeanSVM.Verify.Hygiene
/-!
# Exact continuation steps of the `tradeCore` position hand-off (Issue #171, keystone)

The optional blocks of `tradeCore` in `mode = 2 / 3` (oracle guard, remaining-cap guard, spread
orientation, fee block, seller margin check), each stepped once against the compiled code with an
arbitrary continuation: every lemma returns the exact kernel calls made by the block, the typed
effect of the direct writes, the guard facts and the stack step, and hands back the continuation.
-/
namespace Percolator.Verify.AbstractExactCoreSpecTradeHandoffSteps
open LeanSVM LeanSVM.Verify Percolator LeanSVM.Verify.MathSpecs AbstractTradeWire3 AbstractPoolBucketTradeRules
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs AbstractExactCoreSpecSpread AbstractExactCoreSpecDuo

/-- Side handed off by `tradeCore`: long in `mode = 2`, short otherwise. -/
def hoSide (mode : UInt8) : UInt8 := if mode == 2 then SIDE_LONG else SIDE_SHORT

/-- Open interest of the handed-off side. -/
def sideOi (M : Market) (mode : UInt8) : UInt64 := if mode == 2 then M.oiLong else M.oiShort

/-- Market raw basis of the handed-off side. -/
def sideRaw (M : Market) (mode : UInt8) : UInt64 := if mode == 2 then M.rawBasisLong else M.rawBasisShort

/-- The side-indexed raw loads of `tradeCore` are the typed market fields. -/
theorem side_reads (s : SvmState) (m : Ptr) (mode : UInt8) :
    s.readU64 (m + if (mode == 2) = true then Market.oiLongOff else Market.oiShortOff) =
      sideOi (Market.read s m) mode ∧
    s.readU64 (m + if (mode == 2) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) =
      sideRaw (Market.read s m) mode := by
  by_cases h2 : (mode == 2) = true
  all_goals simp only [sideOi, sideRaw, h2, ↓reduceIte]
  all_goals exact ⟨rfl, rfl⟩

/-- Floor effective close cap of a leg, the value computed by `legCloseCap`. -/
def closeCapNat (rawB oi raw : UInt64) : Nat :=
  if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else rawB.toNat * oi.toNat / raw.toNat

/-- Optional oracle-freshness guard: a pure check, kept as an exact call when the market is active. -/
theorem oracle_cont {m cur : Ptr} {st : UInt8} {s t : SvmState} {k : SolanaM Unit}
    (h : (if st == STATUS_ACTIVE then checkOracleFresh m cur >>= fun _ => k else k) s = .ok () t) :
    (st = STATUS_ACTIVE → checkOracleFresh m cur s = .ok () s) ∧ k s = .ok () t := by
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨hA, h1⟩ | ⟨hA, h1⟩
  · obtain ⟨_, s1, hO, hk⟩ := (bind_ok_iff ..).mp h1
    obtain rfl := PureM.eq_state (checkOracleFresh_pure m cur) hO
    exact ⟨fun _ => hO, hk⟩
  · exact ⟨fun e => absurd (beq_iff_eq.mpr e) hA, h1⟩

/-- Remaining-cap guard after the seller's reduction: stack-only, exporting the guard fact. -/
theorem dust_cont {r oi rm : UInt64} {k : SolanaM Unit} {s t : SvmState} (room : StackRoom s 8)
    (h : (if r > 0 then do
        SolanaM.require ((← legCloseCap r oi rm) > 0) PErr.invalidParams
        k
      else k) s = .ok () t) :
    ∃ u, StepOK s u 8 ∧ (r > 0 → 0 < closeCapNat r oi rm) ∧ k u = .ok () t := by
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h1⟩ | ⟨hn, h1⟩
  · obtain ⟨v, s1, hc, h2⟩ := (bind_ok_iff ..).mp h1
    obtain ⟨hv, st⟩ := legCloseCap_spec room hc
    obtain ⟨hg, h3⟩ := SvmPeel.bind_require_ok h2
    refine ⟨s1, st, fun _ => ?_, h3⟩
    have := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hg)
    unfold closeCapNat
    rw [← hv]
    exact this
  · exact ⟨s, StepOK.refl _ _, fun hp => absurd hp hn, h1⟩

/-- Mode-dependent spread orientation: the exact `applyExecSpread` call of each mode. -/
theorem spread_cont {d m pL pS : Ptr} {s t : SvmState} {mode : UInt8} {qty px : UInt64} {k : SolanaM Unit}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 16)
    (h : (if mode == 2 then applyExecSpread m pS pL qty px >>= fun _ => k
      else applyExecSpread m pL pS qty px >>= fun _ => k) s = .ok () t) :
    ∃ u, (mode = 2 → applyExecSpread m pS pL qty px true s = .ok () u) ∧
      (mode ≠ 2 → applyExecSpread m pL pS qty px true s = .ok () u) ∧ StackStep s u 16 ∧ k u = .ok () t := by
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨h2, h1⟩ | ⟨h2, h1⟩
  · obtain ⟨_, u, hSp, hk⟩ := (bind_ok_iff ..).mp h1
    exact ⟨u, fun _ => hSp, fun hn => absurd (beq_iff_eq.mp h2) hn,
      (spread_rule (Q := ⟨d, m, fun b => cond b pS pL⟩) (b := true) qf.swap room.1 room.2 hSp).1, hk⟩
  · obtain ⟨_, u, hSp, hk⟩ := (bind_ok_iff ..).mp h1
    exact ⟨u, fun e => absurd (beq_iff_eq.mpr e) h2, fun _ => hSp,
      (spread_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true) qf room.1 room.2 hSp).1, hk⟩

/-- The buyer fee block of the hand-off from `s` to `u`: nothing when the fee is zero, else the
    exact capital debit of the buyer `pS` (`sC`), then `creditTradeFee` (`sF`) and
    `updatePremiumEwma`. -/
def HandoffFee (d m pL pS : Ptr) (qty px markP oiSide fee : UInt64) (s u : SvmState) : Prop :=
  (¬ fee > 0 → u = s) ∧
  (fee > 0 → fee.toNat ≤ (PortfolioHeader.read s pS).capital.toNat ∧ ∃ sC sF,
    HdrStep s sC d m pL pS (PortfolioHeader.read s pL)
      { PortfolioHeader.read s pS with capital := (PortfolioHeader.read s pS).capital - fee } ∧
    sC.stackSp = s.stackSp ∧ creditTradeFee d m fee sC = .ok () sF ∧
    updatePremiumEwma m qty px markP oiSide sF = .ok () u)

/-- The buyer fee block, stepped once: exact capital debit, the two kernel calls, no stack use. -/
theorem fee_cont {d m pL pS : Ptr} {s t : SvmState} {qty px markP oiSide fee : UInt64} {k : SolanaM Unit}
    (qf : QuadFrame d m pL pS)
    (h : (if fee > 0 then do
        let cBuy ← PortfolioHeader.get_capital pS
        SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        PortfolioHeader.set_capital pS (cBuy - fee)
        creditTradeFee d m fee
        updatePremiumEwma m qty px markP oiSide
        k
      else k) s = .ok () t) :
    ∃ u, HandoffFee d m pL pS qty px markP oiSide fee s u ∧ StackStep s u 0 ∧ k u = .ok () t := by
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨hp, h⟩ | ⟨hn, h⟩
  · have z8 : (0 : UInt64).toNat < 8 := by decide
    have f := qf.pfS.leg z8
    have c : Ctx s s d m pS (legPtrAt pS 0) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s pS)
        (Leg.read s (legPtrAt pS 0)) := ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
    ctx_peel_step h
    ctx_peel_step h
    ctx_peel_step h
    rename_i s1
    obtain ⟨hL1, lL1⟩ := other_pfl_frame qf.swap z8 c
    obtain ⟨_, sF, hFee, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, u, hPrem, hK⟩ := (bind_ok_iff ..).mp h
    have stC := (setCap_sf (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := false) qf hk).2
    have stF := (fee_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) qf hFee).1
    have stP := (premium_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) qf hPrem).1
    have step : HdrStep s s1 d m pL pS (PortfolioHeader.read s pL)
        { PortfolioHeader.read s pS with capital := (PortfolioHeader.read s pS).capital - fee } :=
      ⟨c.rd, c.rm, hL1, c.rh, lL1, fun j hj => ?_, (ctx_foot qf.swap z8 c).weaken fun _ => Or.symm⟩
    · exact ⟨u, ⟨fun hn => absurd hp hn, fun _ => ⟨UInt64.le_iff_toNat_le.mp (of_decide_eq_true hg), s1, sF, step,
        UInt64.toNat_inj.mp (Nat.le_antisymm stC.2 stC.1), hFee, hPrem⟩⟩, (stC.trans stF).trans stP, hK⟩
    · by_cases e : j = 0
      · subst e
        exact c.rl
      · exact Ctx.other_leg qf.pfS z8 hj (Ne.symm e) c
  · exact ⟨s, ⟨fun _ => rfl, fun hp => absurd hp hn⟩, StackStep.refl _ _, h⟩

/-- Whether the seller paid an off-mark spread in the hand-off (so its margin is re-checked). -/
def sellerPaid (mode : UInt8) (px markP : UInt64) : Bool :=
  (px != 0 && px != markP) && ((mode == 2 && decide (px < markP)) || (mode == 3 && decide (px > markP)))

/-- `sellerPaid` from the two branch conditions of the compiled code. -/
theorem sellerPaid_true {mode : UInt8} {px markP : UInt64} (h1 : (px != 0 && px != markP) = true)
    (h2 : (mode == 2 && decide (px < markP) || mode == 3 && decide (px > markP)) = true) :
    sellerPaid mode px markP = true := Bool.and_eq_true_iff.mpr ⟨h1, h2⟩

/-- The conditional seller margin check from `u1` to `u2`. -/
def SellerIm (pL : Ptr) (mode : UInt8) (px markP fc cur : UInt64) (u1 u2 : SvmState) : Prop :=
  (sellerPaid mode px markP = true → requirePortfolioIm pL fc cur u1 = .ok () u2) ∧
  (sellerPaid mode px markP = false → u2 = u1)

/-- Buyer margin check and conditional seller margin check: the exact calls and their stack steps. -/
theorem im_cont {d m pL pS fc : Ptr} {s t : SvmState} {mode : UInt8} {px markP cur : UInt64} {k : SolanaM Unit}
    (qf : QuadFrame d m pL pS) (room : StackRoom s 640)
    (h : (do
      requirePortfolioIm pS fc cur
      if px != 0 && px != markP then
        let sellerPaid := (mode == 2 && px < markP) || (mode == 3 && px > markP)
        if sellerPaid then do
          requirePortfolioIm pL fc cur
          k
        else k
      else k) s = .ok () t) :
    ∃ u1 u2, requirePortfolioIm pS fc cur s = .ok () u1 ∧ StackStep s u1 320 ∧
      SellerIm pL mode px markP fc cur u1 u2 ∧ StackStep u1 u2 320 ∧ k u2 = .ok () t := by
  obtain ⟨_, u1, hImS, h⟩ := (bind_ok_iff ..).mp h
  have hr0 := room.1
  obtain ⟨-, stS⟩ := requireIm_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := false) qf (by omega) room.2 hImS
  have r1 := stS.room_after (need := 320) room
  have idle : StackStep u1 u1 320 := StackStep.refl _ _
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨hne, h1⟩ | ⟨hne, h1⟩
  · rcases AbstractTradeAndLiqSpecs.ifRun h1 with ⟨hp, h2⟩ | ⟨hp, h2⟩
    · obtain ⟨_, u2, hImL, hk⟩ := (bind_ok_iff ..).mp h2
      obtain ⟨-, stL⟩ := requireIm_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true) qf r1.1 r1.2 hImL
      have paid := sellerPaid_true hne hp
      exact ⟨u1, u2, hImS, stS, ⟨fun _ => hImL, fun hf => absurd (paid.symm.trans hf) (by decide)⟩, stL, hk⟩
    · exact ⟨u1, u1, hImS, stS, ⟨fun ht => absurd (Bool.and_eq_true_iff.mp ht).2 hp, fun _ => rfl⟩,
        idle, h2⟩
  · exact ⟨u1, u1, hImS, stS, ⟨fun ht => absurd (Bool.and_eq_true_iff.mp ht).1 hne, fun _ => rfl⟩,
      idle, h1⟩

/-- Floor effective close cap computed by `sideCapAndRedU64`. -/
def sideCapNat (oi rM rL : UInt64) : Nat :=
  if oi = rM then min rL.toNat oi.toNat else min (rL.toNat * oi.toNat / rM.toNat) oi.toNat

/-- Proportional raw-basis reduction computed by `proportionalRawRedU64`. -/
def propRedNat (qty rL rM oi : UInt64) : Nat :=
  if oi = 0 ∨ rM = 0 then rL.toNat else if oi = rM then min qty.toNat rL.toNat
  else propClampNat qty.toNat rM.toNat oi.toNat rL.toNat

/-- Raw-basis reduction returned by `sideCapAndRedU64`: the whole leg on a full close, else the
    proportional reduction. -/
def sideRedNat (oi rM rL qty : UInt64) : Nat :=
  if qty.toNat = sideCapNat oi rM rL then rL.toNat else propRedNat qty rL rM oi

/-- The part of `sideCapAndRedU64` after the cap `cap` is known (computed stack-only from `s`). -/
theorem sideRed_tail {oi rM rL qty cap red : UInt64} {s s1 t : SvmState} (room : StackRoom s 16)
    (hc : cap.toNat = sideCapNat oi rM rL) (st : StepOK s s1 8)
    (h : (do
      SolanaM.require (qty <= cap) PErr.invalidParams
      let red0 ← proportionalRawRedU64 qty rL rM oi
      let red := if qty == cap then rL else red0
      SolanaM.require (red > 0 && rL >= red && rM >= red) PErr.invalidParams
      return red) s1 = .ok red t) :
    red.toNat = sideRedNat oi rM rL qty ∧ StepOK s t 16 ∧ qty.toNat ≤ sideCapNat oi rM rL ∧
    (0 < red.toNat ∧ red.toNat ≤ rL.toNat ∧ red.toNat ≤ rM.toNat) := by
  obtain ⟨g2, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨red0, s2, hred, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hr0, st2⟩ := proportionalRawRedU64_spec (st.1.room_after (need := 8) room) hred
  obtain ⟨g3, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, ge_iff_le, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, UInt64.toNat_zero] at g2 g3
  refine ⟨?_, st.trans st2, hc ▸ g2, g3.1.1, g3.1.2, g3.2⟩
  unfold sideRedNat
  rw [← hc]
  by_cases e : qty = cap
  · rw [ite_eq_left (beq_iff_eq.mpr e), ite_eq_left (congrArg UInt64.toNat e)]
  · rw [ite_eq_right (fun e' => e (beq_iff_eq.mp e')), ite_eq_right (fun e' => e (UInt64.toNat_inj.mp e'))]
    exact hr0

/-- `sideCapAndRedU64` returns exactly `sideRedNat`, is stack-only, and exports all its guards. -/
theorem sideCapAndRedU64_exact {oi rM rL qty red : UInt64} {s t : SvmState} (room : StackRoom s 16)
    (h : sideCapAndRedU64 oi rM rL qty s = .ok red t) :
    (qty.toNat ≤ oi.toNat ∧ 0 < rL.toNat ∧ 0 < rM.toNat) ∧
    red.toNat = sideRedNat oi rM rL qty ∧ StepOK s t 16 ∧ qty.toNat ≤ sideCapNat oi rM rL ∧
    (0 < red.toNat ∧ red.toNat ≤ rL.toNat ∧ red.toNat ≤ rM.toNat) := by
  unfold sideCapAndRedU64 at h
  obtain ⟨g1, h⟩ := SvmPeel.bind_require_ok h
  simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, UInt64.toNat_zero] at g1
  refine ⟨⟨g1.1.1, g1.1.2, g1.2⟩, ?_⟩
  rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨e, hc⟩ | ⟨e, hc⟩
  · obtain ⟨cap, s1, hp, hc⟩ := (bind_ok_iff ..).mp hc
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
    refine sideRed_tail room ?_ (StepOK.refl _ _) hc
    unfold sideCapNat
    rw [ite_eq_left (beq_iff_eq.mp e)]
    exact minU_toNat rL oi
  · obtain ⟨q, s0, hq, hc⟩ := (bind_ok_iff ..).mp hc
    obtain ⟨-, hqv, st⟩ := mulDiv64_step (room.mono (by decide)) hq
    obtain ⟨cap, s1, hp, hc⟩ := (bind_ok_iff ..).mp hc
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
    refine sideRed_tail room ?_ st hc
    unfold sideCapNat
    rw [ite_eq_right (fun e' => e (beq_iff_eq.mpr e')), ← hqv]
    exact minU_toNat q oi

end Percolator.Verify.AbstractExactCoreSpecTradeHandoffSteps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeHandoffSteps."
