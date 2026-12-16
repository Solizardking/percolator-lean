import Percolator.Verify.AbstractExactCoreSpecTradeModel
import Percolator.Verify.AbstractOp23LpGrowPrims

/-!
# Exact record-level specs for the shared `Trade` primitives

`applyExecSpread` (capital transfer between the two portfolio headers), stated on `TradeState` with ONE
exact refinement theorem against the compiled kernel, plus the `Ctx`-level capital write lemmas.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradePrims

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractTradeWire3 (QuadFrame)
open Percolator.Verify.AbstractExactCoreSpecTradeLeg Percolator.Verify.AbstractExactCoreSpecTradeState
open Percolator.Verify.AbstractExactCoreSpecTradeModel

/-- Exact exec-spread amount `ceil(qty * |px - mark| / POS_SCALE)` (zero at `px = 0` or `px = mark`). -/
def spreadNat (M : Market) (qty px : UInt64) : Nat :=
  if px = 0 ∨ px = M.markPrice then 0
  else (qty.toNat * (if px > M.markPrice then px - M.markPrice else M.markPrice - px).toNat +
    POS_SCALE.toNat - 1) / POS_SCALE.toNat

/-- The exec-spread amount as the word the kernel moves between the two headers. -/
def spreadAmt (M : Market) (qty px : UInt64) : UInt64 := UInt64.ofNat (spreadNat M qty px)

/-- Move `amt` of capital from the long header to the short header (identity at `amt = 0`). -/
def payLS (T : TradeState) (amt : UInt64) : TradeState :=
  if amt = 0 then T
  else { T with hdrL := { T.hdrL with capital := T.hdrL.capital - amt }
                hdrS := { T.hdrS with capital := T.hdrS.capital + amt } }

/-- Move `amt` of capital from the short header to the long header (identity at `amt = 0`). -/
def paySL (T : TradeState) (amt : UInt64) : TradeState :=
  if amt = 0 then T
  else { T with hdrS := { T.hdrS with capital := T.hdrS.capital - amt }
                hdrL := { T.hdrL with capital := T.hdrL.capital + amt } }

/-- Pure post-state of `applyExecSpread m pL pS qty px _`: `pL` pays above the mark, `pS` pays below. -/
def spreadModel (T : TradeState) (qty px : UInt64) : TradeState :=
  if px > T.mkt.markPrice then payLS T (spreadAmt T.mkt qty px) else paySL T (spreadAmt T.mkt qty px)

/-- Exactness of the spread word, solvency of the payer and no overflow at the receiver. -/
def SpreadOk (T : TradeState) (qty px : UInt64) : Prop :=
  (spreadAmt T.mkt qty px).toNat = spreadNat T.mkt qty px ∧
  if px > T.mkt.markPrice then
    spreadAmt T.mkt qty px ≤ T.hdrL.capital ∧
      T.hdrS.capital.toNat + (spreadAmt T.mkt qty px).toNat < 2 ^ 64
  else
    spreadAmt T.mkt qty px ≤ T.hdrS.capital ∧
      T.hdrL.capital.toNat + (spreadAmt T.mkt qty px).toNat < 2 ^ 64

variable {d m p lp : Ptr} {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}

theorem setCapital_ctx (f : Frame d m p lp) (c : Ctx s0 s d m p lp D M H L) {v : UInt64}
    (h : PortfolioHeader.set_capital p v s = .ok () t) :
    Ctx s0 t d m p lp D M { H with capital := v } L ∧ t.stackSp = s.stackSp := by
  obtain ⟨r, w⟩ := PortfolioHeader.read_after_set_capital _ _ _ _ f.vp h
  rw [c.rh] at r
  refine ⟨c.wH f (by decide) (by decide) r w, ?_⟩
  simp only [PortfolioHeader.set_capital] at h
  exact storeU64_sp h

theorem addCapital_ctx (f : Frame d m p lp) (c : Ctx s0 s d m p lp D M H L) {v x err : UInt64}
    (h : PortfolioHeader.add_capital p v err s = .ok x t) :
    Ctx s0 t d m p lp D M { H with capital := H.capital + v } L ∧ t.stackSp = s.stackSp ∧
      H.capital.toNat + v.toNat < 2 ^ 64 := by
  obtain ⟨r, -, -, ro, w⟩ := PortfolioHeader.read_after_add_capital _ _ _ _ _ f.vp h
  rw [c.rh] at r ro
  refine ⟨c.wH f (by decide) (by decide) r w, ?_, ro⟩
  simp only [PortfolioHeader.add_capital] at h
  exact kAddU64AtErr_sp h

theorem spreadModel_zero {T : TradeState} {qty px : UInt64} (h : spreadAmt T.mkt qty px = 0) :
    spreadModel T qty px = T := by
  unfold spreadModel payLS paySL
  rw [h]
  simp

theorem spreadModel_frame (T : TradeState) (qty px : UInt64) :
    (spreadModel T qty px).dex = T.dex ∧ (spreadModel T qty px).mkt = T.mkt ∧
    (spreadModel T qty px).legL = T.legL ∧ (spreadModel T qty px).legS = T.legS := by
  unfold spreadModel payLS paySL
  split
  all_goals
    split
    all_goals exact ⟨rfl, rfl, rfl, rfl⟩

theorem spreadOk_zero {T : TradeState} {qty px : UInt64} (z : spreadNat T.mkt qty px = 0) :
    SpreadOk T qty px := by
  have h : spreadAmt T.mkt qty px = 0 := by
    unfold spreadAmt
    rw [z]
    rfl
  unfold SpreadOk
  rw [h, z]
  refine ⟨rfl, ?_⟩
  split
  · exact ⟨UInt64.le_iff_toNat_le.mpr (Nat.zero_le _), by simpa using T.hdrS.capital.toNat_lt⟩
  · exact ⟨UInt64.le_iff_toNat_le.mpr (Nat.zero_le _), by simpa using T.hdrL.capital.toNat_lt⟩

/-- The optional `maxMoveBps` clamp check of `applyExecSpread` only touches the stack. -/
theorem clamp_skip {α : Type} {clamp : Bool} {m markP diff : UInt64} {k : SolanaM α} {a : α}
    {s t : SvmState} (room : StackRoom s 8)
    (h : (if clamp = true then (do
        let imBps ← Market.get_imBps m
        let mmBps ← Market.get_mmBps m
        let maxSlip ← Math.mulDiv64 markP (imBps - mmBps) BPS_DEN
        SolanaM.require (decide (diff ≤ maxSlip)) PErr.execPriceClamp
        k) else k) s = .ok a t) :
    ∃ u, MemStackOr s u (fun _ => False) ∧ StackStep s u 8 ∧ k u = .ok a t := by
  split at h
  · replace h := HandlerStepAuto.step_get (Market.get_imBps_ok_iff _) h
    replace h := HandlerStepAuto.step_get (Market.get_mmBps_ok_iff _) h
    bdn x u hk
    obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨-, -, st, mem, -⟩ := mulDiv64_step room hk
    exact ⟨u, mem, st, h⟩
  · exact ⟨s, MemStackOr.refl _ _, StackStep.refl _ _, h⟩

/-- Exact refinement of `applyExecSpread`: the two headers exchange exactly `spreadAmt`. -/
theorem applyExecSpread_exact {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {iL iS : UInt64}
    (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) {qty px : UInt64} {clamp : Bool} {s t : SvmState}
    {T : TradeState} (r : Reads s d m pL pS iL iS T) (room : StackRoom s 16)
    (h : applyExecSpread m pL pS qty px clamp s = .ok () t) :
    Reads t d m pL pS iL iS (spreadModel T qty px) ∧ StackStep s t 16 ∧
      OtherLegs s t pL iL ∧ OtherLegs s t pS iS ∧ SpreadOk T qty px := by
  have f := qf.pfL.leg hiL
  have c := r.ctxL
  unfold applyExecSpread at h
  split at h
  next hz =>
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h
    have zn : spreadNat T.mkt qty px = 0 := by
      simp only [spreadNat, beq_iff_eq.mp hz, true_or, ↓reduceIte]
    have z : spreadAmt T.mkt qty px = 0 := by
      unfold spreadAmt
      rw [zn]
      rfl
    rw [spreadModel_zero z]
    exact ⟨r, StackStep.refl _ _, OtherLegs.refl _ _ _, OtherLegs.refl _ _ _, spreadOk_zero zn⟩
  next hz =>
  ctx_peel h
  split at h
  next hm =>
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h
    have zn : spreadNat T.mkt qty px = 0 := by
      simp only [spreadNat, beq_iff_eq.mp hm, or_true, ↓reduceIte]
    have z : spreadAmt T.mkt qty px = 0 := by
      unfold spreadAmt
      rw [zn]
      rfl
    rw [spreadModel_zero z]
    exact ⟨r, StackStep.refl _ _, OtherLegs.refl _ _ _, OtherLegs.refl _ _ _, spreadOk_zero zn⟩
  next hm =>
  obtain ⟨u, mu, stu, h⟩ := clamp_skip (room.mono (by decide)) h
  have ru := r.stackOnly qf hiL hiS mu
  have roomU : StackRoom u 8 := StackStep.room_after (need := 8) room stu
  bdn amt v hkA
  obtain ⟨-, val, stv, mv, -⟩ := mulDiv64Ceil_step roomU hkA
  have rv := ru.stackOnly qf hiL hiS mv
  have vn : amt.toNat = spreadNat T.mkt qty px := by
    have n0 : ¬ (px = 0 ∨ px = T.mkt.markPrice) := fun e =>
      e.elim (fun e => hz (beq_iff_eq.mpr e)) (fun e => hm (beq_iff_eq.mpr e))
    simp only [spreadNat, n0, ↓reduceIte]
    exact val
  have ea : amt = spreadAmt T.mkt qty px := word_eq_ofNat vn
  have oL := (OtherLegs.of_stack qf.pfL iL mu).trans (OtherLegs.of_stack qf.pfL iL mv)
  have oS := (OtherLegs.of_stack qf.pfS iS mu).trans (OtherLegs.of_stack qf.pfS iS mv)
  have st := stu.trans stv
  subst ea
  split at h
  next hpos =>
    have hne : spreadAmt T.mkt qty px ≠ 0 := fun e => by
      rw [e] at hpos
      exact absurd hpos (by decide)
    split at h
    next hgt =>
      replace h := HandlerStepAuto.step_get (PortfolioHeader.get_capital_ok_iff _) h
      rw [rv.hdrL] at h
      obtain ⟨gcap, h⟩ := SvmPeel.bind_require_ok h
      bdn _ s3 hk3
      obtain ⟨c3, sp3⟩ := setCapital_ctx f rv.ctxL hk3
      obtain ⟨r3, oL3, oS3⟩ := rv.stepL qf hiL hiS c3
      bdn _ s4 hk4
      obtain ⟨c4, sp4, ov⟩ := addCapital_ctx (qf.pfS.leg hiS) r3.ctxS hk4
      obtain ⟨r4, oL4, oS4⟩ := r3.stepS qf hiL hiS c4
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h
      have stE : StackStep s t 16 := by
        unfold StackStep at st ⊢
        rw [sp4, sp3]
        exact st
      have eM : spreadModel T qty px =
          { T with hdrL := { T.hdrL with capital := T.hdrL.capital - spreadAmt T.mkt qty px }
                   hdrS := { T.hdrS with capital := T.hdrS.capital + spreadAmt T.mkt qty px } } := by
        simp only [spreadModel, payLS, hgt, hne, ↓reduceIte]
      have ok : SpreadOk T qty px := by
        simp only [SpreadOk, hgt, ↓reduceIte]
        exact ⟨vn, of_decide_eq_true gcap, ov⟩
      rw [eM]
      exact ⟨r4, stE, oL.trans (oL3.trans oL4), oS.trans (oS3.trans oS4), ok⟩
    next hgt =>
      replace h := HandlerStepAuto.step_get (PortfolioHeader.get_capital_ok_iff _) h
      rw [rv.hdrS] at h
      obtain ⟨gcap, h⟩ := SvmPeel.bind_require_ok h
      bdn _ s3 hk3
      obtain ⟨c3, sp3⟩ := setCapital_ctx (qf.pfS.leg hiS) rv.ctxS hk3
      obtain ⟨r3, oL3, oS3⟩ := rv.stepS qf hiL hiS c3
      bdn _ s4 hk4
      obtain ⟨c4, sp4, ov⟩ := addCapital_ctx f r3.ctxL hk4
      obtain ⟨r4, oL4, oS4⟩ := r3.stepL qf hiL hiS c4
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h
      have stE : StackStep s t 16 := by
        unfold StackStep at st ⊢
        rw [sp4, sp3]
        exact st
      have eM : spreadModel T qty px =
          { T with hdrS := { T.hdrS with capital := T.hdrS.capital - spreadAmt T.mkt qty px }
                   hdrL := { T.hdrL with capital := T.hdrL.capital + spreadAmt T.mkt qty px } } := by
        simp only [spreadModel, paySL, hgt, hne, ↓reduceIte]
      have ok : SpreadOk T qty px := by
        simp only [SpreadOk, hgt, ↓reduceIte]
        exact ⟨vn, of_decide_eq_true gcap, ov⟩
      rw [eM]
      exact ⟨r4, stE, oL.trans (oL3.trans oL4), oS.trans (oS3.trans oS4), ok⟩
  next hpos =>
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h
    have z : spreadAmt T.mkt qty px = 0 := u64_eq_zero_of_not_pos hpos
    have zn : spreadNat T.mkt qty px = 0 := by
      rw [← vn, z]
      rfl
    rw [spreadModel_zero z]
    exact ⟨rv, st, oL, oS, spreadOk_zero zn⟩

end Percolator.Verify.AbstractExactCoreSpecTradePrims

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradePrims."
