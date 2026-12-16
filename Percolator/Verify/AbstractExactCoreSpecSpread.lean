import Percolator.Verify.AbstractExactCoreSpecDuo
import LeanSVM.Verify.Hygiene
/-!
# Exact functional specs of `applyExecSpread` and `creditTradeFee` (Issue #171, keystone)

The off-mark spread transfer between the two portfolios' `capital` and the trade-fee routing into
`rewardAccrued`, as pure record updates with the exact spread amount, every success guard the
compiled kernels check, and full frames, each proved once against the compiled kernel.
-/
namespace Percolator.Verify.AbstractExactCoreSpecSpread
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecSettleModel Percolator.Verify.AbstractTradeWire3
open Percolator.Verify.AbstractExactCoreSpecDuo

/-- Post-state reads of a kernel that only rewrites the two portfolio headers. -/
structure HdrStep (s t : SvmState) (d m pL pS : Ptr) (HL HS : PortfolioHeader) : Prop where
  rd : Dex.read t d = Dex.read s d
  rm : Market.read t m = Market.read s m
  rhL : PortfolioHeader.read t pL = HL
  rhS : PortfolioHeader.read t pS = HS
  legsL : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)
  legsS : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)
  mem : MemStackOr s t (DuoFoot d m pL pS)

/-- A stack-only step keeps every typed read of the four accounts. -/
theorem HdrStep.ofStack {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {s u : SvmState}
    (hs : MemStackOr s u (fun _ => False)) :
    HdrStep s u d m pL pS (PortfolioHeader.read s pL) (PortfolioHeader.read s pS) :=
  ⟨Dex.read_eq_of_memStackOr qf.pfL.vd hs (fun _ _ h => h), Market.read_eq_of_memStackOr qf.pfL.vm hs (fun _ _ h => h),
   PortfolioHeader.read_eq_of_memStackOr (qf.pfL.leg (i := 0) (by decide)).vp hs (fun _ _ h => h),
   PortfolioHeader.read_eq_of_memStackOr (qf.pfS.leg (i := 0) (by decide)).vp hs (fun _ _ h => h),
   fun _ hj => Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hs (fun _ _ h => h),
   fun _ hj => Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hs (fun _ _ h => h), hs.weaken fun _ => False.elim⟩

/-- Sequential composition of header steps. -/
theorem HdrStep.trans {d m pL pS : Ptr} {s u t : SvmState} {HL HS HL' HS' : PortfolioHeader}
    (h1 : HdrStep s u d m pL pS HL HS) (h2 : HdrStep u t d m pL pS HL' HS') : HdrStep s t d m pL pS HL' HS' :=
  ⟨h2.rd.trans h1.rd, h2.rm.trans h1.rm, h2.rhL, h2.rhS, fun j hj => (h2.legsL j hj).trans (h1.legsL j hj),
   fun j hj => (h2.legsS j hj).trans (h1.legsS j hj), h1.mem.trans_same h2.mem⟩

/-- Swapping the two portfolios of a header step. -/
theorem HdrStep.swap {d m pL pS : Ptr} {s t : SvmState} {HL HS : PortfolioHeader}
    (h : HdrStep s t d m pL pS HL HS) : HdrStep s t d m pS pL HS HL :=
  ⟨h.rd, h.rm, h.rhS, h.rhL, h.legsS, h.legsL, h.mem.weaken fun _ => Or.symm⟩

/-- The compiled capital transfer `a → b` of `amt`: exact headers, both no-wrap guards, full frame. -/
theorem transfer_exact {d m a b : Ptr} (qf : QuadFrame d m a b) (amt : UInt64) {s t : SvmState}
    {HA HB : PortfolioHeader} (hA : PortfolioHeader.read s a = HA) (hB : PortfolioHeader.read s b = HB)
    (h : (do
      let cA ← PortfolioHeader.get_capital a
      SolanaM.require (decide (cA ≥ amt)) PErr.insufficientFunds
      PortfolioHeader.set_capital a (cA - amt)
      let _ ← PortfolioHeader.add_capital b amt
      pure ()) s = .ok () t) :
    HdrStep s t d m a b { HA with capital := HA.capital - amt } { HB with capital := HB.capital + amt } ∧
    amt.toNat ≤ HA.capital.toNat ∧ HB.capital.toNat + amt.toNat < 2 ^ 64 := by
  have z8 : (0 : UInt64).toNat < 8 := by decide
  have f := qf.pfL.leg z8
  have c : Ctx s s d m a (legPtrAt a 0) (Dex.read s d) (Market.read s m) HA (Leg.read s (legPtrAt a 0)) :=
    ⟨rfl, rfl, hA, rfl, MemStackOr.refl _ _⟩
  ctx_peel_step h
  ctx_peel_step h
  ctx_peel_step h
  rename_i s1
  have g := hg
  have c1 := c
  obtain ⟨hB1, lB1⟩ := other_pfl_frame qf z8 c1
  have f := qf.pfS.leg z8
  have c : Ctx s1 s1 d m b (legPtrAt b 0) (Dex.read s d) (Market.read s m) HB (Leg.read s1 (legPtrAt b 0)) :=
    ⟨c1.rd, c1.rm, hB1.trans hB, rfl, MemStackOr.refl _ _⟩
  ctx_peel_step h
  obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  obtain ⟨hA2, lA2⟩ := other_pfl_frame qf.swap z8 c
  refine ⟨⟨c.rd, c.rm, hA2.trans c1.rh, c.rh, fun j hj => (lA2 j hj).trans ?_, fun j hj => Eq.trans ?_ (lB1 j hj),
    (ctx_foot qf z8 c1).trans_same ((ctx_foot qf.swap z8 c).weaken fun _ => Or.symm)⟩,
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true g), ro⟩
  · by_cases e : j = 0
    · subst e
      exact c1.rl
    · exact Ctx.other_leg qf.pfL z8 hj (Ne.symm e) c1
  · by_cases e : j = 0
    · subst e
      exact c.rl
    · exact Ctx.other_leg qf.pfS z8 hj (Ne.symm e) c

/-- Absolute gap between the execution price and the mark. -/
def spreadDiff (execPrice mark : UInt64) : UInt64 :=
  if execPrice > mark then execPrice - mark else mark - execPrice

/-- Exact spread `⌈qty · |execPrice - mark| / POS_SCALE⌉`. -/
def spreadNat (qty execPrice mark : UInt64) : Nat :=
  (qty.toNat * (spreadDiff execPrice mark).toNat + 1000000 - 1) / 1000000

/-- The optional clamp block of `applyExecSpread`: a stack-only step exporting the clamp fact. -/
theorem clampStep {m : Ptr} {clamp : Bool} {diff : UInt64} {k : Unit → SolanaM Unit} {s t : SvmState}
    {M : Market} (hM : Market.read s m = M) (room : StackRoom s 8)
    (h : (if clamp = true then do
            let imBps ← Market.get_imBps m
            let mmBps ← Market.get_mmBps m
            let maxSlip ← mulDiv64 M.markPrice (imBps - mmBps) BPS_DEN
            let r ← SolanaM.require (decide (diff ≤ maxSlip)) PErr.execPriceClamp
            k r
          else k ()) s = .ok () t) :
    ∃ u, StepOK s u 8 ∧ k () u = .ok () t ∧
      (clamp = true → diff.toNat ≤ M.markPrice.toNat * (M.imBps - M.mmBps).toNat / 10000) := by
  cases clamp
  · exact ⟨s, StepOK.refl _ _, h, fun e => absurd e (by decide)⟩
  · simp only [↓reduceIte] at h
    replace h := HandlerStepAuto.step_get (Market.get_imBps_ok_iff _) h
    replace h := HandlerStepAuto.step_get (Market.get_mmBps_ok_iff _) h
    rw [hM] at h
    obtain ⟨slip, u, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨-, hslip, st⟩ := mulDiv64_step room hk
    obtain ⟨hg, h⟩ := SvmPeel.bind_require_ok h
    refine ⟨u, st, h, fun _ => ?_⟩
    have hle := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hg)
    rwa [hslip, c_bps_den] at hle

/-- Long pays `a` of capital to short. -/
def payLS (x : Duo) (a : UInt64) : Duo :=
  { x with hdrL := { x.hdrL with capital := x.hdrL.capital - a },
           hdrS := { x.hdrS with capital := x.hdrS.capital + a } }

/-- Short pays `a` of capital to long. -/
def paySL (x : Duo) (a : UInt64) : Duo :=
  { x with hdrL := { x.hdrL with capital := x.hdrL.capital + a },
           hdrS := { x.hdrS with capital := x.hdrS.capital - a } }

/-- Exact post-state of `applyExecSpread`: a no-op at `execPrice = 0`, at the mark, or on a zero spread. -/
def spreadQ (x : Duo) (qty execPrice : UInt64) : Duo :=
  if (execPrice == 0) = true then x
  else if (execPrice == x.mkt.markPrice) = true then x
  else if UInt64.ofNat (spreadNat qty execPrice x.mkt.markPrice) > 0 then
    if execPrice > x.mkt.markPrice then payLS x (UInt64.ofNat (spreadNat qty execPrice x.mkt.markPrice))
    else paySL x (UInt64.ofNat (spreadNat qty execPrice x.mkt.markPrice))
  else x

/-- Case elimination for `spreadQ`: a no-op or one of the two transfers of some amount. -/
theorem spreadQ_cases (P : Duo → Prop) (x : Duo) (qty execPrice : UInt64) (h0 : P x)
    (hL : ∀ a, P (payLS x a)) (hS : ∀ a, P (paySL x a)) : P (spreadQ x qty execPrice) := by
  unfold spreadQ
  split
  · exact h0
  · split
    · exact h0
    · split
      · split
        · exact hL _
        · exact hS _
      · exact h0

/-- Success guards of `applyExecSpread` whenever the price is live and off the mark: the spread fits
    in a word, the optional clamp holds, and the transfer wraps neither capital. -/
structure SpreadGuards (x : Duo) (qty execPrice : UInt64) (clamp : Bool) : Prop where
  fits : spreadNat qty execPrice x.mkt.markPrice < 2 ^ 64
  clamped : clamp = true → (spreadDiff execPrice x.mkt.markPrice).toNat ≤
    x.mkt.markPrice.toNat * (x.mkt.imBps - x.mkt.mmBps).toNat / 10000
  longPays : execPrice > x.mkt.markPrice →
    spreadNat qty execPrice x.mkt.markPrice ≤ x.hdrL.capital.toNat ∧
    x.hdrS.capital.toNat + spreadNat qty execPrice x.mkt.markPrice < 2 ^ 64
  shortPays : ¬ execPrice > x.mkt.markPrice →
    spreadNat qty execPrice x.mkt.markPrice ≤ x.hdrS.capital.toNat ∧
    x.hdrL.capital.toNat + spreadNat qty execPrice x.mkt.markPrice < 2 ^ 64

/-- `applyExecSpread` refines `spreadQ` exactly, frames dex, market, and all legs, and exports its
    success guards. -/
theorem applyExecSpread_exact {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) (qty execPrice : UInt64)
    (clamp : Bool) {s t : SvmState} {x : Duo} (hM : Market.read s m = x.mkt)
    (hL : PortfolioHeader.read s pL = x.hdrL) (hS : PortfolioHeader.read s pS = x.hdrS)
    (room : StackRoom s 16) (h : applyExecSpread m pL pS qty execPrice clamp s = .ok () t) :
    HdrStep s t d m pL pS (spreadQ x qty execPrice).hdrL (spreadQ x qty execPrice).hdrS ∧
    (execPrice ≠ 0 → execPrice ≠ x.mkt.markPrice → SpreadGuards x qty execPrice clamp) := by
  have base : HdrStep s s d m pL pS x.hdrL x.hdrS := hL ▸ hS ▸ HdrStep.ofStack qf (MemStackOr.refl _ _)
  unfold applyExecSpread at h
  by_cases h0 : (execPrice == 0) = true
  · simp only [h0, ↓reduceIte] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    simp only [spreadQ, h0, ↓reduceIte]
    exact ⟨base, fun hne => absurd (beq_iff_eq.mp h0) hne⟩
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
  replace h := HandlerStepAuto.step_get (Market.get_markPrice_ok_iff _) h
  rw [hM] at h
  by_cases hm : (execPrice == x.mkt.markPrice) = true
  · simp only [hm, ↓reduceIte] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    simp only [spreadQ, h0, hm, Bool.false_eq_true, ↓reduceIte]
    exact ⟨base, fun _ hne => absurd (beq_iff_eq.mp hm) hne⟩
  simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨u, st, h, gC⟩ := clampStep hM (room.mono (by omega)) h
  obtain ⟨spread, v, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, hsp, st2⟩ := mulDiv64Ceil_step (st.1.room_after (need := 8) room) hk
  replace hsp : spread.toNat = spreadNat qty execPrice x.mkt.markPrice := hsp
  have hfit : spreadNat qty execPrice x.mkt.markPrice < 2 ^ 64 := hsp ▸ spread.toNat_lt
  obtain rfl := u64_eq_ofNat hsp
  have pre : HdrStep s v d m pL pS x.hdrL x.hdrS := hL ▸ hS ▸ HdrStep.ofStack qf (st.trans st2).2.1
  simp only [spreadQ, h0, hm, Bool.false_eq_true, ↓reduceIte]
  by_cases hpos : UInt64.ofNat (spreadNat qty execPrice x.mkt.markPrice) > 0
  · simp only [hpos, ↓reduceIte] at h ⊢
    by_cases hgt : execPrice > x.mkt.markPrice
    · simp only [hgt, ↓reduceIte] at h ⊢
      obtain ⟨step, g1, g2⟩ := transfer_exact qf _ pre.rhL pre.rhS h
      rw [hsp] at g1 g2
      exact ⟨pre.trans step, fun _ _ => ⟨hfit, gC, fun _ => ⟨g1, g2⟩, fun hn => absurd hgt hn⟩⟩
    · simp only [hgt, ↓reduceIte] at h ⊢
      obtain ⟨step, g1, g2⟩ := transfer_exact qf.swap _ pre.rhS pre.rhL h
      rw [hsp] at g1 g2
      exact ⟨pre.trans step.swap, fun _ _ => ⟨hfit, gC, fun hy => absurd hy hgt, fun _ => ⟨g1, g2⟩⟩⟩
  · simp only [hpos, ↓reduceIte] at h ⊢
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have hz : spreadNat qty execPrice x.mkt.markPrice = 0 := by
      have := u64_eq_zero_of_not_pos hpos
      rw [this] at hsp
      exact hsp.symm
    refine ⟨pre, fun _ _ => ⟨hfit, gC, fun _ => ?_, fun _ => ?_⟩⟩
    all_goals
      rw [hz]
      exact ⟨Nat.zero_le _, UInt64.toNat_lt _⟩

/-- Dex after `creditTradeFee`: the fee leaves `totalCapital` for `totalRewards`. -/
def feeDex (D : Dex) (fee : UInt64) : Dex :=
  { D with totalCapital := D.totalCapital - fee, totalRewards := D.totalRewards + fee }

/-- Market after `creditTradeFee`: the fee accrues to `rewardAccrued`. -/
def feeMkt (M : Market) (fee : UInt64) : Market := { M with rewardAccrued := M.rewardAccrued + fee }

/-- `creditTradeFee` refines `feeDex` / `feeMkt` exactly and wraps none of the three counters. -/
theorem creditTradeFee_exact {d m p lp : Ptr} (f : Frame d m p lp) (fee : UInt64) {s0 s t : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : creditTradeFee d m fee s = .ok () t) :
    Ctx s0 t d m p lp (feeDex D fee) (feeMkt M fee) H L ∧ fee.toNat ≤ D.totalCapital.toNat ∧
    M.rewardAccrued.toNat + fee.toNat < 2 ^ 64 ∧ D.totalRewards.toNat + fee.toNat < 2 ^ 64 := by
  unfold creditTradeFee at h
  ctx_peel_step h
  have g1 := ro
  ctx_peel_step h
  have g2 := ro
  ctx_peel_step h
  obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  exact ⟨c, g1, g2, ro⟩

end Percolator.Verify.AbstractExactCoreSpecSpread

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecSpread."
