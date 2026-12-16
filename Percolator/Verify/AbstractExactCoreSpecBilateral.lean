import Percolator.Verify.AbstractExactCoreSpecDuo
import LeanSVM.Verify.Hygiene
/-!
# Exact functional spec of `bilateralReduceCore` (Issue #171, keystone)

The shared bilateral OI, raw-basis, and derived-ADL reduction of `tradeCore`, as the exact
two-portfolio record update `bilatQ` with pinned ADL values, plus every success guard the compiled
kernel checks, proved once against the compiled kernel.
-/
namespace Percolator.Verify.AbstractExactCoreSpecBilateral
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecSettleModel Percolator.Verify.AbstractExactCoreSpecSettle
open Percolator.Verify.AbstractExactCoreSpecLegRaw Percolator.Verify.AbstractTradeWire3
open Percolator.Verify.AbstractExactCoreSpecDuo

/-- Derived ADL factor `⌊ADL_ONE · oi / raw⌋`, saturated at `ADL_ONE` when `raw = 0` or `raw ≤ oi`. -/
def adlNat (oi raw : UInt64) : Nat :=
  if raw = 0 ∨ raw ≤ oi then 1000000000 else 1000000000 * oi.toNat / raw.toNat

/-- Floor closeable quantity `⌊rawB · oi / raw⌋` of a leg (`rawB` when `oi ≥ raw`, `0` when `raw = 0`). -/
def closeCapNat (rawB oi raw : UInt64) : Nat :=
  if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else rawB.toNat * oi.toNat / raw.toNat

/-- Every success guard `bilateralReduceCore` checks, as facts about the pre-state records. -/
structure BilatGuards (x : Duo) (qty redL redS : UInt64) (req : Bool) : Prop where
  qtyL : qty.toNat ≤ x.mkt.oiLong.toNat
  qtyS : qty.toNat ≤ x.mkt.oiShort.toNat
  posL : 0 < redL.toNat
  posS : 0 < redS.toNat
  mktL : redL.toNat ≤ x.mkt.rawBasisLong.toNat
  mktS : redS.toNat ≤ x.mkt.rawBasisShort.toNat
  legL : redL.toNat ≤ x.legL.rawBasis.toNat
  legS : redS.toNat ≤ x.legS.rawBasis.toNat
  adlL : (x.mkt.oiLong - qty).toNat ≤ (x.mkt.rawBasisLong - redL).toNat
  adlS : (x.mkt.oiShort - qty).toNat ≤ (x.mkt.rawBasisShort - redS).toNat
  remL : req = true → 0 < (x.legL.rawBasis - redL).toNat →
    0 < closeCapNat (x.legL.rawBasis - redL) (x.mkt.oiLong - qty) (x.mkt.rawBasisLong - redL)
  remS : req = true → 0 < (x.legS.rawBasis - redS).toNat →
    0 < closeCapNat (x.legS.rawBasis - redS) (x.mkt.oiShort - qty) (x.mkt.rawBasisShort - redS)

/-- One conditional remaining-quantity guard: a stack-only step that exports the positivity fact. -/
theorem capGuard {rem oi raw : UInt64} {k : SolanaM Unit} {s t : SvmState} (room : StackRoom s 8)
    (h : (if rem > 0 then (do
            let cap ← legCloseCap rem oi raw
            SolanaM.require (decide (cap > 0)) PErr.invalidParams
            k)
          else k) s = .ok () t) :
    ∃ u, StepOK s u 8 ∧ k u = .ok () t ∧ (0 < rem.toNat → 0 < closeCapNat rem oi raw) := by
  by_cases hr : rem > 0
  · simp only [hr, ↓reduceIte] at h
    bdn cap u hk
    obtain ⟨hcap, st⟩ := legCloseCap_spec room hk
    obtain ⟨hg, h⟩ := SvmPeel.bind_require_ok h
    refine ⟨u, st, h, fun _ => ?_⟩
    have hpos : 0 < cap.toNat := u64_pos_iff.mp (of_decide_eq_true hg)
    unfold closeCapNat
    rw [← hcap]
    exact hpos
  · simp only [hr, ↓reduceIte] at h
    exact ⟨s, StepOK.refl _ _, h, fun hp => absurd (u64_pos_iff.mpr hp) hr⟩

/-- Both remaining-quantity guards of `bilateralReduceCore`, run only when `req = true`. -/
theorem remGuards {req : Bool} {remL oiL rL remS oiS rS : UInt64} {k : SolanaM Unit} {s t : SvmState}
    (room : StackRoom s 16)
    (h : (if req = true then
            if remL > 0 then (do
              let cap ← legCloseCap remL oiL rL
              SolanaM.require (decide (cap > 0)) PErr.invalidParams
              if remS > 0 then (do
                let cap ← legCloseCap remS oiS rS
                SolanaM.require (decide (cap > 0)) PErr.invalidParams
                k)
              else k)
            else
              if remS > 0 then (do
                let cap ← legCloseCap remS oiS rS
                SolanaM.require (decide (cap > 0)) PErr.invalidParams
                k)
              else k
          else k) s = .ok () t) :
    ∃ u, StepOK s u 16 ∧ k u = .ok () t ∧ (req = true → 0 < remL.toNat → 0 < closeCapNat remL oiL rL) ∧
      (req = true → 0 < remS.toNat → 0 < closeCapNat remS oiS rS) := by
  cases req
  · exact ⟨s, StepOK.refl _ _, h, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
  · simp only [↓reduceIte] at h
    obtain ⟨u, st, h, gL⟩ := capGuard (room.mono (by omega)) h
    obtain ⟨v, st2, h, gS⟩ := capGuard (st.1.room_after (need := 8) room) h
    exact ⟨v, st.trans st2, h, fun _ => gL, fun _ => gS⟩

/-- Exact post-state of `bilateralReduceCore`. -/
def reduceQ (x : Duo) (qty redL redS cs : UInt64) : Duo :=
  bilatQ x (x.mkt.oiLong - qty) (x.mkt.oiShort - qty) (x.mkt.rawBasisLong - redL) (x.mkt.rawBasisShort - redS)
    (UInt64.ofNat (adlNat (x.mkt.oiLong - qty) (x.mkt.rawBasisLong - redL)))
    (UInt64.ofNat (adlNat (x.mkt.oiShort - qty) (x.mkt.rawBasisShort - redS))) redL redS cs

/-- `bilateralReduceCore` refines `reduceQ` exactly, exports all its success guards, and frames every
    other slot of both portfolios. -/
theorem bilateralReduceCore_exact {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {iL iS : UInt64}
    (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) (qty redL redS cs : UInt64) (req : Bool)
    {s t : SvmState} {x : Duo} (hx : DuoAt s d m pL pS iL iS x) (room : StackRoom s 112)
    (h : bilateralReduceCore m pL pS iL iS qty redL redS cs req s = .ok () t) :
    DuoAt t d m pL pS iL iS (reduceQ x qty redL redS cs) ∧ DuoFrame s t d m pL pS iL iS ∧
    BilatGuards x qty redL redS req := by
  have f := qf.pfL.leg hiL
  have c : Ctx s s d m pL (legPtrAt pL iL) x.dex x.mkt x.hdrL x.legL :=
    ⟨hx.rd, hx.rm, hx.rhL, hx.rlL, MemStackOr.refl _ _⟩
  unfold bilateralReduceCore at h
  simp only [← AbstractKernelInvPfl.reductionTail.eq_def] at h
  ctx_peel h
  have g1 := hg
  replace h := HandlerStepAuto.step_get (Leg.get_rawBasis_ok_iff _) h
  rw [hx.rlS] at h
  ctx_peel_step h
  have g2 := hg
  ctx_peel_step h
  have g3 := hg
  bdn adlL s1 hk1
  obtain ⟨hadlL, -, st1⟩ := deriveAdlU64_spec (room.mono (by omega)) hk1
  bdn adlS s2 hk2
  obtain ⟨hadlS, -, st2⟩ := deriveAdlU64_spec (st1.1.room_after (need := 8) (room.mono (by omega))) hk2
  have st12 := st1.trans st2
  obtain ⟨u, st3, h, gL, gS⟩ := remGuards (st12.1.room_after (need := 16) (room.mono (by omega))) h
  have st := st12.trans st3
  have c := c.stackOnly f st.2.1
  obtain ⟨hS, lS⟩ := other_pfl_frame qf hiL c
  obtain rfl := u64_eq_ofNat (n := adlNat _ _) hadlL
  obtain rfl := u64_eq_ofNat (n := adlNat _ _) hadlS
  obtain ⟨at', fr⟩ := reductionTail_exact qf hiL hiS redL redS cs _ _ _ _ _ _
    ⟨c.rd, c.rm, c.rh, c.rl, hS.trans hx.rhS, (lS iS hiS).trans hx.rlS⟩ (st.1.room_after (need := 80) room) h
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, gt_iff_lt, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt, UInt64.toNat_zero] at g1 g2 g3
  exact ⟨at', ⟨fun j hj hne => (fr.othL j hj hne).trans (Ctx.other_leg qf.pfL hiL hj hne.symm c),
      fun j hj hne => (fr.othS j hj hne).trans (lS j hj), (ctx_foot qf hiL c).trans_same fr.mem⟩,
    ⟨g1.1.1.1.1.1, g1.1.1.1.1.2, g1.1.1.1.2, g1.1.1.2, g1.1.2, g1.2, g2.1, g2.2, g3.1, g3.2, gL, gS⟩⟩

end Percolator.Verify.AbstractExactCoreSpecBilateral

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecBilateral."
