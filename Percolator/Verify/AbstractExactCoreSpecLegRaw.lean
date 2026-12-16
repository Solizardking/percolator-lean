import Percolator.Verify.AbstractExactCoreSpecSettle
import Percolator.Verify.AbstractKernelInvPfl
import LeanSVM.Verify.Hygiene
/-!
# Exact functional specs of `creditLegRaw` and `debitLegRaw` (Issue #171, keystone)

The two raw-basis leg kernels shared by every `tradeCore` mode, as pure record updates followed by
the exact margin resync `syncQ`. Each is proved once against the compiled kernel.
-/
namespace Percolator.Verify.AbstractExactCoreSpecLegRaw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecSettleModel Percolator.Verify.AbstractExactCoreSpecSettle

/-- Records after crediting `rawAdd` basis, before the margin resync: a flat slot takes the target
    side, the market's current side index, and bumps `activeLegs`. -/
def creditPre (q : Quad) (side : UInt8) (rawAdd : UInt64) : Quad :=
  if (q.leg.side == SIDE_FLAT) = true then
    { q with mkt := { q.mkt with activeLegs := q.mkt.activeLegs + 1 },
             leg := { q.leg with side := side, entryK := Specs.kSideOf q.mkt side,
                                 rawBasis := q.leg.rawBasis + rawAdd } }
  else { q with leg := { q.leg with rawBasis := q.leg.rawBasis + rawAdd } }

/-- Exact post-state of `creditLegRaw`. -/
def creditQ (q : Quad) (side : UInt8) (rawAdd cs : UInt64) : Quad := syncQ (creditPre q side rawAdd) cs

/-- `creditLegRaw` refines `creditQ` exactly, never wraps the leg's basis, and frames other legs. -/
theorem creditLegRaw_exact {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (side : UInt8) (rawAdd cs : UInt64) {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (room : StackRoom s 40)
    (h : creditLegRaw m p i side rawAdd cs s = .ok () t) :
    Ctx s t d m p (legPtrAt p i) (creditQ ⟨D, M, H, L⟩ side rawAdd cs).dex (creditQ ⟨D, M, H, L⟩ side rawAdd cs).mkt
      (creditQ ⟨D, M, H, L⟩ side rawAdd cs).hdr (creditQ ⟨D, M, H, L⟩ side rawAdd cs).leg ∧
    L.rawBasis.toNat + rawAdd.toNat < 2 ^ 64 ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold creditLegRaw at h
  ctx_peel h
  by_cases hFl : (L.side == SIDE_FLAT) = true
  · simp only [hFl, ↓reduceIte] at h
    bdn v sX hk
    obtain ⟨r, w⟩ := Leg.read_after_set_side _ _ _ _ f.vl hk
    rw [c.rl] at r
    have c := c.wL f (by decide) (by decide) r w
    have hKL : sX.readU64 (m + Market.kLongOff) = M.kLong := congrArg Market.kLong c.rm
    have hKS : sX.readU64 (m + Market.kShortOff) = M.kShort := congrArg Market.kShort c.rm
    cases hTS : (side == SIDE_LONG)
    all_goals
      simp only [hTS, Bool.false_eq_true, ↓reduceIte] at h
      replace h := SvmPeel.bind_loadU64_ok h
      first
        | rw [hKL] at h
        | rw [hKS] at h
      ctx_peel h
      have fin := syncLegMargins_exact pf hi cs c.rd c.rm c.rh c.rl
        (StackRoom.of_sp_eq room (by
          simp only [Leg.add_rawBasis, Leg.set_side, Leg.set_entryK, Market.add_activeLegs] at *
          grind only [→ storeU8_sp, → storeU64_sp, → AbstractKernelInvPfl.addU64AtErr_sp])) h
      have c := c.trans fin
      refine ⟨?_, by assumption, fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩
      simp only [creditQ, creditPre, hFl, ↓reduceIte, Specs.kSideOf, hTS, Bool.false_eq_true]
      exact c
  · simp only [hFl, Bool.false_eq_true, ↓reduceIte] at h
    ctx_peel h
    have fin := syncLegMargins_exact pf hi cs c.rd c.rm c.rh c.rl
      (StackRoom.of_sp_eq room (by
        simp only [Leg.add_rawBasis] at *
        grind only [→ AbstractKernelInvPfl.addU64AtErr_sp])) h
    have c := c.trans fin
    refine ⟨?_, by assumption, fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩
    simp only [creditQ, creditPre, hFl, Bool.false_eq_true, ↓reduceIte]
    exact c

/-- Records after debiting `rawSub` basis, before the margin resync: an emptied slot goes flat and
    drops `activeLegs`. -/
def debitPre (q : Quad) (rawSub : UInt64) : Quad :=
  if (q.leg.rawBasis - rawSub == 0) = true then
    { q with mkt := { q.mkt with activeLegs := q.mkt.activeLegs - 1 },
             leg := { q.leg with rawBasis := q.leg.rawBasis - rawSub, side := SIDE_FLAT } }
  else { q with leg := { q.leg with rawBasis := q.leg.rawBasis - rawSub } }

/-- Exact post-state of `debitLegRaw`. -/
def debitQ (q : Quad) (rawSub cs : UInt64) : Quad := syncQ (debitPre q rawSub) cs

/-- `debitLegRaw` refines `debitQ` exactly and frames other legs. -/
theorem debitLegRaw_exact {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (rawSub cs : UInt64) {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (room : StackRoom s 40)
    (h : debitLegRaw m p i rawSub cs s = .ok () t) :
    Ctx s t d m p (legPtrAt p i) (debitQ ⟨D, M, H, L⟩ rawSub cs).dex (debitQ ⟨D, M, H, L⟩ rawSub cs).mkt
      (debitQ ⟨D, M, H, L⟩ rawSub cs).hdr (debitQ ⟨D, M, H, L⟩ rawSub cs).leg ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold debitLegRaw at h
  ctx_peel h
  by_cases hZ : (L.rawBasis - rawSub == 0) = true
  · simp only [hZ, ↓reduceIte] at h
    ctx_peel h
    have fin := syncLegMargins_exact pf hi cs c.rd c.rm c.rh c.rl
      (StackRoom.of_sp_eq room (by
        simp only [Leg.set_rawBasis, Leg.set_side, Market.sub_activeLegs] at *
        grind only [→ storeU8_sp, → storeU64_sp, → AbstractKernelInvPfl.subU64At_sp])) h
    have c := c.trans fin
    refine ⟨?_, fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩
    simp only [debitQ, debitPre, hZ, ↓reduceIte]
    exact c
  · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at h
    have fin := syncLegMargins_exact pf hi cs c.rd c.rm c.rh c.rl
      (StackRoom.of_sp_eq room (by
        simp only [Leg.set_rawBasis] at *
        grind only [→ storeU64_sp])) h
    have c := c.trans fin
    refine ⟨?_, fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩
    simp only [debitQ, debitPre, hZ, Bool.false_eq_true, ↓reduceIte]
    exact c

end Percolator.Verify.AbstractExactCoreSpecLegRaw

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLegRaw."
