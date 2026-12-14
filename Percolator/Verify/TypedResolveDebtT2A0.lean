import Percolator.Verify.TypedResolveDebtRawDelta
import Percolator.Verify.TypedResolveDebtDmp
import Percolator.Verify.TypedMarketSumsT2
import LeanSVM.Verify.Hygiene
/-! Split helper for `TypedResolveDebtT2A` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtT2A0
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt
open TypedTradeWire1 TypedTradeWire2 TypedLiqPhases TypedLiqMode1 TypedLiqId
open TypedKernelInvPfl TypedMarketSumsT2 TypedOiLeRawBase
open TypedResolveDebtBase TypedResolveDebtKernelsA TypedResolveDebtLegOps
open TypedResolveDebtLegKernels TypedResolveDebtDmp
open TypedResolveDebtRawDeltaA TypedResolveDebtRawDelta
theorem adlActive_debt {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (side : UInt8) (raw : UInt64) (room : StackRoom s 48)
    (hSide : side = SIDE_LONG ∨ side = SIDE_SHORT)
    (h : adlActive m side raw s = .ok () t)
    (preOi : OiLeRawMkt (Market.read s m))
    (preAct : (Market.read s m).status = STATUS_ACTIVE → (Market.read s m).oiLong = (Market.read s m).oiShort)
    (preRes : ResolvedOk (Market.read s m)) :
    OiLeRawMkt (Market.read t m) ∧
    (Market.read t m).kLong = (Market.read s m).kLong ∧
    (Market.read t m).kShort = (Market.read s m).kShort ∧
    (Market.read t m).realizedPool = (Market.read s m).realizedPool ∧
    (Market.read t m).totalPosPnl = (Market.read s m).totalPosPnl ∧
    (Market.read t m).insFronted = (Market.read s m).insFronted ∧
    (Market.read t m).resolvedNum = (Market.read s m).resolvedNum ∧
    (Market.read t m).resolvedDen = (Market.read s m).resolvedDen ∧
    ((Market.read t m).status = STATUS_ACTIVE → (Market.read t m).oiLong = (Market.read t m).oiShort) ∧
    ResolvedOk (Market.read t m) ∧
    (Market.read t m).rawBasisLong.toNat =
      (if side = SIDE_LONG then (Market.read s m).rawBasisLong.toNat - raw.toNat
       else (Market.read s m).rawBasisLong.toNat) ∧
    (Market.read t m).rawBasisShort.toNat =
      (if side = SIDE_SHORT then (Market.read s m).rawBasisShort.toNat - raw.toNat
       else (Market.read s m).rawBasisShort.toNat) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold adlActive at h
  svm_symexec h using [prop_step, adl_step]
  have c := ((c.stackOnly f hproportionalOiForRawU64_1).stackOnly f hderiveAdlU64_1).stackOnly f hderiveAdlU64_1_1
  have sr : StackRoom _ 16 := hstack.room_after (room.mono (by omega))
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · setM Market.read_after_set_status
    have hCl := closeSingleLegSide_debt pf (side == SIDE_LONG) raw true
      (sr.of_sp_eq (storeU8_sp hk)) h (c.rm.symm ▸ preOi)
    have hStWd : (Market.read t m).status = STATUS_WINDDOWN := by
      rw [hCl.2.2.2.2.2.2.1, c.rm]
    refine ⟨hCl.1, by rw [hCl.2.1, c.rm], by rw [hCl.2.2.1, c.rm], by rw [hCl.2.2.2.1, c.rm],
      by rw [hCl.2.2.2.2.1, c.rm], by rw [hCl.2.2.2.2.2.1, c.rm], by rw [hCl.2.2.2.2.2.2.2.1, c.rm],
      by rw [hCl.2.2.2.2.2.2.2.2.1, c.rm],
      fun hAct => absurd (hStWd.symm.trans hAct) (by decide),
      fun hRes => absurd (hStWd.symm.trans hRes) (by decide), ?_, ?_, ?_⟩
    · rw [hCl.2.2.2.2.2.2.2.2.2.1, c.rm]
      rcases hSide with rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte]
      · simp only [show (SIDE_SHORT == SIDE_LONG) = false by decide,
          show SIDE_SHORT ≠ SIDE_LONG by decide, Bool.false_eq_true, ↓reduceIte]
    · rw [hCl.2.2.2.2.2.2.2.2.2.2.1, c.rm]
      rcases hSide with rfl | rfl
      · simp only [beq_self_eq_true, show SIDE_LONG ≠ SIDE_SHORT by decide, ↓reduceIte]
      · simp only [show (SIDE_SHORT == SIDE_LONG) = false by decide, Bool.false_eq_true, ↓reduceIte]
    · intro j hj
      rw [hCl.2.2.2.2.2.2.2.2.2.2.2.2 j hj]
      by_cases hji : j = i
      · subst j
        exact c.rl
      · exact Ctx.other_leg pf hi hj (Ne.symm hji) c
  · obtain ⟨hreq, h⟩ := SvmPeel.bind_require_ok h
    setM Market.read_after_set_oiLong
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_oiShort
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_rawBasisLong
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    setM Market.read_after_set_rawBasisShort
    have hstack := StackStep.of_sp hstack (storeU64_sp hk)
    bd
    obtain ⟨_, _, st⟩ := deriveAdlU64_spec (hstack.room_after (need := 8) (room.mono (by omega))) hk
    have c := c.stackOnly f st.2.1
    setM Market.read_after_set_adlLong
    have hstack := StackStep.of_sp (hstack.trans st.1) (storeU64_sp hk)
    bd
    obtain ⟨_, _, st⟩ := deriveAdlU64_spec (hstack.room_after (need := 8) (room.mono (by omega))) hk
    have c := c.stackOnly f st.2.1
    obtain ⟨read, writes⟩ := Market.read_after_set_adlShort _ _ _ _ f.vm h
    have c := c.wM f (by decide) (by decide) (c.rm ▸ read) writes
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hreq
    have hRL : (Market.read t m).rawBasisLong.toNat =
        if side = SIDE_LONG then (Market.read s m).rawBasisLong.toNat - raw.toNat
        else (Market.read s m).rawBasisLong.toNat := by
      rw [c.rm]
      dsimp only
      rw [u64_sub_toNat (by simpa only [beq_iff_eq] using hsub)]
      rcases hSide with rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte]
        rfl
      · simp only [show (SIDE_SHORT == SIDE_LONG) = false by decide,
          show SIDE_SHORT ≠ SIDE_LONG by decide, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_zero, Nat.sub_zero]
        rfl
    have hRS : (Market.read t m).rawBasisShort.toNat =
        if side = SIDE_SHORT then (Market.read s m).rawBasisShort.toNat - raw.toNat
        else (Market.read s m).rawBasisShort.toNat := by
      rw [c.rm]
      dsimp only
      rw [u64_sub_toNat (by simpa only [beq_iff_eq] using hsub_1)]
      rcases hSide with rfl | rfl
      · simp only [show (SIDE_LONG == SIDE_SHORT) = false by decide,
          show SIDE_LONG ≠ SIDE_SHORT by decide, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_zero, Nat.sub_zero]
        rfl
      · simp only [beq_self_eq_true, ↓reduceIte]
        rfl
    refine ⟨by rw [c.rm]
               exact ⟨UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2⟩,
      by rw [c.rm], by rw [c.rm], by rw [c.rm], by rw [c.rm], by rw [c.rm], by rw [c.rm], by rw [c.rm],
      fun hAct => by
        rw [c.rm] at hAct ⊢
        dsimp only at hAct ⊢
        have hOiEq : s.readU64 (m + Market.oiLongOff) = s.readU64 (m + Market.oiShortOff) := preAct hAct
        rw [hOiEq],
      fun hRes => by
        have hResS : (Market.read s m).status = STATUS_RESOLVED := by
          rw [c.rm] at hRes
          exact hRes
        obtain ⟨h1, h2, h3, h4⟩ := preRes hResS
        have hL0 : (Market.read t m).rawBasisLong = 0 := UInt64.toNat_inj.mp (by
          rw [hRL, h3, UInt64.toNat_zero]
          split
          all_goals omega)
        have hS0 : (Market.read t m).rawBasisShort = 0 := UInt64.toNat_inj.mp (by
          rw [hRS, h4, UInt64.toNat_zero]
          split
          all_goals omega)
        exact ⟨c.rm.symm ▸ h1, c.rm.symm ▸ h2, hL0, hS0⟩,
      hRL, hRS, fun j hj => by
        by_cases hji : j = i
        · subst j
          exact c.rl
        · exact Ctx.other_leg pf hi hj (Ne.symm hji) c⟩

#print axioms adlActive_debt
end Percolator.Verify.TypedResolveDebtT2A0
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtT2A0."
