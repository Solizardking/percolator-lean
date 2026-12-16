import Percolator.Verify.AbstractExactCoreSpecLiquidateMode0
import Percolator.Verify.AbstractResolveDebtLiqAdl
import Percolator.Verify.AbstractResolveDebtSlot
import Percolator.Verify.AbstractResolveDebtLiqDebitDelta
import LeanSVM.Verify.Hygiene
/-!
# Mode-0 liquidation tail keeps the market debt invariant, from the keystone (Op 12) (Issue #171)

`mode0_debt` has the same statement as the legacy `AbstractResolveDebtLiqMode0.mode0_debt`, but it does not
step `mode0Phase`: the tail is entered through the keystone factorization
`AbstractExactCoreSpecLiquidateMode0.mode0Phase_split`, the ADL branch through
`AbstractResolveDebtLiqAdl.adlActive_debt`, and `freeLegIfEmpty` through the step-free
`AbstractResolveDebtSlot.freeLegIfEmpty_debt`, and the close / debit kernel rules through
`AbstractResolveDebtLiqClose` and `AbstractResolveDebtLiqDebitDelta`.
-/
namespace Percolator.Verify.AbstractResolveDebtLiqMode0
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt
open AbstractTradeWire1 AbstractTradeWire2 TypedLiqPhases AbstractLiqMode1Base TypedLiqId
open AbstractKernelInvPfl AbstractMarketSumsT2 AbstractOiLeRawBase
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame
open AbstractResolveDebtLegOps AbstractResolveDebtDmp
open AbstractResolveDebtRawDeltaA AbstractResolveDebtRawDelta
open AbstractExactCoreSpecLiquidateMode0 AbstractResolveDebtLiqAdl

/-- `mode0Phase` preserves `MktDebtOk`, `LegWellFormed`, and other markets' sums with zero extra debt. -/
theorem mode0_debt {pid mk : Pubkey} {db : AccountDb} {d m p i : Ptr} (pf : PFrame d m p)
    (hi : i.toNat < 8) {s t : SvmState} (side : UInt8) (raw cur : UInt64) (room : StackRoom s 128)
    {ext : List Leg} {u : Nat}
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hMk : (Leg.read s (legPtrAt p i)).market = mk)
    (hSideEq : (Leg.read s (legPtrAt p i)).side = side)
    (hSide : side = SIDE_LONG ∨ side = SIDE_SHORT)
    (hLe : raw.toNat ≤ (Leg.read s (legPtrAt p i)).rawBasis.toNat)
    (hSettled : (Leg.read s (legPtrAt p i)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read s m) side)
    (h : mode0Phase m p i side raw cur s = .ok () t)
    (ok : MktDebtOk (Market.read s m) (svmPflLegs mk s p ++ ext) u)
    (hWf : ∀ j : UInt64, j.toNat < 8 → LegWellFormed pid db (Leg.read s (legPtrAt p j))) :
    MktDebtOk (Market.read t m) (svmPflLegs mk t p ++ ext) u ∧
    (∀ j : UInt64, j.toNat < 8 → LegWellFormed pid db (Leg.read t (legPtrAt p j))) ∧
    ∀ mk' M', mk' ≠ mk →
      sideRaw SIDE_LONG (svmPflLegs mk' t p) = sideRaw SIDE_LONG (svmPflLegs mk' s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' t p) = sideRaw SIDE_SHORT (svmPflLegs mk' s p) ∧
      unrealLong M' (svmPflLegs mk' t p) = unrealLong M' (svmPflLegs mk' s p) ∧
      unrealShort M' (svmPflLegs mk' t p) = unrealShort M' (svmPflLegs mk' s p) := by
  obtain ⟨mid, v, branch, step, debit, free⟩ := mode0Phase_split pf side raw cur room h
  have hMid : OiLeRawMkt (Market.read mid m) ∧
      (Market.read mid m).kLong = (Market.read s m).kLong ∧
      (Market.read mid m).kShort = (Market.read s m).kShort ∧
      (Market.read mid m).realizedPool = (Market.read s m).realizedPool ∧
      (Market.read mid m).totalPosPnl = (Market.read s m).totalPosPnl ∧
      (Market.read mid m).insFronted = (Market.read s m).insFronted ∧
      (Market.read mid m).resolvedNum = (Market.read s m).resolvedNum ∧
      (Market.read mid m).resolvedDen = (Market.read s m).resolvedDen ∧
      ((Market.read mid m).status = STATUS_ACTIVE → (Market.read mid m).oiLong = (Market.read mid m).oiShort) ∧
      ResolvedOk (Market.read mid m) ∧
      (Market.read mid m).rawBasisLong.toNat =
        (if side = SIDE_LONG then (Market.read s m).rawBasisLong.toNat - raw.toNat
         else (Market.read s m).rawBasisLong.toNat) ∧
      (Market.read mid m).rawBasisShort.toNat =
        (if side = SIDE_SHORT then (Market.read s m).rawBasisShort.toNat - raw.toNat
         else (Market.read s m).rawBasisShort.toNat) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read mid (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
    rcases branch with ⟨hStWd, close⟩ | ⟨-, close⟩
    · have hCl := AbstractResolveDebtLiqClose.closeSingleLegSide_debt pf (side == SIDE_LONG) raw true
        (room.mono (by omega)) close
        ⟨ok.2.2.2.2.1, ok.2.2.2.2.2.1⟩
      have hStMid : (Market.read mid m).status = STATUS_WINDDOWN := hCl.2.2.2.2.2.2.1.trans hStWd
      refine ⟨hCl.1, hCl.2.1, hCl.2.2.1, hCl.2.2.2.1, hCl.2.2.2.2.1, hCl.2.2.2.2.2.1,
        hCl.2.2.2.2.2.2.2.1, hCl.2.2.2.2.2.2.2.2.1,
        fun hA => absurd (hStMid.symm.trans hA) (by decide),
        fun hR => absurd (hStMid.symm.trans hR) (by decide), ?_, ?_, hCl.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · rw [hCl.2.2.2.2.2.2.2.2.2.1]
        rcases hSide with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte]
        · simp only [show (SIDE_SHORT == SIDE_LONG) = false by decide,
            show SIDE_SHORT ≠ SIDE_LONG by decide, Bool.false_eq_true, ↓reduceIte]
      · rw [hCl.2.2.2.2.2.2.2.2.2.2.1]
        rcases hSide with rfl | rfl
        · simp only [beq_self_eq_true, show SIDE_LONG ≠ SIDE_SHORT by decide, ↓reduceIte]
        · simp only [show (SIDE_SHORT == SIDE_LONG) = false by decide, Bool.false_eq_true, ↓reduceIte]
    · exact adlActive_debt pf hi side raw (room.mono (by omega)) hSide close
        ⟨ok.2.2.2.2.1, ok.2.2.2.2.2.1⟩ ok.2.2.2.1 ok.2.2.1
  obtain ⟨hOiM, hKL, hKS, hRP, hTP, hIF, hRN, hRD, hActM, hResM, hRLM, hRSM, hLegsM⟩ := hMid
  have hSvmM : ∀ mk', svmPflLegs mk' mid p = svmPflLegs mk' s p := fun mk' => by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj =>
      hLegsM (UInt64.ofNat j) (by
        have hj8 : j < 8 := List.mem_range.mp hj
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hj8))
  have hSetMid : (Leg.read mid (legPtrAt p i)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read mid m) (Leg.read mid (legPtrAt p i)).side := by
    rw [hLegsM i hi, hSideEq, hSettled]
    unfold Percolator.Core.Kernels.Specs.kSideOf
    rw [hKL, hKS]
  obtain ⟨⟨aV, hMV⟩, hDRL, hDRS, hDUL, hDUS, hDOth, hDWf⟩ :=
    AbstractResolveDebtLiqDebitDelta.debitLegRaw_svmDelta (pid := pid) (mk := mk) (db := db)
    pf hi raw cur (step.room_after (room.mono (by omega)))
    ((hLegsM i hi).symm ▸ hLe) ((hLegsM i hi).symm ▸ hAct)
    ((hLegsM i hi).symm ▸ hMk) (by rw [hLegsM i hi, hSideEq]
                                   exact hSide) hSetMid debit
  obtain ⟨hMF, hOthF, hLegF, hSumsF⟩ := AbstractResolveDebtSlot.freeLegIfEmpty_debt pf hi free
  have hWfV : ∀ j : UInt64, j.toNat < 8 → LegWellFormed pid db (Leg.read v (legPtrAt p j)) :=
    hDWf (fun j hj => (hLegsM j hj).symm ▸ hWf j hj)
  have hOkV : MktDebtOk (Market.read v m) (svmPflLegs mk v p ++ ext) u := by
    have hF : FrontedDebtInv (Market.read v m) (svmPflLegs mk v p ++ ext) u := by
      have hPre := ok.1
      unfold FrontedDebtInv unrealLong unrealShort at hPre ⊢
      rw [hMV]
      dsimp only
      rw [sideUnreal_append, sideUnreal_append, hKL, hKS, hRP, hTP, hIF]
      have hUL' : sideUnreal SIDE_LONG (Market.read s m).kLong.toNat (svmPflLegs mk v p) =
          sideUnreal SIDE_LONG (Market.read s m).kLong.toNat (svmPflLegs mk s p) := by
        simpa only [unrealLong, hKL, hSvmM mk] using hDUL
      have hUS' : sideUnreal SIDE_SHORT (Market.read s m).kShort.toNat (svmPflLegs mk v p) =
          sideUnreal SIDE_SHORT (Market.read s m).kShort.toNat (svmPflLegs mk s p) := by
        simpa only [unrealShort, hKS, hSvmM mk] using hDUS
      rw [hUL', hUS', ← sideUnreal_append, ← sideUnreal_append]
      exact hPre
    have hRLV : (Market.read v m).rawBasisLong.toNat = sideRaw SIDE_LONG (svmPflLegs mk v p ++ ext) := by
      have h1 := ok.2.2.2.2.2.2.1
      simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append] at h1 ⊢
      rw [hLegsM i hi, hSideEq, hSvmM mk] at hDRL
      rw [hMV]
      dsimp only
      rw [hRLM]
      unfold sideRaw PureChainInvariants.sumBy at hDRL
      by_cases hSL : side = SIDE_LONG
      all_goals
        simp only [hSL, ↓reduceIte] at hDRL ⊢
        omega
    have hRSV : (Market.read v m).rawBasisShort.toNat = sideRaw SIDE_SHORT (svmPflLegs mk v p ++ ext) := by
      have h1 := ok.2.2.2.2.2.2.2
      simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append] at h1 ⊢
      rw [hLegsM i hi, hSideEq, hSvmM mk] at hDRS
      rw [hMV]
      dsimp only
      rw [hRSM]
      unfold sideRaw PureChainInvariants.sumBy at hDRS
      by_cases hSS : side = SIDE_SHORT
      all_goals
        simp only [hSS, ↓reduceIte] at hDRS ⊢
        omega
    have hPotM : PotMutex (Market.read mid m) := by
      unfold PotMutex
      rw [hRP, hIF]
      exact ok.2.1
    exact ⟨hF, hMV.symm ▸ hPotM, hMV.symm ▸ hResM, hMV.symm ▸ hActM,
      hMV.symm ▸ hOiM.1, hMV.symm ▸ hOiM.2, hRLV, hRSV⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hMF]
    apply AbstractResolveDebtSlot.mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ hOkV
    · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      exact congrArg (· + _) (hSumsF mk (Market.read v m)).1
    · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      exact congrArg (· + _) (hSumsF mk (Market.read v m)).2.1
    · simp only [unrealLong, sideUnreal_append]
      exact congrArg (· + _) (hSumsF mk (Market.read v m)).2.2.1
    · simp only [unrealShort, sideUnreal_append]
      exact congrArg (· + _) (hSumsF mk (Market.read v m)).2.2.2
  · intro j hj
    by_cases hji : j = i
    · subst j
      rcases hLegF with hEq | ⟨hZ, _, _⟩
      · rw [hEq]
        exact hWfV i hi
      · rw [hZ]
        exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => rfl, fun _ => rfl⟩, fun ha => absurd rfl ha⟩
    · rw [hOthF j hj hji]
      exact hWfV j hj
  · intro mk' M' hNe
    have h1 := hSumsF mk' M'
    have h2 := hDOth mk' M' hNe
    rw [hSvmM mk'] at h2
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

end Percolator.Verify.AbstractResolveDebtLiqMode0

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtLiqMode0."
