import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtTradeRulesD0
import Percolator.Verify.AbstractResolveDebtTradeRulesC
/-! Main module `AbstractResolveDebtTradeRulesD` (Issue #158). -/
namespace Percolator.Verify.AbstractResolveDebtTradeRulesD
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs AbstractTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open AbstractPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtRawDeltaA AbstractResolveDebtRawDelta
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeRulesB AbstractResolveDebtTradeRulesC
open Percolator.Verify.AbstractResolveDebtTradeRulesD0
export Percolator.Verify.AbstractResolveDebtTradeRulesD0 (credit_sat_other debit_sat_other)
theorem mode0_commit_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr}
    {s0 s1 s2 s3 : SvmState} {slotL slotS qty rawAddL rawAddS oiL' oiS' rL' rS' adlL' adlS' cur : UInt64}
    (qf : QuadFrame d m pL pS) (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (room0 : StackRoom s0 80)
    (hActM : (Market.read s0 m).status = STATUS_ACTIVE)
    (hOiL : oiL' = (Market.read s0 m).oiLong + qty) (hOiS : oiS' = (Market.read s0 m).oiShort + qty)
    (hRL : rL'.toNat = (Market.read s0 m).rawBasisLong.toNat + rawAddL.toNat)
    (hRS : rS'.toNat = (Market.read s0 m).rawBasisShort.toNat + rawAddS.toNat)
    (hLeL : oiL'.toNat ≤ rL'.toNat) (hLeS : oiS'.toNat ≤ rS'.toNat)
    (hPosL : 0 < rawAddL.toNat) (hPosS : 0 < rawAddS.toNat)
    (hActL : (Leg.read s0 (legPtrAt pL slotL)).active ≠ 0)
    (hMkL : (Leg.read s0 (legPtrAt pL slotL)).market = mk)
    (hSideL : (Leg.read s0 (legPtrAt pL slotL)).side = SIDE_FLAT ∨
      (Leg.read s0 (legPtrAt pL slotL)).side = SIDE_LONG)
    (hSetL : (Leg.read s0 (legPtrAt pL slotL)).side = SIDE_LONG →
      (Leg.read s0 (legPtrAt pL slotL)).entryK = Percolator.Core.Kernels.Specs.kSideOf (Market.read s0 m) SIDE_LONG)
    (hActS : (Leg.read s0 (legPtrAt pS slotS)).active ≠ 0)
    (hMkS : (Leg.read s0 (legPtrAt pS slotS)).market = mk)
    (hSideS : (Leg.read s0 (legPtrAt pS slotS)).side = SIDE_FLAT ∨
      (Leg.read s0 (legPtrAt pS slotS)).side = SIDE_SHORT)
    (hSetS : (Leg.read s0 (legPtrAt pS slotS)).side = SIDE_SHORT →
      (Leg.read s0 (legPtrAt pS slotS)).entryK = Percolator.Core.Kernels.Specs.kSideOf (Market.read s0 m) SIDE_SHORT)
    (hM1 : Market.read s1 m = { Market.read s0 m with
      oiLong := oiL', oiShort := oiS', rawBasisLong := rL',
      rawBasisShort := rS', adlLong := adlL', adlShort := adlS' })
    (hSp1 : s1.stackSp = s0.stackSp)
    (hL01 : ∀ j : UInt64, j.toNat < 8 → Leg.read s1 (legPtrAt pL j) = Leg.read s0 (legPtrAt pL j))
    (hS01 : ∀ j : UInt64, j.toNat < 8 → Leg.read s1 (legPtrAt pS j) = Leg.read s0 (legPtrAt pS j))
    (hCrL : creditLegRaw m pL slotL SIDE_LONG rawAddL cur s1 = .ok () s2)
    (hCrS : creditLegRaw m pS slotS SIDE_SHORT rawAddS cur s2 = .ok () s3) :
    StackStep s0 s3 80 ∧ TradeDebtStep pid c mk m pL pS s0 s3 := by
  have hRoom1 : StackRoom s1 40 := ⟨by
      have := room0.1
      rw [hSp1]
      omega,
    by
      have := room0.2
      rw [hSp1]
      omega⟩
  have hkL01 : (Market.read s1 m).kLong = (Market.read s0 m).kLong := by rw [hM1]
  have hkS01 : (Market.read s1 m).kShort = (Market.read s0 m).kShort := by rw [hM1]
  have hL1 : Leg.read s1 (legPtrAt pL slotL) = Leg.read s0 (legPtrAt pL slotL) := hL01 slotL hiL
  have hSetL1 : (Leg.read s1 (legPtrAt pL slotL)).side = SIDE_LONG →
      (Leg.read s1 (legPtrAt pL slotL)).entryK =
        Percolator.Core.Kernels.Specs.kSideOf (Market.read s1 m) SIDE_LONG := by
    rw [hL1, hM1]
    exact hSetL
  obtain ⟨st12, hSatL12, hSatS12, hLegsS12, hOthL12, hOthS12, hS12⟩ :=
    credit_sat_other (mk := mk) qf hiL hRoom1 (hL1 ▸ hActL) (hL1 ▸ hMkL) (hL1 ▸ hSideL) hSetL1 hCrL
  have hRoom2 : StackRoom s2 40 := ⟨by
      have := room0.1
      have := st12.1
      rw [hSp1] at this
      omega,
    by
      have := room0.2
      have := st12.2
      rw [hSp1] at this
      omega⟩
  have hS2 : Leg.read s2 (legPtrAt pS slotS) = Leg.read s0 (legPtrAt pS slotS) :=
    (hS12 slotS hiS).trans (hS01 slotS hiS)
  obtain ⟨a12, hM12⟩ := (creditLegRaw_debt qf.pfL hiL SIDE_LONG rawAddL cur hRoom1 hCrL).1
  have hSetS2 : (Leg.read s2 (legPtrAt pS slotS)).side = SIDE_SHORT →
      (Leg.read s2 (legPtrAt pS slotS)).entryK =
        Percolator.Core.Kernels.Specs.kSideOf (Market.read s2 m) SIDE_SHORT := by
    rw [hS2, hM12, hM1]
    exact hSetS
  obtain ⟨st23, hSatS23, hSatL23, hLegsL23, hOthS23, hOthL23, hL23⟩ :=
    credit_sat_other (mk := mk) qf.swap hiS hRoom2 (hS2 ▸ hActS) (hS2 ▸ hMkS) (hS2 ▸ hSideS) hSetS2 hCrS
  obtain ⟨a23, hM23⟩ := (creditLegRaw_debt qf.pfS hiS SIDE_SHORT rawAddS cur hRoom2 hCrS).1
  have hSt03 : StackStep s0 s3 80 :=
    ⟨by
      have := st12.1
      have := st23.1
      rw [hSp1] at *
      omega,
    by
      have := st12.2
      have := st23.2
      rw [hSp1] at *
      omega⟩
  have hSatL01 : svmPflSat mk (Market.read s1 m) s1 pL = svmPflSat mk (Market.read s0 m) s0 pL := by
    rw [svmPflSat_eq_of_k hkL01 hkS01]
    unfold svmPflSat
    exact congrArg List.sum (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      simp only [hL01 (UInt64.ofNat j) (ofNat_lt8d hj8)])
  have hSatS01 : svmPflSat mk (Market.read s1 m) s1 pS = svmPflSat mk (Market.read s0 m) s0 pS := by
    rw [svmPflSat_eq_of_k hkL01 hkS01]
    unfold svmPflSat
    exact congrArg List.sum (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      simp only [hS01 (UInt64.ofNat j) (ofNat_lt8d hj8)])
  have hLegsL01 : svmPflLegs mk s1 pL = svmPflLegs mk s0 pL := by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      exact hL01 (UInt64.ofNat j) (ofNat_lt8d hj8))
  have hLegsS01 : svmPflLegs mk s1 pS = svmPflLegs mk s0 pS := by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      exact hS01 (UInt64.ofNat j) (ofNat_lt8d hj8))
  have hkL03 : (Market.read s3 m).kLong = (Market.read s0 m).kLong := by rw [hM23, hM12, hM1]
  have hkS03 : (Market.read s3 m).kShort = (Market.read s0 m).kShort := by rw [hM23, hM12, hM1]
  refine ⟨hSt03, ⟨hSt03.2, fun ext u hSt => ⟨hkL03, hkS03, by omega, ?_,
    (otherMktEq_of_legs hL01).trans (hOthL12.trans hOthL23),
    (otherMktEq_of_legs hS01).trans (hOthS12.trans hOthS23)⟩⟩⟩
  rw [show svmPflSat mk (Market.read s3 m) s3 pL + svmPflSat mk (Market.read s3 m) s3 pS =
      svmPflSat mk (Market.read s0 m) s0 pL + svmPflSat mk (Market.read s0 m) s0 pS by omega,
    Nat.sub_self, Nat.add_zero]
  have hFlatL : (Leg.read s1 (legPtrAt pL slotL)).side = SIDE_FLAT →
      (Leg.read s1 (legPtrAt pL slotL)).rawBasis = 0 := by
    rw [hL1]
    exact (hSt.2.1 slotL hiL).2.1.mp
  have hFlatS : (Leg.read s2 (legPtrAt pS slotS)).side = SIDE_FLAT →
      (Leg.read s2 (legPtrAt pS slotS)).rawBasis = 0 := by
    rw [hS2]
    exact (hSt.2.2 slotS hiS).2.1.mp
  have hDL := creditLegRaw_svmDelta (pid := pid) (mk := mk) (db := c) qf.pfL hiL SIDE_LONG rawAddL cur hRoom1
    hPosL (hL1 ▸ hActL) (hL1 ▸ hMkL) (Or.inl rfl) (hL1 ▸ hSideL) hFlatL hSetL1 hCrL
  have hDS := creditLegRaw_svmDelta (pid := pid) (mk := mk) (db := c) qf.pfS hiS SIDE_SHORT rawAddS cur hRoom2
    hPosS (hS2 ▸ hActS) (hS2 ▸ hMkS) (Or.inr rfl) (hS2 ▸ hSideS) hFlatS hSetS2 hCrS
  have hWfL2 : ∀ j : UInt64, j.toNat < 8 → LegWellFormed pid c (Leg.read s2 (legPtrAt pL j)) :=
    hDL.2.2.2.2.2.2.2.2.2.2 fun j hj => hL01 j hj ▸ hSt.2.1 j hj
  have hWfS2 : ∀ j : UInt64, j.toNat < 8 → LegWellFormed pid c (Leg.read s2 (legPtrAt pS j)) :=
    fun j hj => (hS12 j hj).trans (hS01 j hj) ▸ hSt.2.2 j hj
  refine ⟨?_, fun j hj => hL23 j hj ▸ hWfL2 j hj, hDS.2.2.2.2.2.2.2.2.2.2 hWfS2⟩
  obtain ⟨hF, hPm, hRes, hActEq, _, _, hRawL0, hRawS0⟩ := hSt.1
  have hUL : unrealLong (Market.read s3 m) (svmPflLegs mk s3 pL ++ svmPflLegs mk s3 pS ++ ext) =
      unrealLong (Market.read s0 m) (svmPflLegs mk s0 pL ++ svmPflLegs mk s0 pS ++ ext) := by
    simp only [unrealLong, sideUnreal_append, hkL03]
    rw [hLegsL23]
    have h1 := hDL.2.2.2.2.2.2.2.1
    have h2 := hDS.2.2.2.2.2.2.2.1
    unfold unrealLong at h1 h2
    rw [hM12, hM1] at h2
    rw [hM1] at h1
    rw [h1, h2, hLegsL01, hLegsS12, hLegsS01]
  have hUS : unrealShort (Market.read s3 m) (svmPflLegs mk s3 pL ++ svmPflLegs mk s3 pS ++ ext) =
      unrealShort (Market.read s0 m) (svmPflLegs mk s0 pL ++ svmPflLegs mk s0 pS ++ ext) := by
    simp only [unrealShort, sideUnreal_append, hkS03]
    rw [hLegsL23]
    have h1 := hDL.2.2.2.2.2.2.2.2.1
    have h2 := hDS.2.2.2.2.2.2.2.2.1
    unfold unrealShort at h1 h2
    rw [hM12, hM1] at h2
    rw [hM1] at h1
    rw [h1, h2, hLegsL01, hLegsS12, hLegsS01]
  have hSRL : sideRaw SIDE_LONG (svmPflLegs mk s3 pL ++ svmPflLegs mk s3 pS ++ ext) =
      sideRaw SIDE_LONG (svmPflLegs mk s0 pL ++ svmPflLegs mk s0 pS ++ ext) + rawAddL.toNat := by
    have h1 := hDL.2.2.2.2.2.1
    have h2 := hDS.2.2.2.2.2.1
    simp only [↓reduceIte, show SIDE_SHORT ≠ SIDE_LONG by decide, Nat.add_zero] at h1 h2
    rw [hLegsL01] at h1
    rw [hLegsS12, hLegsS01] at h2
    have hApp : ∀ a b e : List Leg, sideRaw SIDE_LONG (a ++ b ++ e) =
        sideRaw SIDE_LONG a + sideRaw SIDE_LONG b + sideRaw SIDE_LONG e := fun a b e => by
      simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
    rw [hApp, hApp, hLegsL23, h1, h2]
    omega
  have hSRS : sideRaw SIDE_SHORT (svmPflLegs mk s3 pL ++ svmPflLegs mk s3 pS ++ ext) =
      sideRaw SIDE_SHORT (svmPflLegs mk s0 pL ++ svmPflLegs mk s0 pS ++ ext) + rawAddS.toNat := by
    have h1 := hDL.2.2.2.2.2.2.1
    have h2 := hDS.2.2.2.2.2.2.1
    simp only [↓reduceIte, show SIDE_LONG ≠ SIDE_SHORT by decide, Nat.add_zero] at h1 h2
    rw [hLegsL01] at h1
    rw [hLegsS12, hLegsS01] at h2
    have hApp : ∀ a b e : List Leg, sideRaw SIDE_SHORT (a ++ b ++ e) =
        sideRaw SIDE_SHORT a + sideRaw SIDE_SHORT b + sideRaw SIDE_SHORT e := fun a b e => by
      simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
    rw [hApp, hApp, hLegsL23, h1, h2]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold FrontedDebtInv at hF ⊢
    rw [hUL, hUS, hM23, hM12, hM1]
    exact hF
  · unfold PotMutex at hPm ⊢
    rw [hM23, hM12, hM1]
    exact hPm
  · intro hr
    rw [hM23, hM12, hM1] at hr
    exact absurd (hActM.symm.trans hr) (by decide)
  · intro _
    rw [hM23, hM12, hM1]
    dsimp only
    rw [hOiL, hOiS, hActEq hActM]
  · rw [hM23, hM12, hM1]
    exact hLeL
  · rw [hM23, hM12, hM1]
    exact hLeS
  · rw [hM23, hM12, hM1]
    dsimp only
    rw [hRL, hRawL0, hSRL]
  · rw [hM23, hM12, hM1]
    dsimp only
    rw [hRS, hRawS0, hSRS]

#print axioms credit_sat_other
#print axioms debit_sat_other
#print axioms mode0_commit_debt

end Percolator.Verify.AbstractResolveDebtTradeRulesD

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtTradeRulesD."
