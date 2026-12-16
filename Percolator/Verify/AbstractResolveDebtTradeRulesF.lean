import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtTradeRulesE

/-!
# Hand-Off Commit `TradeDebtStep` Rule for `tradeCore` Modes 2 & 3 (Issue #158)
-/

namespace Percolator.Verify.AbstractResolveDebtTradeRulesF

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs AbstractTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open AbstractPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtRawDeltaA AbstractResolveDebtRawDelta
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeRulesB
open AbstractResolveDebtTradeRulesC AbstractResolveDebtTradeRulesD AbstractResolveDebtTradeRulesE

private theorem ofNat_lt8f {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
  rw [UInt64.toNat_ofNat_of_lt' (by
    change j < 2 ^ 64
    omega)]
  exact hj

/-- Preservation of `MktDebtFieldsEq` and all 8 legs of both portfolios. -/
def MktLegsPres (m pL pS : Ptr) (s t : SvmState) : Prop :=
  MktDebtFieldsEq (Market.read s m) (Market.read t m) ∧
  (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
  (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j))

theorem MktLegsPres.refl (m pL pS : Ptr) (s : SvmState) : MktLegsPres m pL pS s s :=
  ⟨mktDebtFieldsEq_refl _, fun _ _ => rfl, fun _ _ => rfl⟩

theorem MktLegsPres.trans {m pL pS : Ptr} {s t u : SvmState}
    (a : MktLegsPres m pL pS s t) (b : MktLegsPres m pL pS t u) : MktLegsPres m pL pS s u :=
  ⟨⟨a.1.1.trans b.1.1, b.1.2.1.trans a.1.2.1, b.1.2.2.1.trans a.1.2.2.1,
    b.1.2.2.2.1.trans a.1.2.2.2.1, b.1.2.2.2.2.1.trans a.1.2.2.2.2.1,
    b.1.2.2.2.2.2.1.trans a.1.2.2.2.2.2.1, b.1.2.2.2.2.2.2.trans a.1.2.2.2.2.2.2⟩,
   fun j hj => (b.2.1 j hj).trans (a.2.1 j hj), fun j hj => (b.2.2 j hj).trans (a.2.2 j hj)⟩

theorem MktLegsPres.swap {m pL pS : Ptr} {s t : SvmState} (a : MktLegsPres m pL pS s t) :
    MktLegsPres m pS pL s t := ⟨a.1, a.2.2, a.2.1⟩

theorem handoff_commit_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr}
    {s0 s1 s2 s3 : SvmState} {slotSell slotBuy rawXfer cur : UInt64} {targetSide : UInt8} {kMid : Nat}
    (qf : QuadFrame d m pL pS) (hiSell : slotSell.toNat < 8) (hiBuy : slotBuy.toNat < 8)
    (room0 : StackRoom s0 (40 + kMid + 40))
    (hTS : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT)
    (hPos : 0 < rawXfer.toNat)
    (hLeSell : rawXfer.toNat ≤ (Leg.read s0 (legPtrAt pL slotSell)).rawBasis.toNat)
    (hActSell : (Leg.read s0 (legPtrAt pL slotSell)).active ≠ 0)
    (hMkSell : (Leg.read s0 (legPtrAt pL slotSell)).market = mk)
    (hSideSell : (Leg.read s0 (legPtrAt pL slotSell)).side = targetSide)
    (hSetSell : (Leg.read s0 (legPtrAt pL slotSell)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read s0 m) targetSide)
    (hActBuy : (Leg.read s0 (legPtrAt pS slotBuy)).active ≠ 0)
    (hMkBuy : (Leg.read s0 (legPtrAt pS slotBuy)).market = mk)
    (hSideBuy : (Leg.read s0 (legPtrAt pS slotBuy)).side = SIDE_FLAT ∨
      (Leg.read s0 (legPtrAt pS slotBuy)).side = targetSide)
    (hSetBuy : (Leg.read s0 (legPtrAt pS slotBuy)).side = targetSide →
      (Leg.read s0 (legPtrAt pS slotBuy)).entryK =
        Percolator.Core.Kernels.Specs.kSideOf (Market.read s0 m) targetSide)
    (hDb : debitLegRaw m pL slotSell rawXfer cur s0 = .ok () s1)
    (hMidSt : StackStep s1 s2 kMid) (hMid : MktLegsPres m pL pS s1 s2)
    (hCr : creditLegRaw m pS slotBuy targetSide rawXfer cur s2 = .ok () s3) :
    StackStep s0 s3 (40 + kMid + 40) ∧ TradeDebtStep pid c mk m pL pS s0 s3 := by
  have hRoom0 : StackRoom s0 40 := ⟨by
      have := room0.1
      omega,
    room0.2⟩
  obtain ⟨st01, hSatL01, hSatS01, hLegsS01, hOthL01, hOthS01, hS01⟩ :=
    debit_sat_other (mk := mk) qf hiSell hRoom0 hLeSell hActSell hMkSell (hSideSell.symm ▸ hSetSell) hDb
  obtain ⟨a01, hM01⟩ := (debitLegRaw_debt qf.pfL hiSell rawXfer cur hRoom0 hLeSell hDb).1
  have hRoom2 : StackRoom s2 40 := ⟨by
      have := room0.1
      have := st01.1
      have := hMidSt.1
      omega,
    by
      have := room0.2
      have := st01.2
      have := hMidSt.2
      omega⟩
  have hS2 : Leg.read s2 (legPtrAt pS slotBuy) = Leg.read s0 (legPtrAt pS slotBuy) :=
    (hMid.2.2 slotBuy hiBuy).trans (hS01 slotBuy hiBuy)
  have hkL02 : (Market.read s2 m).kLong = (Market.read s0 m).kLong := by
    rw [hMid.1.1.2.2.2.1, hM01]
  have hkS02 : (Market.read s2 m).kShort = (Market.read s0 m).kShort := by
    rw [hMid.1.1.2.2.2.2.1, hM01]
  have hKs02 : Percolator.Core.Kernels.Specs.kSideOf (Market.read s2 m) targetSide =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read s0 m) targetSide := by
    unfold Percolator.Core.Kernels.Specs.kSideOf
    split
    · exact hkL02
    · exact hkS02
  have hSetBuy2 : (Leg.read s2 (legPtrAt pS slotBuy)).side = targetSide →
      (Leg.read s2 (legPtrAt pS slotBuy)).entryK =
        Percolator.Core.Kernels.Specs.kSideOf (Market.read s2 m) targetSide := by
    rw [hS2, hKs02]
    exact hSetBuy
  obtain ⟨st23, hSatS23, hSatL23, hLegsL23, hOthS23, hOthL23, hL23⟩ :=
    credit_sat_other (mk := mk) qf.swap hiBuy hRoom2 (hS2 ▸ hActBuy) (hS2 ▸ hMkBuy) (hS2 ▸ hSideBuy) hSetBuy2 hCr
  obtain ⟨a23, hM23⟩ := (creditLegRaw_debt qf.pfS hiBuy targetSide rawXfer cur hRoom2 hCr).1
  have hSt03 : StackStep s0 s3 (40 + kMid + 40) :=
    ⟨by
      have := st01.1
      have := hMidSt.1
      have := st23.1
      omega,
    by
      have := st01.2
      have := hMidSt.2
      have := st23.2
      omega⟩
  have hSatL12 : svmPflSat mk (Market.read s2 m) s2 pL = svmPflSat mk (Market.read s1 m) s1 pL := by
    rw [svmPflSat_eq_of_k hMid.1.1.2.2.2.1 hMid.1.1.2.2.2.2.1]
    unfold svmPflSat
    exact congrArg List.sum (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      simp only [hMid.2.1 (UInt64.ofNat j) (ofNat_lt8f hj8)])
  have hSatS12 : svmPflSat mk (Market.read s2 m) s2 pS = svmPflSat mk (Market.read s1 m) s1 pS := by
    rw [svmPflSat_eq_of_k hMid.1.1.2.2.2.1 hMid.1.1.2.2.2.2.1]
    unfold svmPflSat
    exact congrArg List.sum (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      simp only [hMid.2.2 (UInt64.ofNat j) (ofNat_lt8f hj8)])
  have hLegsL12 : svmPflLegs mk s2 pL = svmPflLegs mk s1 pL := by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      exact hMid.2.1 (UInt64.ofNat j) (ofNat_lt8f hj8))
  have hLegsS12 : svmPflLegs mk s2 pS = svmPflLegs mk s1 pS := by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      exact hMid.2.2 (UInt64.ofNat j) (ofNat_lt8f hj8))
  have hkL03 : (Market.read s3 m).kLong = (Market.read s0 m).kLong := by rw [hM23, hkL02]
  have hkS03 : (Market.read s3 m).kShort = (Market.read s0 m).kShort := by rw [hM23, hkS02]
  refine ⟨hSt03, ⟨hSt03.2, fun ext u hSt => ⟨hkL03, hkS03, by omega, ?_,
    hOthL01.trans ((otherMktEq_of_legs hMid.2.1).trans hOthL23),
    hOthS01.trans ((otherMktEq_of_legs hMid.2.2).trans hOthS23)⟩⟩⟩
  rw [show svmPflSat mk (Market.read s3 m) s3 pL + svmPflSat mk (Market.read s3 m) s3 pS =
      svmPflSat mk (Market.read s0 m) s0 pL + svmPflSat mk (Market.read s0 m) s0 pS by omega,
    Nat.sub_self, Nat.add_zero]
  have hDL := debitLegRaw_svmDelta (pid := pid) (mk := mk) (db := c) qf.pfL hiSell rawXfer cur hRoom0
    hLeSell hActSell hMkSell (hSideSell.symm ▸ hTS) (hSideSell.symm ▸ hSetSell) hDb
  have hFlatBuy : (Leg.read s2 (legPtrAt pS slotBuy)).side = SIDE_FLAT →
      (Leg.read s2 (legPtrAt pS slotBuy)).rawBasis = 0 := by
    rw [hS2]
    exact (hSt.2.2 slotBuy hiBuy).2.1.mp
  have hDS := creditLegRaw_svmDelta (pid := pid) (mk := mk) (db := c) qf.pfS hiBuy targetSide rawXfer cur hRoom2
    hPos (hS2 ▸ hActBuy) (hS2 ▸ hMkBuy) hTS (hS2 ▸ hSideBuy) hFlatBuy hSetBuy2 hCr
  have hWfL2 : ∀ j : UInt64, j.toNat < 8 → LegWellFormed pid c (Leg.read s2 (legPtrAt pL j)) :=
    fun j hj => hMid.2.1 j hj ▸ hDL.2.2.2.2.2.2 hSt.2.1 j hj
  have hWfS2 : ∀ j : UInt64, j.toNat < 8 → LegWellFormed pid c (Leg.read s2 (legPtrAt pS j)) :=
    fun j hj => (hMid.2.2 j hj).trans (hS01 j hj) ▸ hSt.2.2 j hj
  refine ⟨?_, fun j hj => hL23 j hj ▸ hWfL2 j hj, hDS.2.2.2.2.2.2.2.2.2.2 hWfS2⟩
  obtain ⟨⟨_, _, _, _, _, hoL, hoS, hrL, hrS⟩, hRp, hIf, hPp, hStM, hRn, hRd⟩ := hMid.1
  have hM3Fields : MktDebtFieldsEq (Market.read s0 m) (Market.read s3 m) := by
    rw [hM23]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only
    · rw [hMid.1.1.1, hM01]
    · rw [hMid.1.1.2.1, hM01]
    · rw [hMid.1.1.2.2.1, hM01]
    · rw [hkL02]
    · rw [hkS02]
    · rw [hoL, hM01]
    · rw [hoS, hM01]
    · rw [hrL, hM01]
    · rw [hrS, hM01]
    · rw [hRp, hM01]
    · rw [hIf, hM01]
    · rw [hPp, hM01]
    · rw [hStM, hM01]
    · rw [hRn, hM01]
    · rw [hRd, hM01]
  have hApp : ∀ sd (a b e : List Leg), sideRaw sd (a ++ b ++ e) =
      sideRaw sd a + sideRaw sd b + sideRaw sd e := fun sd a b e => by
    simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
  have hSRL : sideRaw SIDE_LONG (svmPflLegs mk s3 pL ++ svmPflLegs mk s3 pS ++ ext) =
      sideRaw SIDE_LONG (svmPflLegs mk s0 pL ++ svmPflLegs mk s0 pS ++ ext) := by
    have h1 := hDL.2.1
    have h2 := hDS.2.2.2.2.2.1
    rw [hSideSell] at h1
    rw [hLegsS12, hLegsS01] at h2
    rw [hApp, hApp, hLegsL23, hLegsL12, h2]
    omega
  have hSRS : sideRaw SIDE_SHORT (svmPflLegs mk s3 pL ++ svmPflLegs mk s3 pS ++ ext) =
      sideRaw SIDE_SHORT (svmPflLegs mk s0 pL ++ svmPflLegs mk s0 pS ++ ext) := by
    have h1 := hDL.2.2.1
    have h2 := hDS.2.2.2.2.2.2.1
    rw [hSideSell] at h1
    rw [hLegsS12, hLegsS01] at h2
    rw [hApp, hApp, hLegsL23, hLegsL12, h2]
    omega
  have hUL : unrealLong (Market.read s3 m) (svmPflLegs mk s3 pL ++ svmPflLegs mk s3 pS ++ ext) =
      unrealLong (Market.read s0 m) (svmPflLegs mk s0 pL ++ svmPflLegs mk s0 pS ++ ext) := by
    simp only [unrealLong, sideUnreal_append, hkL03]
    rw [hLegsL23, hLegsL12]
    have h1 := hDL.2.2.2.1
    have h2 := hDS.2.2.2.2.2.2.2.1
    unfold unrealLong at h1 h2
    rw [hkL02] at h2
    rw [h1, h2, hLegsS12, hLegsS01]
  have hUS : unrealShort (Market.read s3 m) (svmPflLegs mk s3 pL ++ svmPflLegs mk s3 pS ++ ext) =
      unrealShort (Market.read s0 m) (svmPflLegs mk s0 pL ++ svmPflLegs mk s0 pS ++ ext) := by
    simp only [unrealShort, sideUnreal_append, hkS03]
    rw [hLegsL23, hLegsL12]
    have h1 := hDL.2.2.2.2.1
    have h2 := hDS.2.2.2.2.2.2.2.2.1
    unfold unrealShort at h1 h2
    rw [hkS02] at h2
    rw [h1, h2, hLegsS12, hLegsS01]
  obtain ⟨hF, hPm, hRes, hActEq, hOL0, hOS0, hRL0, hRS0⟩ := hSt.1
  obtain ⟨⟨_, _, _, _, _, hoL3, hoS3, hrL3, hrS3⟩, hRp3, hIf3, hPp3, hSt3, hRn3, hRd3⟩ := hM3Fields
  refine ⟨?_, ?_, ?_, ?_, hoL3 ▸ hrL3 ▸ hOL0, hoS3 ▸ hrS3 ▸ hOS0, hrL3 ▸ hSRL.symm ▸ hRL0, hrS3 ▸ hSRS.symm ▸ hRS0⟩
  · unfold FrontedDebtInv at hF ⊢
    rw [hUL, hUS, hIf3, hPp3, hRp3]
    exact hF
  · unfold PotMutex at hPm ⊢
    rw [hRp3, hIf3]
    exact hPm
  · intro hr
    have r0 := hRes (hSt3 ▸ hr)
    exact ⟨hRn3 ▸ hRd3 ▸ r0.1, hIf3 ▸ r0.2.1, hrL3 ▸ r0.2.2.1, hrS3 ▸ r0.2.2.2⟩
  · intro ha
    rw [hoL3, hoS3]
    exact hActEq (hSt3 ▸ ha)

#print axioms handoff_commit_debt

end Percolator.Verify.AbstractResolveDebtTradeRulesF

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtTradeRulesF."
