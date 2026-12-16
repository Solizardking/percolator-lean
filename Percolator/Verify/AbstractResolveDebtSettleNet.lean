import Percolator.Verify.AbstractResolveDebtBase
import Percolator.Verify.AbstractExactCoreSpecSettleFrame
import LeanSVM.Verify.Hygiene
/-!
# `FrontedDebtInv` through `settleAndRefreshLeg`, as pure algebra over the exact model (Issues #158, #171)

No compiled kernel is run here: the only kernel-level input is the net-pool equation
`poolNet (settleQ q cs).mkt - poolNet q.mkt = settleNet q` exported by the exact spec.
-/
namespace Percolator.Verify.AbstractResolveDebtSettleNet
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt AbstractResolveDebtBase
open AbstractExactCoreSpecSettleModel AbstractExactCoreSpecSettle AbstractExactCoreSpecSettleFrame

/-- The firewall shortfall is the loss left after `posPnl`, free capital, and the leg's `lockedMm`. -/
theorem fwShortfall_toNat (q : Quad) (pp loss : UInt64) :
    (fwShortfall q pp loss).toNat = loss.toNat - pp.toNat - q.hdr.capital.toNat - q.leg.lockedMm.toNat := by
  have hb : (fwBurn pp loss).toNat = min loss.toNat pp.toNat := minU_toNat _ _
  have h1 : (loss - fwBurn pp loss).toNat = loss.toNat - (fwBurn pp loss).toNat := toNat_sub_eq (by omega)
  have hf : (fwFree q pp loss).toNat = min (loss - fwBurn pp loss).toNat q.hdr.capital.toNat := minU_toNat _ _
  have h2 : (loss - fwBurn pp loss - fwFree q pp loss).toNat =
      (loss - fwBurn pp loss).toNat - (fwFree q pp loss).toNat := toNat_sub_eq (by omega)
  have hl : (fwLock q pp loss).toNat =
      min (loss - fwBurn pp loss - fwFree q pp loss).toNat q.leg.lockedMm.toNat := minU_toNat _ _
  have h3 : (fwShortfall q pp loss).toNat =
      (loss - fwBurn pp loss - fwFree q pp loss).toNat - (fwLock q pp loss).toNat := toNat_sub_eq (by omega)
  omega

/-- On a losing open leg the compiled loss is the closed-form `legLossNat`. -/
theorem lossOf_toNat (q : Quad) (hc : (q.leg.side != SIDE_FLAT && decide (q.leg.rawBasis > 0)) = true)
    (hl : q.leg.entryK > Specs.kSideOf q.mkt q.leg.side) :
    (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side)).toNat = legLossNat q.mkt q.leg := by
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
  have hlt := UInt64.lt_iff_toNat_lt.mp hl
  have hk := kSideOf_toNat q.mkt q.leg.side
  have hsub : (q.leg.entryK - Specs.kSideOf q.mkt q.leg.side).toNat =
      q.leg.entryK.toNat - (Specs.kSideOf q.mkt q.leg.side).toNat := toNat_sub_eq (Nat.le_of_lt hlt)
  have hraw : q.leg.rawBasis ≠ 0 := fun e => by
    have := u64_pos_iff.mp hc.2
    rw [e] at this
    exact absurd this (by decide)
  unfold lossOf legLossNat
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide)), hsub, hk,
    ite_eq_right (fun h => h.elim hc.1 (fun h => h.elim hraw (fun h => by omega)))]
  rfl

/-- The waterfall splits the charged loss into burn, collected capital, and shortfall. -/
theorem fw_split (q : Quad) (pp loss : UInt64) :
    loss.toNat = (fwBurn pp loss).toNat + (fwFree q pp loss + fwLock q pp loss).toNat +
      (fwShortfall q pp loss).toNat := by
  have hb : (fwBurn pp loss).toNat = min loss.toNat pp.toNat := minU_toNat _ _
  have h1 : (loss - fwBurn pp loss).toNat = loss.toNat - (fwBurn pp loss).toNat := toNat_sub_eq (by omega)
  have hf : (fwFree q pp loss).toNat = min (loss - fwBurn pp loss).toNat q.hdr.capital.toNat := minU_toNat _ _
  have h2 : (loss - fwBurn pp loss - fwFree q pp loss).toNat =
      (loss - fwBurn pp loss).toNat - (fwFree q pp loss).toNat := toNat_sub_eq (by omega)
  have hl : (fwLock q pp loss).toNat =
      min (loss - fwBurn pp loss - fwFree q pp loss).toNat q.leg.lockedMm.toNat := minU_toNat _ _
  have h3 : (fwShortfall q pp loss).toNat =
      (loss - fwBurn pp loss - fwFree q pp loss).toNat - (fwLock q pp loss).toNat := toNat_sub_eq (by omega)
  have hlt := loss.toNat_lt
  have h4 : (fwFree q pp loss + fwLock q pp loss).toNat = (fwFree q pp loss).toNat + (fwLock q pp loss).toNat :=
    toNat_add_eq (by omega)
  omega

/-- A losing open leg's unrealized exposure is covered by the charged loss plus saturation excess. -/
theorem lossOf_cover (q : Quad) (hc : (q.leg.side != SIDE_FLAT && decide (q.leg.rawBasis > 0)) = true)
    (hl : q.leg.entryK > Specs.kSideOf q.mkt q.leg.side)
    (side : q.leg.side = SIDE_LONG ∨ q.leg.side = SIDE_SHORT) :
    unrealLong q.mkt [q.leg] + unrealShort q.mkt [q.leg] ≤
      (((lossOf q.leg (Specs.kSideOf q.mkt q.leg.side)).toNat : Int) + refreshSatExcess q.mkt q.leg) * D := by
  have hlt := UInt64.lt_iff_toNat_lt.mp hl
  have hk := kSideOf_toNat q.mkt q.leg.side
  have hc' := hc
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc'
  have hraw : q.leg.rawBasis ≠ 0 := fun e => by
    have := u64_pos_iff.mp hc'.2
    rw [e] at this
    exact absurd this (by decide)
  have hleg : legLossNat q.mkt q.leg = min (UInt64.size - 1) (TypedAdlSafety.ceilDivN
      (q.leg.rawBasis.toNat * (q.leg.entryK.toNat - TypedChainComposition.kSideOf q.mkt q.leg.side)) D) := by
    unfold legLossNat
    rw [ite_eq_right (fun h => h.elim hc'.1 (fun h => h.elim hraw (fun h => by omega)))]
  have hex : refreshSatExcess q.mkt q.leg = TypedAdlSafety.ceilDivN
      (q.leg.rawBasis.toNat * (q.leg.entryK.toNat - TypedChainComposition.kSideOf q.mkt q.leg.side)) D -
      min (UInt64.size - 1) (TypedAdlSafety.ceilDivN
        (q.leg.rawBasis.toNat * (q.leg.entryK.toNat - TypedChainComposition.kSideOf q.mkt q.leg.side)) D) := by
    unfold refreshSatExcess
    rw [ite_eq_right (fun h => h.elim hc'.1 hraw)]
    rfl
  have hcov := TypedAdlSafety.le_ceilDivN_mul
    (x := q.leg.rawBasis.toNat * (q.leg.entryK.toNat - TypedChainComposition.kSideOf q.mkt q.leg.side))
    (d := D) (by decide)
  rw [singleton_unreal side, lossOf_toNat q hc hl, hleg, hex]
  generalize TypedAdlSafety.ceilDivN
    (q.leg.rawBasis.toNat * (q.leg.entryK.toNat - TypedChainComposition.kSideOf q.mkt q.leg.side)) D = cd at hcov ⊢
  have h1 : (q.leg.rawBasis.toNat : Int) * ((q.leg.entryK.toNat : Int) -
      TypedChainComposition.kSideOf q.mkt q.leg.side) =
      ((q.leg.rawBasis.toNat * (q.leg.entryK.toNat - TypedChainComposition.kSideOf q.mkt q.leg.side) : Nat) : Int) := by
    rw [Int.natCast_mul, Int.ofNat_sub (by omega)]
  have h2 : ((min (UInt64.size - 1) cd : Nat) : Int) + ((cd - min (UInt64.size - 1) cd : Nat) : Int) = (cd : Int) := by
    omega
  rw [h1, h2, ← Int.natCast_mul]
  exact Int.ofNat_le.mpr hcov

/-- A winning open leg's credited gain never exceeds its exact unrealized gain. -/
theorem gain_cover (q : Quad) (hg : Specs.kSideOf q.mkt q.leg.side > q.leg.entryK)
    (side : q.leg.side = SIDE_LONG ∨ q.leg.side = SIDE_SHORT) :
    unrealLong q.mkt [q.leg] + unrealShort q.mkt [q.leg] ≤
      -((gainAt q (Specs.kSideOf q.mkt q.leg.side)).toNat : Int) * D := by
  have hlt := UInt64.lt_iff_toNat_lt.mp hg
  have hk := kSideOf_toNat q.mkt q.leg.side
  have hsub : (Specs.kSideOf q.mkt q.leg.side - q.leg.entryK).toNat =
      (Specs.kSideOf q.mkt q.leg.side).toNat - q.leg.entryK.toNat := toNat_sub_eq (Nat.le_of_lt hlt)
  have hle1 : (gainAt q (Specs.kSideOf q.mkt q.leg.side)).toNat ≤
      (gainOf q.leg (Specs.kSideOf q.mkt q.leg.side)).toNat := (satAddGain_toNat _ _ _).2
  have hle2 : (gainOf q.leg (Specs.kSideOf q.mkt q.leg.side)).toNat ≤
      q.leg.rawBasis.toNat * (TypedChainComposition.kSideOf q.mkt q.leg.side - q.leg.entryK.toNat) / D := by
    unfold gainOf
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide)), hsub, hk]
    exact Nat.min_le_right _ _
  have hmul : (gainAt q (Specs.kSideOf q.mkt q.leg.side)).toNat * D ≤
      q.leg.rawBasis.toNat * (TypedChainComposition.kSideOf q.mkt q.leg.side - q.leg.entryK.toNat) :=
    Nat.le_trans (Nat.mul_le_mul_right D (Nat.le_trans hle1 hle2)) (Nat.div_mul_le_self _ _)
  rw [singleton_unreal side]
  generalize (gainAt q (Specs.kSideOf q.mkt q.leg.side)).toNat = g at hmul ⊢
  have h1 : (q.leg.rawBasis.toNat : Int) * ((q.leg.entryK.toNat : Int) -
      TypedChainComposition.kSideOf q.mkt q.leg.side) =
      -((q.leg.rawBasis.toNat *
        (TypedChainComposition.kSideOf q.mkt q.leg.side - q.leg.entryK.toNat) : Nat) : Int) := by
    rw [Int.natCast_mul, Int.ofNat_sub (by omega), ← Int.mul_neg, Int.neg_sub]
  rw [h1, Int.neg_mul, ← Int.natCast_mul]
  exact Int.neg_le_neg (Int.ofNat_le.mpr hmul)

/-- `FrontedDebtInv` across settlement: the historical debt grows by exactly the uncovered
    shortfall plus the saturation excess. Pure algebra over `settleQ`. -/
theorem settleQ_frontedDebt (q : Quad) (cs : UInt64) {xs ys : List Leg} {U : Nat}
    (validSide : q.leg.side = SIDE_LONG ∨ q.leg.side = SIDE_SHORT ∨ q.leg.side = SIDE_FLAT)
    (hnet : poolNet (settleQ q cs).mkt - poolNet q.mkt = settleNet q)
    (inv : FrontedDebtInv q.mkt (xs ++ [q.leg] ++ ys) U) :
    FrontedDebtInv (settleQ q cs).mkt (xs ++ [(settleQ q cs).leg] ++ ys)
      (U + uncovered (settleRet q).toNat q.mkt.buffer.toNat + refreshSatExcess q.mkt q.leg) := by
  have mp := (settleQ_mkt q cs).1
  have lp := settleQ_legPos q cs
  have long : (settleQ q cs).mkt.kLong = q.mkt.kLong := mp.2.2.2.1
  have short : (settleQ q cs).mkt.kShort = q.mkt.kShort := mp.2.2.2.2.1
  have hk := kSideOf_toNat q.mkt q.leg.side
  have hu : uncovered (0 : UInt64).toNat q.mkt.buffer.toNat = 0 := by simp [uncovered]
  by_cases hc : (q.leg.side != SIDE_FLAT && decide (q.leg.rawBasis > 0)) = true
  · have hE : (settleQ q cs).leg.entryK = Specs.kSideOf q.mkt q.leg.side :=
      (tailQ_legPos _ _ _).2.trans ((settlePre_leg q).2 hc)
    have hc' := hc
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc'
    have side : q.leg.side = SIDE_LONG ∨ q.leg.side = SIDE_SHORT :=
      validSide.elim Or.inl (fun h => h.elim Or.inr (fun h => absurd h hc'.1))
    have settled : (settleQ q cs).leg.entryK.toNat =
        TypedChainComposition.kSideOf (settleQ q cs).mkt (settleQ q cs).leg.side :=
      settleQ_entryK q cs (by
        rw [lp.2.2.2.1]
        exact hc'.1) (by
        rw [lp.2.2.2.2]
        exact u64_pos_iff.mp hc'.2)
    by_cases hg : Specs.kSideOf q.mkt q.leg.side > q.leg.entryK
    · have hret : settleRet q = 0 := by
        simp only [settleRet, settlePre, hc, hg, ↓reduceIte]
        exact (preGain_frame q _ _).2.2.2.1
      simp only [settleNet, hc, hg, ↓reduceIte] at hnet
      have hlt := UInt64.lt_iff_toNat_lt.mp hg
      rw [hret, hu, refreshSatExcess_gain_flat_zero (Or.inr (Or.inr (by omega))), Nat.add_zero]
      exact debt_gain_posting inv long short settled hnet (gain_cover q hg side)
    · by_cases hl : q.leg.entryK > Specs.kSideOf q.mkt q.leg.side
      · have hret : settleRet q = fwShortfall q q.leg.posPnl (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side)) := by
          simp only [settleRet, settlePre, hc, hg, hl, ↓reduceIte]
          exact (preLoss_frame q _ _).2.2.2
        simp only [settleNet, hc, hg, hl, ↓reduceIte] at hnet
        rw [hret]
        apply frontedDebtInv_preserved_step (a := ⟨q.mkt, xs ++ [q.leg] ++ ys, U⟩)
          (b := ⟨(settleQ q cs).mkt, xs ++ [(settleQ q cs).leg] ++ ys, _⟩) _ inv
        refine .settlement rfl rfl long short ?_
          (fwBurn q.leg.posPnl (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side))).toNat
          (fwFree q q.leg.posPnl (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side)) +
            fwLock q q.leg.posPnl (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side))).toNat
          (fwShortfall q q.leg.posPnl (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side))).toNat
          q.mkt.buffer.toNat 0 (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side)).toNat
          (refreshSatExcess q.mkt q.leg) (fw_split q _ _) ?_ ?_ rfl
        · intro fresh mem
          have e := List.mem_singleton.mp mem
          subst e
          exact settled
        · dsimp only
          omega
        · simpa only [Int.natCast_zero, Int.sub_zero] using lossOf_cover q hc hl side
      · have he : q.leg.entryK = Specs.kSideOf q.mkt q.leg.side := by
          apply UInt64.toNat_inj.mp
          have h1 : ¬ q.leg.entryK.toNat < (Specs.kSideOf q.mkt q.leg.side).toNat :=
            fun hx => hg (UInt64.lt_iff_toNat_lt.mpr hx)
          have h2 : ¬ (Specs.kSideOf q.mkt q.leg.side).toNat < q.leg.entryK.toNat :=
            fun hx => hl (UInt64.lt_iff_toNat_lt.mpr hx)
          omega
        have hret : settleRet q = 0 := by
          simp only [settleRet, settlePre, hc, hg, hl, ↓reduceIte]
          exact (preFlat_frame q _).2.2.2
        simp only [settleNet, hc, hg, hl, ↓reduceIte] at hnet
        rw [hret, hu, refreshSatExcess_gain_flat_zero (Or.inr (Or.inr (by
          rw [he]
          omega))), Nat.add_zero]
        exact debt_same_exposure long short (by omega) lp.2.2.2.1 lp.2.2.2.2 (hE.trans he.symm) inv
  · have hpre : settlePre q = (q, q.leg.posPnl, 0) := by
      simp only [settlePre, hc, Bool.false_eq_true, ↓reduceIte]
    have hE : (settleQ q cs).leg.entryK = q.leg.entryK := (tailQ_legPos _ _ _).2.trans (by rw [hpre])
    have hret : settleRet q = 0 := by simp only [settleRet, hpre]
    simp only [settleNet, hc, Bool.false_eq_true, ↓reduceIte] at hnet
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and] at hc
    have hflat : q.leg.side = SIDE_FLAT ∨ q.leg.rawBasis = 0 ∨
        q.leg.entryK.toNat ≤ TypedChainComposition.kSideOf q.mkt q.leg.side := by
      by_cases hf : q.leg.side = SIDE_FLAT
      · exact Or.inl hf
      · exact Or.inr (Or.inl (u64_eq_zero_of_not_pos (hc hf)))
    rw [hret, hu, refreshSatExcess_gain_flat_zero hflat, Nat.add_zero]
    exact debt_same_exposure long short (by omega) lp.2.2.2.1 lp.2.2.2.2 hE inv

end Percolator.Verify.AbstractResolveDebtSettleNet

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtSettleNet."
