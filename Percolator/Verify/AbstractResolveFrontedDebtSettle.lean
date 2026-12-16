import Percolator.Verify.AbstractResolveFrontedDebtPostings

/-!
Debt bridge for the compiled settle-and-refresh kernel, derived from the exact settlement spec:
the kernel is consulted through `settleAndRefreshLeg_exact`, the rest is algebra over `settleQ`.
-/
namespace Percolator.Verify.AbstractResolveFrontedDebt

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent Percolator.TypedAccounts
open AbstractExactCoreSpecSettleModel AbstractExactCoreSpecSettleNet AbstractExactCoreSpecSettle
open AbstractExactCoreSpecSettleFrame

/-- The firewall waterfall splits the charged loss, and the two capital debits add without wrap. -/
private theorem fw_split (cap lock pos loss : UInt64) :
    loss.toNat = (minU loss pos).toNat + ((minU (loss - minU loss pos) cap).toNat +
      (minU (loss - minU loss pos - minU (loss - minU loss pos) cap) lock).toNat) +
      (loss - minU loss pos - minU (loss - minU loss pos) cap -
        minU (loss - minU loss pos - minU (loss - minU loss pos) cap) lock).toNat ∧
    (minU (loss - minU loss pos) cap +
      minU (loss - minU loss pos - minU (loss - minU loss pos) cap) lock).toNat =
      (minU (loss - minU loss pos) cap).toNat +
      (minU (loss - minU loss pos - minU (loss - minU loss pos) cap) lock).toNat := by
  have pb := minU_toNat loss pos
  have fd := minU_toNat (loss - minU loss pos) cap
  have ld := minU_toNat (loss - minU loss pos - minU (loss - minU loss pos) cap) lock
  constructor
  all_goals u64_arith

private theorem sat_toNat (x : Nat) : (UInt64.ofNat (min (2 ^ 64 - 1) x)).toNat = min (2 ^ 64 - 1) x := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem loss_total {loss burn cash sum sf buf cd : Nat} (charged : loss = min (UInt64.size - 1) cd)
    (split : loss = burn + cash + sf ∧ sum = cash) :
    (burn : Int) + sum + ↑(min sf buf) + ↑(sf - min sf buf + (cd - min (UInt64.size - 1) cd)) = cd := by
  omega

/-- `FrontedDebtInv` across the exact settlement model: the debt grows by the uncovered shortfall
plus the saturation excess. Pure algebra, the kernel enters only through `net`. -/
theorem settleQ_preserves_debt (q : Quad) (cs : UInt64) {xs ys : List Leg} {U : Nat}
    (validSide : q.leg.side = SIDE_LONG ∨ q.leg.side = SIDE_SHORT ∨ q.leg.side = SIDE_FLAT)
    (net : poolNet (settleQ q cs).mkt - poolNet q.mkt = settleNet q)
    (inv : FrontedDebtInv q.mkt (xs ++ [q.leg] ++ ys) U) :
    FrontedDebtInv (settleQ q cs).mkt (xs ++ [(settleQ q cs).leg] ++ ys)
      (U + uncovered (settleRet q).toNat q.mkt.buffer.toNat + refreshSatExcess q.mkt q.leg) := by
  have mk := (settleQ_mkt q cs).1
  have lg := settleQ_legPos q cs
  have hk := kSideOf_toNat q.mkt q.leg.side
  rw [Nat.add_assoc]
  have idle (hE : (settleQ q cs).leg.entryK = q.leg.entryK) (hn : settleNet q = 0)
      (hr : settleRet q = 0) (hx : refreshSatExcess q.mkt q.leg = 0) :
      FrontedDebtInv (settleQ q cs).mkt (xs ++ [(settleQ q cs).leg] ++ ys)
        (U + (uncovered (settleRet q).toNat q.mkt.buffer.toNat + refreshSatExcess q.mkt q.leg)) := by
    refine debt_leg_step (C := 0) mk.2.2.2.1 mk.2.2.2.2.1 lg.2.2.2.1 lg.2.2.2.2 (Or.inr (Or.inr hE)) ?_ ?_ inv
    all_goals simp [hE, net, hn, hr, hx, uncovered]
  by_cases hc : (q.leg.side != SIDE_FLAT && decide (q.leg.rawBasis > 0)) = true
  · have hE : (settleQ q cs).leg.entryK = Specs.kSideOf q.mkt q.leg.side := (settlePre_leg q).2 hc
    have active : q.leg.side ≠ SIDE_FLAT ∧ q.leg.rawBasis ≠ 0 := by
      simpa [UInt64.pos_iff_ne_zero] using hc
    have side : q.leg.side = SIDE_LONG ∨ q.leg.side = SIDE_SHORT ∨
        (settleQ q cs).leg.entryK = q.leg.entryK :=
      validSide.elim Or.inl (·.elim (Or.inr ∘ Or.inl) (absurd · active.1))
    by_cases hl : q.leg.entryK > Specs.kSideOf q.mkt q.leg.side
    · have hg : ¬ Specs.kSideOf q.mkt q.leg.side > q.leg.entryK := UInt64.lt_asymm hl
      have split := fw_split q.hdr.capital q.leg.lockedMm q.leg.posPnl
        (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side))
      have charged : (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side)).toNat = min (UInt64.size - 1)
          (TypedAdlSafety.ceilDivN
            (q.leg.rawBasis.toNat * (q.leg.entryK - Specs.kSideOf q.mkt q.leg.side).toNat) D) := sat_toNat _
      rw [u64_sub_toNat (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hl)), hk] at charged
      refine debt_leg_step mk.2.2.2.1 mk.2.2.2.2.1 lg.2.2.2.1 lg.2.2.2.2 side ?_ ?_ inv
        (C := (TypedAdlSafety.ceilDivN (q.leg.rawBasis.toNat *
          (q.leg.entryK.toNat - TypedChainComposition.kSideOf q.mkt q.leg.side)) D : Nat))
      · simp only [net, settleNet, settleRet, settlePre, preLoss, hc, hg, hl, ↓reduceIte, refreshSatExcess,
          active, or_self]
        exact loss_total charged split
      · rw [hE, hk, ← Int.ofNat_sub (hk ▸ Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hl))]
        exact_mod_cast TypedAdlSafety.le_ceilDivN_mul (by decide)
    · by_cases hg : Specs.kSideOf q.mkt q.leg.side > q.leg.entryK
      · have order := hk ▸ Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hg)
        have le := Nat.le_trans (satAddGain_toNat (gainOf q.leg (Specs.kSideOf q.mkt q.leg.side))
          q.leg.posPnl q.mkt.totalPosPnl).2 (sat_toNat _ ▸ Nat.min_le_right _ _)
        have cover := Int.ofNat_le.mpr (Nat.le_trans (Nat.mul_le_mul_right D le) (Nat.div_mul_le_self _ _))
        rw [u64_sub_toNat (hk ▸ order), hk] at cover
        refine debt_leg_step mk.2.2.2.1 mk.2.2.2.2.1 lg.2.2.2.1 lg.2.2.2.2 side ?_ ?_ inv
          (C := -((gainAt q (Specs.kSideOf q.mkt q.leg.side)).toNat : Int))
        · simp [net, settleNet, settleRet, settlePre, preGain, hc, hg, uncovered,
            refreshSatExcess_gain_flat_zero (Or.inr (Or.inr order))]
        · rw [hE, hk]
          simp only [gainAt, Int.natCast_mul, Int.ofNat_sub order, Int.mul_sub, Int.neg_mul] at cover ⊢
          omega
      · have he : Specs.kSideOf q.mkt q.leg.side = q.leg.entryK :=
          UInt64.le_antisymm (UInt64.not_lt.mp hg) (UInt64.not_lt.mp hl)
        exact idle (hE.trans he) (by simp only [settleNet, hc, hg, hl, ↓reduceIte])
          (by simp only [settleRet, settlePre, preFlat, hc, hg, hl, ↓reduceIte])
          (refreshSatExcess_gain_flat_zero (.inr (.inr (Nat.le_of_eq (hk ▸ congrArg UInt64.toNat he.symm)))))
  · have pre : settlePre q = (q, q.leg.posPnl, 0) := by
      simp only [settlePre, hc, Bool.false_eq_true, ↓reduceIte]
    exact idle (congrArg (·.1.leg.entryK) pre) (by simp only [settleNet, hc, Bool.false_eq_true, ↓reduceIte])
      (by simp only [settleRet, pre]) (refreshSatExcess_gain_flat_zero (by grind [UInt64.pos_iff_ne_zero]))

/-- Direct bridge from the successful compiled refresh, with no accounting-certificate premises. -/
theorem compiled_settleAndRefreshLeg_preserves_debt
    {d m p : Ptr} {idx slot ret : UInt64} {ab : Bool} {s t : SvmState}
    {xs ys : List Leg} {U : Nat} (pf : PFrame d m p) (hi : idx.toNat < 8)
    (room : StackRoom s 56)
    (firewall : ∀ pp ls sa sb x,
      settleFirewallLoss d m p (legPtrAt p idx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (winner : ∀ pp sa sb x, StackRoom sa 8 →
      realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (validSide : (Leg.read s (legPtrAt p idx)).side = SIDE_LONG ∨
      (Leg.read s (legPtrAt p idx)).side = SIDE_SHORT ∨ (Leg.read s (legPtrAt p idx)).side = SIDE_FLAT)
    (h : settleAndRefreshLeg d m p idx slot ab s = .ok ret t)
    (inv : FrontedDebtInv (Market.read s m) (xs ++ [Leg.read s (legPtrAt p idx)] ++ ys) U) :
    FrontedDebtInv (Market.read t m) (xs ++ [Leg.read t (legPtrAt p idx)] ++ ys)
      (U + uncovered ret.toNat (Market.read s m).buffer.toNat +
        refreshSatExcess (Market.read s m) (Leg.read s (legPtrAt p idx))) := by
  have _ := And.intro firewall winner
  obtain ⟨rfl, -, c, -, net⟩ := settleAndRefreshLeg_exact pf hi slot ab ret rfl rfl rfl rfl room h
  rw [c.rm, c.rl]
  exact settleQ_preserves_debt
    ⟨Dex.read s d, Market.read s m, PortfolioHeader.read s p, Leg.read s (legPtrAt p idx)⟩ slot validSide net inv

/-- With an unsaturated loss quotient the only new historical debt is uncovered shortfall. -/
theorem compiled_settleAndRefreshLeg_noSat_preserves_debt
    {d m p : Ptr} {idx slot ret : UInt64} {ab : Bool} {s t : SvmState}
    {xs ys : List Leg} {U : Nat} (pf : PFrame d m p) (hi : idx.toNat < 8)
    (room : StackRoom s 56)
    (firewall : ∀ pp ls sa sb x,
      settleFirewallLoss d m p (legPtrAt p idx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (winner : ∀ pp sa sb x, StackRoom sa 8 →
      realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (validSide : (Leg.read s (legPtrAt p idx)).side = SIDE_LONG ∨
      (Leg.read s (legPtrAt p idx)).side = SIDE_SHORT ∨ (Leg.read s (legPtrAt p idx)).side = SIDE_FLAT)
    (noSat : NoSatLoss (Leg.read s (legPtrAt p idx)).rawBasis.toNat
      ((Leg.read s (legPtrAt p idx)).entryK.toNat -
        TypedChainComposition.kSideOf (Market.read s m) (Leg.read s (legPtrAt p idx)).side))
    (run : settleAndRefreshLeg d m p idx slot ab s = .ok ret t)
    (inv : FrontedDebtInv (Market.read s m) (xs ++ [Leg.read s (legPtrAt p idx)] ++ ys) U) :
    FrontedDebtInv (Market.read t m) (xs ++ [Leg.read t (legPtrAt p idx)] ++ ys)
      (U + uncovered ret.toNat (Market.read s m).buffer.toNat) := by
  have result := compiled_settleAndRefreshLeg_preserves_debt pf hi room firewall winner validSide run inv
  simpa only [refreshSatExcess_noSat noSat, Nat.add_zero] using result

/-- Non-bankruptcy settlement rejects every positive gross shortfall before charging the buffer. -/
theorem compiled_settleAndRefreshLeg_uncovered_zero
    {d m p : Ptr} {idx slot ret : UInt64} {ab : Bool} {s t : SvmState}
    (pf : PFrame d m p) (hi : idx.toNat < 8) (room : StackRoom s 56)
    (firewall : ∀ pp ls sa sb x,
      settleFirewallLoss d m p (legPtrAt p idx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (winner : ∀ pp sa sb x, StackRoom sa 8 →
      realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (run : settleAndRefreshLeg d m p idx slot ab s = .ok ret t)
    (covered : ab = false ∨ ret.toNat ≤ (Market.read s m).buffer.toNat) :
    uncovered ret.toNat (Market.read s m).buffer.toNat = 0 := by
  rcases covered with disabled | enough
  · have zero : ret = 0 := Classical.byContradiction fun hz => by
      simpa [disabled] using (settleAndRefreshLeg_spec pf hi slot ab s t ret rfl rfl rfl rfl
        room firewall winner run).2.1 hz
    simp [uncovered, zero]
  · simp [uncovered, Nat.min_eq_left enough]

theorem debt_tailK_return {d m p idx slot pp r0 ret : UInt64} {s t : SvmState}
    (h : tailK d m p idx slot pp r0 s = .ok ret t) : ret = r0 := by
  unfold tailK at h
  bdn v s1 hw
  bdn v s2 hl
  bdn v s3 hs
  exact ((pure_ok_iff ..).mp h).1

theorem debt_finK_return {d m p idx slot k pp r0 ret : UInt64} {s t : SvmState}
    (h : finK d m p idx slot k pp r0 s = .ok ret t) : ret = r0 := by
  unfold finK at h
  bdn v s1 hl
  exact debt_tailK_return h

/-- Gain, equal-mark, flat and zero-basis refreshes return no gross shortfall. -/
theorem compiled_settleAndRefreshLeg_nonloss_shortfall_zero
    {d m p : Ptr} {idx slot ret : UInt64} {ab : Bool} {s t : SvmState}
    (pf : PFrame d m p) (hi : idx.toNat < 8)
    (nonloss : (Leg.read s (legPtrAt p idx)).side = SIDE_FLAT ∨
      (Leg.read s (legPtrAt p idx)).rawBasis = 0 ∨
      (Leg.read s (legPtrAt p idx)).entryK.toNat ≤ TypedChainComposition.kSideOf
        (Market.read s m) (Leg.read s (legPtrAt p idx)).side)
    (h : settleAndRefreshLeg d m p idx slot ab s = .ok ret t) :
    ret = 0 ∧ uncovered ret.toNat (Market.read s m).buffer.toNat = 0 := by
  let M := Market.read s m
  let L := Leg.read s (legPtrAt p idx)
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p idx) (Dex.read s d) M (PortfolioHeader.read s p) L := Ctx.init
  change L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨
    L.entryK.toNat ≤ TypedChainComposition.kSideOf M L.side at nonloss
  have zero : ret = 0 := by
    unfold settleAndRefreshLeg at h
    ctx_peel h
    by_cases hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
    · simp only [hc, ↓reduceIte] at h
      ctx_peel h
      generalize hks : s.readU64
        (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) = ks at h
      by_cases hg : ks > L.entryK
      · simp only [hg, ↓reduceIte] at h
        bdn rg s1 hgain
        bdn pn s2 hcredit
        exact debt_finK_return h
      · simp only [hg, ↓reduceIte] at h
        have hn : ¬ L.entryK > ks := fun hh => by
          have less := UInt64.lt_iff_toNat_lt.mp hh
          rw [← hks, debt_kSide_read, kSideOf_toNat] at less
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
          rcases nonloss with flat | raw | gain
          · exact hc.1 flat
          · exact UInt64.pos_iff_ne_zero.mp hc.2 raw
          · exact Nat.not_le.mpr less gain
        simp only [hn, ↓reduceIte] at h
        exact debt_finK_return h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      exact debt_tailK_return h
  exact ⟨zero, by simp [uncovered, zero]⟩

end Percolator.Verify.AbstractResolveFrontedDebt

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveFrontedDebt."
