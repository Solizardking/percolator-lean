import Percolator.Verify.AbstractExactCoreSpecClaimResolvedPost
import Percolator.Verify.AbstractResolveDebtSlot
import LeanSVM.Verify.Hygiene
/-!
# The claim tail and `MktDebtOk` (Issues #158, #171)

Record algebra for Op 17: the exact typed writes `claimQ`, the slot release, and the exact dust sweep
`sweepQ` keep `MktDebtOk` of the claimed market with no new debt. No kernel or handler is stepped
here: the exact facts come from `AbstractExactCoreSpecClaimResolved` and its `Post` leaf.
-/
namespace Percolator.Verify.AbstractResolveDebtClaimStep
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt AbstractResolveDebtBase
open AbstractResolveDebtLegOps AbstractExactCoreSpecClaimResolved AbstractExactCoreSpecClaimResolvedPost Classical

/-- The payout never exceeds the claimed positive PnL when the ratio is at most one. -/
theorem claimPay_le {M : Market} {L : Leg} {pay : UInt64} (h : ClaimPay M L pay)
    (hNum : M.resolvedNum.toNat ≤ M.resolvedDen.toNat) : pay.toNat ≤ L.posPnl.toNat := by
  rcases h with ⟨-, rfl⟩ | ⟨-, -, -, hVal⟩
  · exact Nat.zero_le _
  · rw [hVal]
    refine Nat.div_le_of_le_mul ?_
    calc L.posPnl.toNat * M.resolvedNum.toNat
        ≤ L.posPnl.toNat * M.resolvedDen.toNat := Nat.mul_le_mul_left _ hNum
      _ = M.resolvedDen.toNat * L.posPnl.toNat := Nat.mul_comm _ _

/-- Paying `pay ≤ pp` out of the pool while retiring `pp` of claims keeps `MktDebtOk` on a resolved
    market. -/
theorem mktDebtOk_claim {M : Market} {legs : List Leg} {u : Nat} {pay pp : UInt64}
    (hSt : M.status = STATUS_RESOLVED) (hLe : pay.toNat ≤ pp.toNat)
    (hPool : pay.toNat ≤ M.realizedPool.toNat) (hTot : pp.toNat ≤ M.totalPosPnl.toNat)
    (ok : MktDebtOk M legs u) :
    MktDebtOk { M with realizedPool := M.realizedPool - pay, totalPosPnl := M.totalPosPnl - pp } legs u := by
  obtain ⟨hNumLe, hFr0, hRL0, hRS0⟩ := ok.2.2.1 hSt
  refine ⟨?_, Or.inr hFr0, fun _ => ⟨hNumLe, hFr0, hRL0, hRS0⟩, fun hs => absurd (hSt.symm.trans hs) (by decide),
    ok.2.2.2.2.1, ok.2.2.2.2.2.1, ok.2.2.2.2.2.2.1, ok.2.2.2.2.2.2.2⟩
  have hF0 := ok.1
  unfold FrontedDebtInv unrealLong unrealShort at hF0 ⊢
  dsimp only
  rw [u64_sub_toNat hPool, u64_sub_toNat hTot, Int.ofNat_sub hPool, Int.ofNat_sub hTot]
  have hSc := Int.mul_le_mul_of_nonneg_right
    (show (M.totalPosPnl.toNat : Int) - pp.toNat + pay.toNat ≤ M.totalPosPnl.toNat by omega)
    (show (0 : Int) ≤ D by decide)
  simp only [Int.add_mul, Int.sub_mul] at hF0 hSc ⊢
  omega

/-- The exact dust sweep keeps `MktDebtOk` on a resolved market. -/
theorem mktDebtOk_sweepQ {Dx : Dex} {M : Market} {legs : List Leg} {u : Nat}
    (hSt : M.status = STATUS_RESOLVED) (ok : MktDebtOk M legs u) : MktDebtOk (sweepQ Dx M).2 legs u := by
  obtain ⟨hNumLe, hFr0, hRL0, hRS0⟩ := ok.2.2.1 hSt
  by_cases hTot : M.totalPosPnl = 0
  · obtain ⟨k, hFr⟩ := sweepQ_keeps Dx M
    have hFrT := hFr hFr0
    obtain ⟨-, -, kOL, kOS, kRL, kRS, kSt, kNum, kDen, kTot⟩ := k
    have hZeroU := zero_raw_unreal (m := (sweepQ Dx M).2) (legs := legs) (kRL ▸ ok.2.2.2.2.2.2.1)
      (kRS ▸ ok.2.2.2.2.2.2.2) (kRL.trans hRL0) (kRS.trans hRS0)
    refine ⟨?_, Or.inr hFrT, fun _ => ⟨by rw [kNum, kDen]
                                          exact hNumLe, hFrT, kRL.trans hRL0, kRS.trans hRS0⟩,
      fun hs => absurd ((kSt.trans hSt).symm.trans hs) (by decide), ?_, ?_, ?_, ?_⟩
    · unfold FrontedDebtInv
      rw [hZeroU.1, hZeroU.2, kTot, hTot, hFrT]
      simp only [UInt64.toNat_zero, Int.natCast_zero, Int.add_zero, Int.zero_mul]
      exact Int.mul_nonneg (by omega) (by decide)
    · rw [kOL, kRL]
      exact ok.2.2.2.2.1
    · rw [kOS, kRS]
      exact ok.2.2.2.2.2.1
    · rw [kRL]
      exact ok.2.2.2.2.2.2.1
    · rw [kRS]
      exact ok.2.2.2.2.2.2.2
  · rw [sweepQ_pos hTot]
    exact ok

/-- The claim tail on one slot: `MktDebtOk` of the claimed market, leg well-formedness, and every
    other market's sums are preserved. `sA` is the state after the direct writes (`M1`, `L1`). -/
theorem claim_debt_step {w : TypedWorld} {c : AccountDb} {d m p i : Ptr} {mk : Pubkey} {ext : List Leg} {u : Nat}
    (pf : PFrame d m p) (hi : i.toNat < 8) {s sA sF t : SvmState} {pay : UInt64} {D1 : Dex}
    {H1 : PortfolioHeader}
    (cA : Ctx s sA d m p (legPtrAt p i) D1
      { Market.read s m with realizedPool := (Market.read s m).realizedPool - pay,
                             totalPosPnl := (Market.read s m).totalPosPnl -
                               (Leg.read s (legPtrAt p i)).posPnl }
      H1 { Leg.read s (legPtrAt p i) with posPnl := 0 })
    (hSt : (Market.read s m).status = STATUS_RESOLVED)
    (hPay : ClaimPay (Market.read s m) (Leg.read s (legPtrAt p i)) pay)
    (hPool : pay.toNat ≤ (Market.read s m).realizedPool.toNat)
    (hTot : (Leg.read s (legPtrAt p i)).posPnl.toNat ≤ (Market.read s m).totalPosPnl.toNat)
    (free : freeLegIfEmpty p i sA = .ok () sF) (sweep : sweepResolvedDust d m sF = .ok () t)
    (hWfPre : ∀ j < 8,
      let l := Leg.read s (legPtrAt p (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = mk ∨
        ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0)))
    (ok : MktDebtOk (Market.read s m) (svmPflLegs mk s p ++ ext) u) :
    MktDebtOk (Market.read t m) (svmPflLegs mk t p ++ ext) u ∧
    (∀ j < 8,
      let l := Leg.read t (legPtrAt p (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = mk ∨
        ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0))) ∧
    ∀ mk' M', mk' ≠ mk →
      sideRaw SIDE_LONG (svmPflLegs mk' t p) = sideRaw SIDE_LONG (svmPflLegs mk' s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' t p) = sideRaw SIDE_SHORT (svmPflLegs mk' s p) ∧
      unrealLong M' (svmPflLegs mk' t p) = unrealLong M' (svmPflLegs mk' s p) ∧
      unrealShort M' (svmPflLegs mk' t p) = unrealShort M' (svmPflLegs mk' s p) := by
  have hLe := claimPay_le hPay (ok.2.2.1 hSt).1
  obtain ⟨hMF, hOthF, hLegF, hSumsF⟩ := AbstractResolveDebtSlot.freeLegIfEmpty_debt pf hi free
  have hResF : (Market.read sF m).status = STATUS_RESOLVED := by
    rw [hMF, cA.rm]
    exact hSt
  obtain ⟨-, hMt, -, hLegsSw⟩ := sweepResolvedDust_exact pf hResF sweep
  have hSvmSw : ∀ mk', svmPflLegs mk' t p = svmPflLegs mk' sF p := fun mk' => by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj =>
      hLegsSw _ (Specs.ofNat_lt8 (List.mem_range.mp hj)))
  have hOf : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
  have hOthA : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read sA (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    fun j hj hne => Ctx.other_leg pf hi hj hne.symm cA
  have hSumsA : ∀ mk' M',
      sideRaw SIDE_LONG (svmPflLegs mk' sA p) = sideRaw SIDE_LONG (svmPflLegs mk' s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' sA p) = sideRaw SIDE_SHORT (svmPflLegs mk' s p) ∧
      unrealLong M' (svmPflLegs mk' sA p) = unrealLong M' (svmPflLegs mk' s p) ∧
      unrealShort M' (svmPflLegs mk' sA p) = unrealShort M' (svmPflLegs mk' s p) := by
    intro mk' M'
    have hP1 := svmPflLegs_perm_split (mk := mk') (s := s) (p := p) hi
    have hP2 := svmPflLegs_perm_split (mk := mk') (s := sA) (p := p) hi
    rw [svmOtherLegs_eq hi hOthA] at hP2
    have hSameOpt : ∀ sd k,
        sideRaw sd (optSlotLeg mk' (Leg.read sA (legPtrAt p (UInt64.ofNat i.toNat)))) =
          sideRaw sd (optSlotLeg mk' (Leg.read s (legPtrAt p (UInt64.ofNat i.toNat)))) ∧
        sideUnreal sd k (optSlotLeg mk' (Leg.read sA (legPtrAt p (UInt64.ofNat i.toNat)))) =
          sideUnreal sd k (optSlotLeg mk' (Leg.read s (legPtrAt p (UInt64.ofNat i.toNat)))) := by
      intro sd k
      rw [hOf, cA.rl]
      unfold optSlotLeg
      by_cases hC : ((Leg.read s (legPtrAt p i)).active != 0 && (Leg.read s (legPtrAt p i)).market == mk') = true
      · simp only [hC, ↓reduceIte, sideRaw, PureChainInvariants.sumBy, sideUnreal,
          List.filter_cons, List.filter_nil]
        refine ⟨?_, ?_⟩
        all_goals
          split
          all_goals simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, legUnreal]
      · simp [hC]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sideRaw_perm hP2, sideRaw_perm hP1]
      simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      exact congrArg (· + _) (hSameOpt SIDE_LONG 0).1
    · rw [sideRaw_perm hP2, sideRaw_perm hP1]
      simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      exact congrArg (· + _) (hSameOpt SIDE_SHORT 0).1
    · unfold unrealLong
      rw [sideUnreal_perm hP2, sideUnreal_perm hP1, sideUnreal_append, sideUnreal_append]
      exact congrArg (· + _) (hSameOpt SIDE_LONG M'.kLong.toNat).2
    · unfold unrealShort
      rw [sideUnreal_perm hP2, sideUnreal_perm hP1, sideUnreal_append, sideUnreal_append]
      exact congrArg (· + _) (hSameOpt SIDE_SHORT M'.kShort.toNat).2
  have hSums : ∀ mk' M',
      sideRaw SIDE_LONG (svmPflLegs mk' t p) = sideRaw SIDE_LONG (svmPflLegs mk' s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' t p) = sideRaw SIDE_SHORT (svmPflLegs mk' s p) ∧
      unrealLong M' (svmPflLegs mk' t p) = unrealLong M' (svmPflLegs mk' s p) ∧
      unrealShort M' (svmPflLegs mk' t p) = unrealShort M' (svmPflLegs mk' s p) := fun mk' M' => by
    rw [hSvmSw mk']
    exact ⟨(hSumsF mk' M').1.trans (hSumsA mk' M').1, (hSumsF mk' M').2.1.trans (hSumsA mk' M').2.1,
      (hSumsF mk' M').2.2.1.trans (hSumsA mk' M').2.2.1, (hSumsF mk' M').2.2.2.trans (hSumsA mk' M').2.2.2⟩
  refine ⟨?_, fun j hj => ?_, fun mk' M' _ => hSums mk' M'⟩
  · have hOk1 : MktDebtOk (Market.read s m) (svmPflLegs mk t p ++ ext) u := by
      apply AbstractResolveDebtSlot.mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ ok
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        exact congrArg (· + _) (hSums mk (Market.read s m)).1
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        exact congrArg (· + _) (hSums mk (Market.read s m)).2.1
      · simp only [unrealLong, sideUnreal_append]
        exact congrArg (· + _) (hSums mk (Market.read s m)).2.2.1
      · simp only [unrealShort, sideUnreal_append]
        exact congrArg (· + _) (hSums mk (Market.read s m)).2.2.2
    rw [hMt, hMF, cA.rm]
    exact mktDebtOk_sweepQ hSt (mktDebtOk_claim hSt hLe hPool hTot hOk1)
  · have hJ8 := Specs.ofNat_lt8 hj
    have hW := hWfPre j hj
    dsimp only at hW ⊢
    rw [hLegsSw _ hJ8]
    by_cases hji : UInt64.ofNat j = i
    · rw [hji] at hW ⊢
      rcases hLegF with hEq | ⟨hZ, -, -⟩
      · rw [hEq, cA.rl]
        exact hW
      · rw [hZ]
        exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => rfl, fun _ => rfl⟩, fun ha => absurd rfl ha⟩
    · rw [hOthF _ hJ8 hji, hOthA _ hJ8 hji]
      exact hW

end Percolator.Verify.AbstractResolveDebtClaimStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtClaimStep."
