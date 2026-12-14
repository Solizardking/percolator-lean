import Percolator.Verify.TypedMarketBookTransport3
import Percolator.Verify.TypedPoolBucketKernels
import Percolator.Verify.TypedWindDownDrainPnlMath

/-!
# Shared Kernel Specs Part 1 for `MarketBookInv` (Issue #146)

Proves `ResidualDelta`, `resolvedMktInv_after_claim`, `sweep_book`, `loser_resDelta`,
`writeOff_resDelta`, `winner_resDelta`, and `syncLegMargins_book` on `PFrame d m p`.
-/

namespace Percolator.Verify.TypedMarketBookKernels1

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open TypedTradeWire1 TypedMarketSumsTransport TypedMarketSumsT1
open TypedPoolBucketBase TypedPoolBucketKernels TypedMarketBookBase TypedMarketBookTransport
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs Classical

/-- Exact DEX-vs-market residual conservation between states `s` and `t`. -/
def ResidualDelta (s t : SvmState) (d m : Ptr) : Prop :=
  (Dex.read t d).totalResidual.toNat + (Market.read s m).realizedPool.toNat =
    (Dex.read s d).totalResidual.toNat + (Market.read t m).realizedPool.toNat

theorem ResidualDelta.trans {s u t : SvmState} {d m : Ptr}
    (a : ResidualDelta s u d m) (b : ResidualDelta u t d m) : ResidualDelta s t d m := by
  unfold ResidualDelta at *
  omega

theorem ResidualDelta.of_reads {s t : SvmState} {d m : Ptr}
    (hd : Dex.read t d = Dex.read s d) (hm : Market.read t m = Market.read s m) :
    ResidualDelta s t d m := by
  simp only [ResidualDelta, hd, hm]

/-- Pure algebra: one `ClaimResolved` step preserves `ResolvedMktInv` (before dust sweep). -/
theorem resolvedMktInv_after_claim {M : Market} (h : ResolvedMktInv M) (st : M.status = STATUS_RESOLVED)
    {posPnl pay : UInt64} (hPnlLe : posPnl.toNat ≤ M.totalPosPnl.toNat)
    (hPayEq : pay.toNat = if M.resolvedDen = 0 ∨ posPnl = 0 then 0
      else posPnl.toNat * M.resolvedNum.toNat / M.resolvedDen.toNat)
    (hPayLe : pay.toNat ≤ M.realizedPool.toNat) :
    ResolvedMktInv { M with realizedPool := M.realizedPool - pay, totalPosPnl := M.totalPosPnl - posPnl } := by
  intro _
  obtain ⟨h1, h2, h3, h4, h5, hMul, hLeD, hZero⟩ := h st
  have hSubP : (M.totalPosPnl - posPnl).toNat = M.totalPosPnl.toNat - posPnl.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hPnlLe)
  have hSubR : (M.realizedPool - pay).toNat = M.realizedPool.toNat - pay.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hPayLe)
  have hLeD' : (M.totalPosPnl - posPnl).toNat ≤ M.resolvedDen.toNat := by
    rw [hSubP]
    omega
  refine ⟨h1, h2, h3, h4, h5, ?_, hLeD', fun hD0 => ?_⟩
  · rw [hSubP, hSubR]
    by_cases hc : M.resolvedDen = 0 ∨ posPnl = 0
    · rw [ite_eq_left hc] at hPayEq
      rw [hPayEq, Nat.sub_zero]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hMul
    · rw [ite_eq_right hc] at hPayEq
      have hPayMul : pay.toNat * M.resolvedDen.toNat ≤ posPnl.toNat * M.resolvedNum.toNat := by
        rw [hPayEq]
        exact Nat.div_mul_le_self _ _
      rw [Nat.sub_mul, Nat.sub_mul]
      exact Nat.le_trans (Nat.sub_le_sub_right hMul _) (Nat.sub_le_sub_left hPayMul _)
  · have hT0 := hZero hD0
    apply UInt64.toNat_inj.mp
    rw [hSubP, hT0, UInt64.toNat_zero]
    omega

/-- `sweepResolvedDust` preserves `ResidualDelta`, `nextMarketId`, book fields, and `ResolvedMktInv`. -/
theorem sweep_book {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (h : sweepResolvedDust d m s = .ok () t) :
    ResidualDelta s t d m ∧ (Dex.read t d).nextMarketId = (Dex.read s d).nextMarketId ∧
    (Market.read t m).marketId = (Market.read s m).marketId ∧
    (Market.read t m).rawBasisLong = (Market.read s m).rawBasisLong ∧
    (Market.read t m).rawBasisShort = (Market.read s m).rawBasisShort ∧
    (Market.read t m).activeLegs = (Market.read s m).activeLegs ∧
    (Market.read t m).totalPosPnl = (Market.read s m).totalPosPnl ∧
    (ResolvedMktInv (Market.read s m) → ResolvedMktInv (Market.read t m)) := by
  let f := pf.leg (i := 0) (by decide)
  have c : Ctx s s d m p (legPtrAt p 0) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)) := ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  unfold sweepResolvedDust at h
  ctx_peel h
  split at h
  · rename_i hPnl0
    have hT0 : (Market.read s m).totalPosPnl = 0 := beq_iff_eq.mp hPnl0
    ctx_peel h
    generalize tailEq : (Market.get_status m >>= _) = tail at h
    have finish {st : SvmState} {DX : Dex} {MX : Market}
        (c : Ctx s st d m p (legPtrAt p 0) DX MX (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)))
        (eqR : DX.totalResidual.toNat + (Market.read s m).realizedPool.toNat =
          (Dex.read s d).totalResidual.toNat + MX.realizedPool.toNat)
        (eqD : DX.nextMarketId = (Dex.read s d).nextMarketId)
        (eqM : MX.marketId = (Market.read s m).marketId ∧ MX.status = (Market.read s m).status ∧
          MX.oiLong = (Market.read s m).oiLong ∧ MX.oiShort = (Market.read s m).oiShort ∧
          MX.rawBasisLong = (Market.read s m).rawBasisLong ∧ MX.rawBasisShort = (Market.read s m).rawBasisShort ∧
          MX.activeLegs = (Market.read s m).activeLegs ∧ MX.totalPosPnl = (Market.read s m).totalPosPnl)
        (h : tail st = .ok () t) :
        ResidualDelta s t d m ∧ (Dex.read t d).nextMarketId = (Dex.read s d).nextMarketId ∧
        (Market.read t m).marketId = (Market.read s m).marketId ∧
        (Market.read t m).rawBasisLong = (Market.read s m).rawBasisLong ∧
        (Market.read t m).rawBasisShort = (Market.read s m).rawBasisShort ∧
        (Market.read t m).activeLegs = (Market.read s m).activeLegs ∧
        (Market.read t m).totalPosPnl = (Market.read s m).totalPosPnl ∧
        (ResolvedMktInv (Market.read s m) → ResolvedMktInv (Market.read t m)) := by
      rw [← tailEq] at h
      repeat' (first | ctx_peel_step h | split at h)
      all_goals
        fin
        unfold ResidualDelta
        rw [c.rd, c.rm]
        refine ⟨?_, eqD, eqM.1, eqM.2.2.2.2.1, eqM.2.2.2.2.2.1, eqM.2.2.2.2.2.2.1, eqM.2.2.2.2.2.2.2, fun hR hSt => ?_⟩
        · u64_arith
        obtain ⟨o1, o2, r1, r2, al, _, _, _⟩ := hR (eqM.2.1.symm.trans hSt)
        have hT0' : MX.totalPosPnl = 0 := eqM.2.2.2.2.2.2.2.trans hT0
        refine ⟨eqM.2.2.1.trans o1, eqM.2.2.2.1.trans o2, eqM.2.2.2.2.1.trans r1, eqM.2.2.2.2.2.1.trans r2,
          eqM.2.2.2.2.2.2.1.trans al, ?_, ?_, fun _ => hT0'⟩
        · simp only [hT0', UInt64.toNat_zero, Nat.zero_mul, Nat.zero_le]
        · simp only [hT0', UInt64.toNat_zero, Nat.zero_le]
    repeat' (first | ctx_peel_step h | split at h)
    all_goals
      apply finish c _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h
      u64_arith
  · fin
    unfold ResidualDelta
    rw [c.rd, c.rm]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

/-- Book-preservation contract for `settleAndRefreshLeg` on slot `i`. -/
structure SettleBookRel (d m p i : Ptr) (s t : SvmState) : Prop where
  res : ResidualDelta s t d m
  nextId : (Dex.read t d).nextMarketId = (Dex.read s d).nextMarketId
  mid : (Market.read t m).marketId = (Market.read s m).marketId
  rawL : (Market.read t m).rawBasisLong = (Market.read s m).rawBasisLong
  rawS : (Market.read t m).rawBasisShort = (Market.read s m).rawBasisShort
  actL : (Market.read t m).activeLegs = (Market.read s m).activeLegs
  notRes : (Market.read s m).status ≠ STATUS_RESOLVED → (Market.read t m).status ≠ STATUS_RESOLVED
  pnl : (Market.read t m).totalPosPnl.toNat + (Leg.read s (legPtrAt p i)).posPnl.toNat =
    (Market.read s m).totalPosPnl.toNat + (Leg.read t (legPtrAt p i)).posPnl.toNat
  legAct : (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active
  legSide : (Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side
  legRaw : (Leg.read t (legPtrAt p i)).rawBasis = (Leg.read s (legPtrAt p i)).rawBasis
  legMkt : (Leg.read t (legPtrAt p i)).market = (Leg.read s (legPtrAt p i)).market
  legMid : (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId
  flatLock : (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∨ (Leg.read s (legPtrAt p i)).rawBasis = 0 →
    (Leg.read t (legPtrAt p i)).lockedMm = 0
  otherLeg : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)

theorem loser_resDelta {d m p lp : Ptr} (f : Frame d m p lp) {s t : SvmState}
    (cap : UInt64) {ret : Unit} (h : creditMarketFromLoser d m cap s = .ok ret t) :
    ResidualDelta s t d m ∧ (Dex.read t d).nextMarketId = (Dex.read s d).nextMarketId ∧
    (Market.read t m).marketId = (Market.read s m).marketId ∧
    (Market.read t m).rawBasisLong = (Market.read s m).rawBasisLong ∧
    (Market.read t m).rawBasisShort = (Market.read s m).rawBasisShort ∧
    (Market.read t m).activeLegs = (Market.read s m).activeLegs ∧
    (Market.read t m).status = (Market.read s m).status ∧
    (Market.read t m).totalPosPnl = (Market.read s m).totalPosPnl := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  unfold creditMarketFromLoser at h
  repeat' (first | ctx_peel_step h | unlet_run h | svm_peel_step h | split at h)
  all_goals fin
  all_goals unfold ResidualDelta
  all_goals rw [c.rd, c.rm]
  all_goals refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals u64_arith

theorem writeOff_resDelta {d m p lp : Ptr} (f : Frame d m p lp) {s t : SvmState}
    (sf : UInt64) (ab : Bool) {ret : UInt64} (h : writeOffShortfall d m sf ab s = .ok ret t) :
    ResidualDelta s t d m ∧ (Dex.read t d).nextMarketId = (Dex.read s d).nextMarketId ∧
    (Market.read t m).marketId = (Market.read s m).marketId ∧
    (Market.read t m).rawBasisLong = (Market.read s m).rawBasisLong ∧
    (Market.read t m).rawBasisShort = (Market.read s m).rawBasisShort ∧
    (Market.read t m).activeLegs = (Market.read s m).activeLegs ∧
    (Market.read t m).status = (Market.read s m).status ∧
    (Market.read t m).totalPosPnl = (Market.read s m).totalPosPnl := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  unfold writeOffShortfall at h
  split at h
  · fin
    exact ⟨.of_reads rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases ab
    · simp only [Bool.not_false, ↓reduceIte] at h
      svm_peel_step h
      rename_i failed
      cases failed
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      ctx_peel h
      generalize (if sf < (Market.read s m).buffer then sf else (Market.read s m).buffer) = charge at h
      split at h
      · ctx_peel h
        bdn v mid hl
        have nxt := loser_resDelta f _ hl
        fin
        unfold ResidualDelta at nxt ⊢
        rw [c.rd, c.rm] at nxt
        exact nxt
      · fin
        exact ⟨.of_reads rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem realizeFronted_resDelta {d m p lp : Ptr} (f : Frame d m p lp)
    {pp rp tp ai ret : UInt64} {s t : SvmState}
    (h : realizeFrontedPnl d m p pp rp tp ai s = .ok ret t) :
    ResidualDelta s t d m ∧
    (Market.read t m).totalPosPnl.toNat + pp.toNat = (Market.read s m).totalPosPnl.toNat + ret.toNat := by
  have c : Ctx s s d m p lp _ _ _ _ := Ctx.init
  unfold realizeFrontedPnl at h
  ctx_peel h
  generalize (if pp < rp then pp else rp) = fromR at h
  dsimp only at h
  generalize pp - fromR = fromIns at h
  by_cases active : (decide (rp + ai ≥ tp) && decide (pp ≤ tp)) = true
  · simp only [active, ↓reduceIte] at h
    by_cases rpos : fromR > 0
    all_goals
      by_cases ipos : fromIns > 0
      all_goals
        simp only [rpos, ipos, ↓reduceIte] at h
        ctx_peel h
        obtain ⟨hRet, rfl⟩ := (pure_ok_iff ..).mp h
        subst hRet
        unfold ResidualDelta
        rw [c.rd, c.rm]
        exact ⟨by u64_arith, by u64_arith⟩
  · simp only [active] at h
    obtain ⟨hRet, rfl⟩ := (pure_ok_iff ..).mp h
    subst hRet
    exact ⟨.of_reads rfl rfl, rfl⟩

theorem winner_resDelta {d m p lp : Ptr} (f : Frame d m p lp)
    {pp ret : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (h : realizeWinnerPnl d m p pp s = .ok ret t) :
    ResidualDelta s t d m ∧
    (Market.read t m).totalPosPnl.toNat + pp.toNat = (Market.read s m).totalPosPnl.toNat + ret.toNat := by
  have c : Ctx s s d m p lp _ _ _ _ := Ctx.init
  unfold realizeWinnerPnl at h
  split at h
  · rename_i hz
    obtain ⟨hRet, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨.of_reads rfl rfl, by rw [hRet, show pp = 0 from beq_iff_eq.mp hz]⟩
  ctx_peel h
  split at h
  · obtain ⟨hRet, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨.of_reads rfl rfl, hRet ▸ rfl⟩
  split at h
  · ctx_peel h
    obtain ⟨hRet, rfl⟩ := (pure_ok_iff ..).mp h
    subst hRet
    unfold ResidualDelta
    rw [c.rd, c.rm]
    exact ⟨by u64_arith, by u64_arith⟩
  ctx_peel h
  split at h
  · ctx_peel h
    split at h
    · ctx_peel h
      exact realizeFronted_resDelta f h
    · bdn capIns u mathRun
      have step := (mulDiv64_step room mathRun).2.2
      have c := c.stackOnly f step.2.1
      have cr := realizeFronted_resDelta f h
      simpa only [ResidualDelta, c.rd, c.rm] using cr
  · obtain ⟨hRet, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨.of_reads rfl rfl, hRet ▸ rfl⟩

private theorem lockRebal_zero (oldLock cap tlm : UInt64) : (lockRebal oldLock 0 cap tlm).1 = 0 := by
  unfold lockRebal
  by_cases h1 : oldLock > 0
  · simp [h1]
  · simp [u64_eq_zero_of_not_pos h1]

/-- `syncLegMargins` preserves all book fields, other legs, and forces `lockedMm = 0` when flat. -/
theorem syncLegMargins_book {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {slot : UInt64} {s t : SvmState} (room : StackRoom s 40)
    (h : syncLegMargins m p i slot s = .ok () t) : SettleBookRel d m p i s t := by
  obtain ⟨newMm, _, hnM, _, out, _⟩ := syncLegMargins_spec pf hi slot s t rfl rfl rfl rfl room h
  refine ⟨.of_reads out.rd out.rm, congrArg Dex.nextMarketId out.rd, congrArg Market.marketId out.rm,
    congrArg Market.rawBasisLong out.rm, congrArg Market.rawBasisShort out.rm, congrArg Market.activeLegs out.rm,
    fun hne => by rwa [out.rm], by rw [out.rm, out.rl], by rw [out.rl], by rw [out.rl],
    by rw [out.rl], by rw [out.rl], by rw [out.rl], fun hfl => ?_,
    fun j hj hne => Ctx.other_leg pf hi hj hne.symm out⟩
  rw [out.rl]
  have hMm0 : newMm = 0 := UInt64.toNat_inj.mp (by
    rw [hnM, UInt64.toNat_zero]
    rcases hfl with hs | hr
    · simp [newMarginNat, hs, effNat, marginAdlFloorNat]
    · simp [newMarginNat, hr, effNat, marginAdlFloorNat])
  dsimp only
  rw [hMm0]
  exact lockRebal_zero ..

#print axioms sweep_book
#print axioms syncLegMargins_book

end Percolator.Verify.TypedMarketBookKernels1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookKernels1."
