import Percolator.Verify.TypedOp23SettledCtx

/-!
General constructive forward existence for `Core.Kernels.realizeFrontedPnl` and
`Core.Kernels.realizeWinnerPnl` across all market statuses (`STATUS_ACTIVE` / `STATUS_WINDDOWN`),
direct pool payout, bounded insurance fronting (`maxFrontBps = BPS_DEN` or `< BPS_DEN`),
and deferred pending `posPnl`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledRealize

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownLosingLeg
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledDeltas
open Percolator.Verify.TypedOp23SettledCtx

private theorem realizeFrontedPnl_general_exists {d m p lp : Ptr} (f : Frame d m p lp)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (pp availIns : UInt64)
    (hTot : M.realizedPool.toNat + availIns.toNat < 2 ^ 64)
    (hPay : (M.realizedPool + availIns) >= M.totalPosPnl → pp <= M.totalPosPnl →
      let fromR := minU pp M.realizedPool
      let fromIns := pp - fromR
      fromR.toNat ≤ D.totalResidual.toNat ∧ fromIns.toNat ≤ M.insurance.toNat ∧
      fromIns.toNat ≤ D.totalInsurance.toNat ∧ M.insFronted.toNat + fromIns.toNat < 2 ^ 64 ∧
      H.capital.toNat + pp.toNat < 2 ^ 64 ∧ D.totalCapital.toNat + pp.toNat < 2 ^ 64) :
    let cond := (M.realizedPool + availIns) >= M.totalPosPnl && pp <= M.totalPosPnl
    let fromR := minU pp M.realizedPool
    let fromIns := pp - fromR
    ∃ t, realizeFrontedPnl d m p pp M.realizedPool M.totalPosPnl availIns s =
        .ok (if cond then 0 else pp) t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p lp
        (if cond then { D with totalResidual := D.totalResidual - fromR,
                               totalInsurance := D.totalInsurance - fromIns,
                               totalCapital := D.totalCapital + pp } else D)
        (if cond then { M with realizedPool := M.realizedPool - fromR,
                               insurance := M.insurance - fromIns,
                               insFronted := M.insFronted + fromIns,
                               cumFronted := M.cumFronted + fromIns,
                               totalPosPnl := M.totalPosPnl - pp } else M)
        (if cond then { H with capital := H.capital + pp } else H) L := by
  dsimp only
  have hAdd := checkedAdd64_succeeds M.realizedPool availIns s hTot
  by_cases hC : ((M.realizedPool + availIns) >= M.totalPosPnl && pp <= M.totalPosPnl) = true
  · simp only [hC, ↓reduceIte]
    obtain ⟨hGe, hLe⟩ := Bool.and_eq_true _ _ |>.mp hC
    obtain ⟨hRes, hIns, hTIns, hFr, hCap, hTCap⟩ := hPay (of_decide_eq_true hGe) (of_decide_eq_true hLe)
    let fromR := minU pp M.realizedPool
    let fromIns := pp - fromR
    have hRLeM : fromR.toNat ≤ M.realizedPool.toNat := (minU_toNat _ _).symm ▸ Nat.min_le_right _ _
    obtain ⟨s1, h1, sp1, c1⟩ : ∃ s1,
        (if fromR > 0 then (do let _ ← Market.sub_realizedPool m fromR
                               let _ ← Dex.sub_totalResidual d fromR) else pure ()) s = .ok () s1 ∧
        s1.stackSp = s.stackSp ∧
        Ctx s0 s1 d m p lp { D with totalResidual := D.totalResidual - fromR }
          { M with realizedPool := M.realizedPool - fromR } H L := by
      by_cases hp : fromR > 0
      · rw [ite_eq_left hp]
        obtain ⟨_, sA, hA, spA, cA⟩ := ctx_sub_mkt_rPool f c fromR hRLeM
        obtain ⟨_, sB, hB, spB, cB⟩ := ctx_sub_dex_res f cA fromR hRes
        exact ⟨sB, bind_step hA (bind_step hB rfl), spB.trans spA, cB⟩
      · rw [ite_eq_right hp]
        have hz : fromR = 0 := u64_eq_zero_of_not_pos hp
        exact ⟨s, rfl, rfl, c.cc (by simp only [hz, UInt64.sub_zero]) (by simp only [hz, UInt64.sub_zero]) rfl rfl⟩
    obtain ⟨s2, h2, sp2, c2⟩ : ∃ s2,
        (if fromIns > 0 then (do let _ ← Market.sub_insurance m fromIns
                                 let _ ← Dex.sub_totalInsurance d fromIns
                                 let _ ← Market.add_insFronted m fromIns
                                 Market.set_cumFronted m ((← Market.get_cumFronted m) + fromIns))
         else pure ()) s1 = .ok () s2 ∧ s2.stackSp = s1.stackSp ∧
        Ctx s0 s2 d m p lp { D with totalResidual := D.totalResidual - fromR,
                                    totalInsurance := D.totalInsurance - fromIns }
          { M with realizedPool := M.realizedPool - fromR, insurance := M.insurance - fromIns,
                   insFronted := M.insFronted + fromIns, cumFronted := M.cumFronted + fromIns } H L := by
      by_cases hp : fromIns > 0
      · rw [ite_eq_left hp]
        obtain ⟨_, sA, hA, spA, cA⟩ := ctx_sub_mkt_ins f c1 fromIns hIns
        obtain ⟨_, sB, hB, spB, cB⟩ := ctx_sub_dex_ins f cA fromIns hTIns
        obtain ⟨_, sC, hC', spC, cC⟩ := ctx_add_mkt_front f cB fromIns hFr
        obtain ⟨sD, hD, spD, cD⟩ := ctx_set_mkt_cumFront f cC (M.cumFronted + fromIns)
        exact ⟨sD, bind_step hA (bind_step hB (bind_step hC' (bind_step (fieldRun Market.cumFronted cC.rm) hD))),
          spD.trans (spC.trans (spB.trans spA)), cD⟩
      · rw [ite_eq_right hp]
        have hz : fromIns = 0 := u64_eq_zero_of_not_pos hp
        exact ⟨s1, rfl, rfl, c1.cc (by simp only [hz, UInt64.sub_zero])
          (by simp only [hz, UInt64.sub_zero, UInt64.add_zero]) rfl rfl⟩
    obtain ⟨_, s3, h3, sp3, c3⟩ := ctx_add_hdr_cap f c2 pp hCap
    obtain ⟨_, s4, h4, sp4, c4⟩ := ctx_add_dex_cap f c3 pp hTCap
    obtain ⟨_, s5, h5, sp5, c5⟩ := ctx_sub_mkt_totPnl f c4 pp (UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLe))
    refine ⟨s5, ?_, sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))), c5⟩
    unfold realizeFrontedPnl
    refine bind_step hAdd ?_
    simp only [hC, ↓reduceIte]
    have eR : (if pp < M.realizedPool then pp else M.realizedPool) = fromR := rfl
    rw [eR]
    have hK2 : (if fromIns > 0 then do
          let _ ← Market.sub_insurance m fromIns
          let _ ← Dex.sub_totalInsurance d fromIns
          let _ ← Market.add_insFronted m fromIns
          let __do_lift ← Market.get_cumFronted m
          Market.set_cumFronted m (__do_lift + fromIns)
          let _ ← PortfolioHeader.add_capital p pp
          let _ ← Dex.add_totalCapital d pp
          let _ ← Market.sub_totalPosPnl m pp
          return (0 : UInt64)
        else do
          let _ ← PortfolioHeader.add_capital p pp
          let _ ← Dex.add_totalCapital d pp
          let _ ← Market.sub_totalPosPnl m pp
          return (0 : UInt64)) s1 = .ok 0 s5 := by
      by_cases hp : fromIns > 0
      · rw [ite_eq_left hp] at h2 ⊢
        obtain ⟨_, _, ha, h2⟩ := (bind_ok_iff ..).mp h2
        obtain ⟨_, _, hb, h2⟩ := (bind_ok_iff ..).mp h2
        obtain ⟨_, _, hc, h2⟩ := (bind_ok_iff ..).mp h2
        obtain ⟨_, _, hd, h2⟩ := (bind_ok_iff ..).mp h2
        exact bind_step ha (bind_step hb (bind_step hc (bind_step hd
          (bind_step h2 (bind_step h3 (bind_step h4 (bind_step h5 rfl)))))))
      · rw [ite_eq_right hp] at h2 ⊢
        obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h2
        exact bind_step h3 (bind_step h4 (bind_step h5 rfl))
    by_cases hp : fromR > 0
    · rw [ite_eq_left hp] at h1 ⊢
      obtain ⟨_, _, ha, h1⟩ := (bind_ok_iff ..).mp h1
      obtain ⟨_, _, hb, h1⟩ := (bind_ok_iff ..).mp h1
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h1
      exact bind_step ha (bind_step hb hK2)
    · rw [ite_eq_right hp] at h1 ⊢
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h1
      exact hK2
  · simp only [hC, Bool.false_eq_true, ↓reduceIte]
    refine ⟨s, ?_, rfl, c⟩
    unfold realizeFrontedPnl
    refine bind_step hAdd ?_
    simp only [hC, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- General constructive `realizeWinnerPnl` matching `realizeD`/`realizeM`/`realizeH`/`realizeRemPnl`. -/
theorem realizeWinnerPnl_general_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (pp : UInt64) (room : StackRoom s 8)
    (hFit : RealizeFits D M H pp) :
    ∃ t, realizeWinnerPnl d m p pp s = .ok (realizeRemPnl M pp) t ∧ StackStep s t 8 ∧
      Ctx s0 t d m p lp (realizeD D M pp) (realizeM M pp) (realizeH H M pp) L := by
  by_cases h0 : pp = 0
  · subst h0
    have hP : realizeFromPool M 0 = false := by simp [realizeFromPool]
    have hF : realizeFromFront M 0 = false := by simp [realizeFromFront, realizeEntersFront]
    refine ⟨s, by simp [realizeWinnerPnl, realizeRemPnl, hP, hF], StackStep.refl _ _, ?_⟩
    simpa [realizeD, realizeM, realizeH, hP, hF] using c
  have hNe0 : (pp == 0) = false := beq_eq_false_iff_ne.mpr h0
  have hBne0 : (pp != 0) = true := bne_iff_ne.mpr h0
  by_cases hSt : M.status = STATUS_ACTIVE
  · have hStT : (M.status == STATUS_ACTIVE) = true := beq_iff_eq.mpr hSt
    have hStN : (M.status != STATUS_ACTIVE) = false := by simp [hSt]
    by_cases hPool : (M.realizedPool >= M.totalPosPnl && M.totalPosPnl > 0) = true
    · have hFP : realizeFromPool M pp = true := by simp [realizeFromPool, hBne0, hStT, hPool]
      obtain ⟨hR, hRes, hTp, hCap, hTCap⟩ := hFit.1 hFP
      obtain ⟨_, s1, h1, sp1, c1⟩ := ctx_sub_mkt_rPool f c pp hR
      obtain ⟨_, s2, h2, sp2, c2⟩ := ctx_sub_dex_res f c1 pp hRes
      obtain ⟨_, s3, h3, sp3, c3⟩ := ctx_add_hdr_cap f c2 pp hCap
      obtain ⟨_, s4, h4, sp4, c4⟩ := ctx_add_dex_cap f c3 pp hTCap
      obtain ⟨_, s5, h5, sp5, c5⟩ := ctx_sub_mkt_totPnl f c4 pp hTp
      refine ⟨s5, ?_, StackStep.of_sp (StackStep.refl _ _) (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1)))), ?_⟩
      · unfold realizeWinnerPnl
        simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
        refine bind_step (fieldRun Market.realizedPool c.rm) (bind_step (fieldRun Market.totalPosPnl c.rm)
          (bind_step (fieldRun Market.status c.rm) ?_))
        simp only [hStN, Bool.false_eq_true, hPool, ↓reduceIte, realizeRemPnl, hFP, Bool.true_or]
        exact bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 (bind_step h5 rfl))))
      · simpa [realizeD, realizeM, realizeH, hFP] using c5
    · have hPoolF : (M.realizedPool >= M.totalPosPnl && M.totalPosPnl > 0) = false := Bool.eq_false_iff.mpr hPool
      have hFP : realizeFromPool M pp = false := by simp [realizeFromPool, Bool.and_assoc, hPoolF]
      by_cases hFr : (M.maxFrontBps > 0 && M.totalPosPnl > 0) = true
      · have hEnt : realizeEntersFront M pp = true := by simp [realizeEntersFront, hBne0, hStT, hPoolF, hFr]
        obtain ⟨hTot, hPay, hMulFit⟩ := hFit.2 hEnt
        obtain ⟨sCap, hCapRun, stCap, mCap⟩ : ∃ sCap,
            (if M.maxFrontBps.toUInt64 == BPS_DEN then pure (realizeNav M)
             else LeanSVM.Math.mulDiv64 (realizeNav M) M.maxFrontBps.toUInt64 BPS_DEN) s =
              .ok (realizeCapIns M) sCap ∧ StackStep s sCap 8 ∧ MemStackOr s sCap (fun _ => False) := by
          unfold realizeCapIns
          by_cases hDen : (M.maxFrontBps.toUInt64 == BPS_DEN) = true
          · simp only [hDen, ↓reduceIte]
            exact ⟨s, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
          · simp only [hDen, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨q, t, run, val, -, step, mem, -⟩ :=
              mulDiv64_succeeds_full (realizeNav M) M.maxFrontBps.toUInt64 BPS_DEN s (by decide) hMulFit room
            have hEq : q =
                UInt64.ofNat (floorMulDiv (realizeNav M).toNat M.maxFrontBps.toUInt64.toNat BPS_DEN.toNat) := by
              rw [← val]
              exact UInt64.ofNat_toNat.symm
            exact ⟨t, hEq ▸ run, step, fun x hx => mem x (fun h => hx (Or.inl h))⟩
        have cCap := c.stackOnly f mCap
        obtain ⟨t, hFrontRun, spT, cT⟩ := realizeFrontedPnl_general_exists f cCap pp (realizeAvailIns M) hTot
          (fun hGe hLe => hPay (by simp [realizeFromFront, hEnt, hGe, hLe]))
        have hFF : realizeFromFront M pp =
            ((M.realizedPool + realizeAvailIns M) >= M.totalPosPnl && pp <= M.totalPosPnl) := by
          simp [realizeFromFront, hEnt]
        refine ⟨t, ?_, StackStep.of_sp stCap spT, ?_⟩
        · unfold realizeWinnerPnl
          simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
          refine bind_step (fieldRun Market.realizedPool c.rm) (bind_step (fieldRun Market.totalPosPnl c.rm)
            (bind_step (fieldRun Market.status c.rm) ?_))
          simp only [hStN, Bool.false_eq_true, hPool, ↓reduceIte]
          refine bind_step (fieldRun Market.maxFrontBps c.rm) ?_
          simp only [hFr, ↓reduceIte]
          refine bind_step (fieldRun Market.insurance c.rm) (bind_step (fieldRun Market.insFronted c.rm) ?_)
          have hNav : (if M.insurance > 0xFFFFFFFFFFFFFFFF - M.insFronted then 0xFFFFFFFFFFFFFFFF
              else M.insurance + M.insFronted) = realizeNav M := rfl
          rw [hNav, ← TypedLiqPhases.ite_bind_solana]
          refine bind_step hCapRun ?_
          have hAv : (if realizeCapIns M > M.insFronted then
              let remCap := realizeCapIns M - M.insFronted
              if remCap < M.insurance then remCap else M.insurance else 0) = realizeAvailIns M := rfl
          rw [hAv]
          simpa [realizeRemPnl, hFP, hFF] using hFrontRun
        · simpa [realizeD, realizeM, realizeH, hFP, hFF] using cT
      · have hFrF : (M.maxFrontBps > 0 && M.totalPosPnl > 0) = false := Bool.eq_false_iff.mpr hFr
        have hFF : realizeFromFront M pp = false := by
          simp [realizeFromFront, realizeEntersFront, Bool.and_assoc, hFrF]
        refine ⟨s, ?_, StackStep.refl _ _, by simpa [realizeD, realizeM, realizeH, hFP, hFF] using c⟩
        unfold realizeWinnerPnl
        simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
        refine bind_step (fieldRun Market.realizedPool c.rm) (bind_step (fieldRun Market.totalPosPnl c.rm)
          (bind_step (fieldRun Market.status c.rm) ?_))
        simp only [hStN, Bool.false_eq_true, hPool, ↓reduceIte]
        refine bind_step (fieldRun Market.maxFrontBps c.rm) ?_
        simp only [hFr, Bool.false_eq_true, ↓reduceIte, realizeRemPnl, hFP, hFF, Bool.or_self]
        rfl
  · have hStN : (M.status != STATUS_ACTIVE) = true := bne_iff_ne.mpr hSt
    have hStF : (M.status == STATUS_ACTIVE) = false := beq_eq_false_iff_ne.mpr hSt
    have hFP : realizeFromPool M pp = false := by simp [realizeFromPool, hStF]
    have hFF : realizeFromFront M pp = false := by simp [realizeFromFront, realizeEntersFront, hStF]
    refine ⟨s, ?_, StackStep.refl _ _, by simpa [realizeD, realizeM, realizeH, hFP, hFF] using c⟩
    unfold realizeWinnerPnl
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
    refine bind_step (fieldRun Market.realizedPool c.rm) (bind_step (fieldRun Market.totalPosPnl c.rm)
      (bind_step (fieldRun Market.status c.rm) ?_))
    simp only [hStN, ↓reduceIte, realizeRemPnl, hFP, hFF, Bool.or_self, Bool.false_eq_true]
    rfl

end Percolator.Verify.TypedOp23SettledRealize

#print axioms Percolator.Verify.TypedOp23SettledRealize.realizeWinnerPnl_general_exists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledRealize."
