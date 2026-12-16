import Percolator.Verify.TypedResolvedSweepDust

/-!
# General `sweepResolvedDust` for All Authority Combinations (Issue #146 P1 #2)

Covers all 4 combinations of `insuranceAuth = 0 / ≠ 0` and `bufferAuth = 0 / ≠ 0` (and both
`rewardRecipient = 0 / ≠ 0`) in `Core.Kernels.sweepResolvedDust` under `SweepFits`.
-/

namespace Percolator.Verify.TypedResolvedSweepGeneral

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto
open ChainLiveness TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs
open AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit AbstractWindDownComplete
open AbstractWindDownMulti TypedGeneralLiveness AbstractWindDownZeroPnlSweep AbstractWindDownZeroPnlResolve
open TypedResolvedSweepHelpers TypedResolvedSweepDust

private theorem not_and_false_of_not {a b : Bool} (h : ¬ (a = false ∧ b = true)) :
    (!a && b) = false := by
  cases a
  · cases b
    · rfl
    · exact absurd ⟨rfl, rfl⟩ h
  · rfl

private theorem sweep_orph_ins_step {d m : Ptr} {sF : SvmState} {D : Dex} {M : Market}
    (hasIA hasRR : Bool) (dspan : SpanValid d Dex.size) (mspan : SpanValid m Market.size)
    (disj : ∀ x, inSpan d Dex.size x → inSpan m Market.size x → False)
    (hDF : Dex.read sF d = if hasIA = false ∧ hasRR = true
      then { D with totalResidual := D.totalResidual - M.realizedPool,
                    totalRewards := D.totalRewards + M.realizedPool }
      else { D with totalResidual := D.totalResidual - M.realizedPool,
                    totalInsurance := D.totalInsurance + M.realizedPool })
    (hMF : Market.read sF m = if hasIA = false ∧ hasRR = true
      then { M with realizedPool := 0, rewardAccrued := M.rewardAccrued + M.realizedPool, insFronted := 0 }
      else { M with realizedPool := 0, insurance := M.insurance + M.realizedPool, insFronted := 0 })
    (hP : M.totalPosPnl = 0) (hSt : M.status = STATUS_RESOLVED) (hf : SweepFits D M) :
    ∃ sB, (∀ (k : Unit → SolanaM Unit) {t}, k () sB = .ok () t →
      (if (!hasIA && hasRR) = true then do
        let orphanIns ← Market.get_insurance m
        if orphanIns > 0 then do
          Market.set_insurance m 0
          let _ ← Dex.sub_totalInsurance d orphanIns
          let _ ← Market.add_rewardAccrued m orphanIns
          let _ ← Dex.add_totalRewards d orphanIns
          k ()
        else k ()
      else k ()) sF = .ok () t) ∧
      (Market.read sB m).buffer = M.buffer ∧ (Dex.read sB d).totalBuffer = D.totalBuffer ∧
      (Market.read sB m).magic = M.magic ∧ (Market.read sB m).dex = M.dex ∧
      (Market.read sB m).status = STATUS_RESOLVED ∧ (Market.read sB m).totalPosPnl = 0 ∧
      (Market.read sB m).realizedPool = 0 ∧ (Market.read sB m).insFronted = 0 ∧
      (Dex.read sB d).magic = D.magic ∧
      (hasRR = true → (Market.read sB m).rewardAccrued.toNat + M.buffer.toNat < 2 ^ 64) ∧
      (hasRR = true → (Dex.read sB d).totalRewards.toNat + M.buffer.toNat < 2 ^ 64) ∧
      (hasRR = false → hasIA = true → (Market.read sB m).insurance.toNat + M.buffer.toNat < 2 ^ 64) ∧
      (hasRR = false → hasIA = true → (Dex.read sB d).totalInsurance.toNat + M.buffer.toNat < 2 ^ 64) ∧
      MemStackOr sF sB (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) := by
  obtain ⟨hRes, hInsLe, hBufLe, hSum, hTot⟩ := hf
  by_cases hC : hasIA = false ∧ hasRR = true
  · have hDFc : Dex.read sF d =
        { D with
          totalResidual := D.totalResidual - M.realizedPool
          totalRewards := D.totalRewards + M.realizedPool } := by rw [hDF, ite_eq_left hC]
    have hMFc : Market.read sF m =
        { M with
          realizedPool := 0
          rewardAccrued := M.rewardAccrued + M.realizedPool
          insFronted := 0 } := by rw [hMF, ite_eq_left hC]
    have hR1 : (M.rewardAccrued + M.realizedPool).toNat = M.rewardAccrued.toNat + M.realizedPool.toNat :=
      u64_add_toNat_lt (by omega)
    have hR2 : (D.totalRewards + M.realizedPool).toNat = D.totalRewards.toNat + M.realizedPool.toNat :=
      u64_add_toNat_lt (by omega)
    by_cases hposI : M.insurance > 0
    · let s1 := sF.writeU64 (m + Market.insuranceOff) 0
      obtain ⟨rd1, w1⟩ := Market.read_after_set_insurance m 0 sF s1 mspan rfl
      obtain ⟨hD1, mf1⟩ := dm_frame_m dspan mspan disj (by decide) w1
      have hM1 : Market.read s1 m =
          { M with
            realizedPool := 0
            insurance := 0
            rewardAccrued := M.rewardAccrued + M.realizedPool
            insFronted := 0 } := rd1.trans (by rw [hMFc])
      obtain ⟨_, s2, hk2⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
        (off := Dex.totalInsuranceOff) (delta := M.insurance) (s := s1) (by
          change M.insurance.toNat ≤ (Dex.read s1 d).totalInsurance.toNat
          rw [hD1, hDFc]
          exact hInsLe)
      obtain ⟨rd2, -, -, -, w2⟩ := Dex.read_after_sub_totalInsurance _ _ _ _ _ _ dspan hk2
      obtain ⟨hM2, mf2⟩ := dm_frame_d dspan mspan disj (by decide) w2
      have hD2 : Dex.read s2 d =
          { D with
            totalResidual := D.totalResidual - M.realizedPool
            totalInsurance := D.totalInsurance - M.insurance
            totalRewards := D.totalRewards + M.realizedPool } := rd2.trans (by rw [hD1, hDFc])
      have hFitM : (M.rewardAccrued + M.realizedPool).toNat + M.insurance.toNat < 2 ^ 64 := by
        rw [hR1]
        omega
      have hFitD : (D.totalRewards + M.realizedPool).toNat + M.insurance.toNat < 2 ^ 64 := by
        rw [hR2]
        omega
      obtain ⟨s3, hr3, hD3, hM3, mf3⟩ :=
        add_rew_pair (amt := M.insurance) dspan mspan disj hD2 (hM2.trans hM1) hFitM hFitD
      have hR3 : (M.rewardAccrued + M.realizedPool + M.insurance).toNat =
          M.rewardAccrued.toNat + M.realizedPool.toNat + M.insurance.toNat := by
        rw [u64_add_toNat_lt hFitM, hR1]
      have hR4 : (D.totalRewards + M.realizedPool + M.insurance).toNat =
          D.totalRewards.toNat + M.realizedPool.toNat + M.insurance.toNat := by
        rw [u64_add_toNat_lt hFitD, hR2]
      refine ⟨s3, fun k _ hk => ?_, by rw [hM3], by rw [hD3], by rw [hM3], by rw [hM3],
        by rw [hM3]
           exact hSt,
        by rw [hM3]
           exact hP,
        by rw [hM3], by rw [hM3], by rw [hD3],
        fun _ => by
          rw [hM3]
          dsimp only
          rw [hR3]
          omega,
        fun _ => by
          rw [hD3]
          dsimp only
          rw [hR4]
          omega,
        fun h => absurd hC.2 (by simp [h]), fun h => absurd hC.2 (by simp [h]),
        (mf1.trans_same mf2).trans_same mf3⟩
      simp only [hC.1, hC.2, Bool.not_false, Bool.and_self, ↓reduceIte]
      refine bind_step (fieldRun Market.insurance hMFc) ?_
      simp only [hposI, ↓reduceIte]
      exact bind_step rfl (bind_step hk2 (hr3 k hk))
    · refine ⟨sF, fun k _ hk => ?_, by rw [hMFc], by rw [hDFc], by rw [hMFc], by rw [hMFc],
        by rw [hMFc]
           exact hSt,
        by rw [hMFc]
           exact hP,
        by rw [hMFc], by rw [hMFc], by rw [hDFc],
        fun _ => by
          rw [hMFc]
          dsimp only
          rw [hR1]
          omega,
        fun _ => by
          rw [hDFc]
          dsimp only
          rw [hR2]
          omega,
        fun h => absurd hC.2 (by simp [h]), fun h => absurd hC.2 (by simp [h]), MemStackOr.refl _ _⟩
      simp only [hC.1, hC.2, Bool.not_false, Bool.and_self, ↓reduceIte]
      refine bind_step (fieldRun Market.insurance hMFc) ?_
      simp only [hposI, ↓reduceIte]
      exact hk
  · have hCondF : (!hasIA && hasRR) = false := not_and_false_of_not hC
    have hDFc : Dex.read sF d =
        { D with
          totalResidual := D.totalResidual - M.realizedPool
          totalInsurance := D.totalInsurance + M.realizedPool } := by rw [hDF, ite_eq_right hC]
    have hMFc : Market.read sF m =
        { M with
          realizedPool := 0
          insurance := M.insurance + M.realizedPool
          insFronted := 0 } := by rw [hMF, ite_eq_right hC]
    have hI1 : (M.insurance + M.realizedPool).toNat = M.insurance.toNat + M.realizedPool.toNat :=
      u64_add_toNat_lt (by omega)
    have hI2 : (D.totalInsurance + M.realizedPool).toNat = D.totalInsurance.toNat + M.realizedPool.toNat :=
      u64_add_toNat_lt (by omega)
    refine ⟨sF, fun k _ hk => ?_, by rw [hMFc], by rw [hDFc], by rw [hMFc], by rw [hMFc],
      by rw [hMFc]
         exact hSt,
      by rw [hMFc]
         exact hP,
      by rw [hMFc], by rw [hMFc], by rw [hDFc],
      fun _ => by
        rw [hMFc]
        dsimp only
        omega,
      fun _ => by
        rw [hDFc]
        dsimp only
        omega,
      fun _ _ => by
        rw [hMFc]
        dsimp only
        rw [hI1]
        omega,
      fun _ _ => by
        rw [hDFc]
        dsimp only
        rw [hI2]
        omega,
      MemStackOr.refl _ _⟩
    simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
    exact hk

/-- General `Core.Kernels.sweepResolvedDust` proof covering ALL 8 combinations of
    `(insuranceAuth = 0 / ≠ 0, bufferAuth = 0 / ≠ 0, rewardRecipient = 0 / ≠ 0)` under `SweepFits`. -/
theorem sweep_resolved_general {d m : Ptr} {s : SvmState} {D : Dex} {M : Market}
    (dspan : SpanValid d Dex.size) (mspan : SpanValid m Market.size)
    (disj : ∀ x, inSpan d Dex.size x → inSpan m Market.size x → False)
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hP : M.totalPosPnl = 0) (hSt : M.status = STATUS_RESOLVED) (hf : SweepFits D M) :
    ∃ s', Core.Kernels.sweepResolvedDust d m s = .ok () s' ∧
      (Dex.read s' d).magic = D.magic ∧
      (Market.read s' m).magic = M.magic ∧ (Market.read s' m).dex = M.dex ∧
      (Market.read s' m).status = STATUS_RESOLVED ∧ (Market.read s' m).totalPosPnl = 0 ∧
      (Market.read s' m).realizedPool = 0 ∧ (Market.read s' m).insFronted = 0 ∧
      MemStackOr s s' (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) := by
  have hMain : ∀ (bIA bRR : Bool),
      let k : Unit → SolanaM Unit := fun _ => do
        let __do_lift ← Market.get_status m
        if (__do_lift == STATUS_RESOLVED) = true then do
          Market.set_insFronted m 0
          if (!!bIA && !bRR) = true then do
            let orphanIns ← Market.get_insurance m
            if orphanIns > 0 then do
              Market.set_insurance m 0
              let _ ← Dex.sub_totalInsurance d orphanIns
              let _ ← Market.add_rewardAccrued m orphanIns
              let _ ← Dex.add_totalRewards d orphanIns
              sweepBufProg d m (!bIA) (!bRR)
            else sweepBufProg d m (!bIA) (!bRR)
          else sweepBufProg d m (!bIA) (!bRR)
        else pure ()
      ∃ s',
        (if M.realizedPool > 0 then do
            Market.set_realizedPool m 0
            let _ ← Dex.sub_totalResidual d M.realizedPool
            if (!bIA) = true then do
              let _ ← Market.add_insurance m M.realizedPool
              let _ ← Dex.add_totalInsurance d M.realizedPool
              k ()
            else if (!bRR) = true then do
              let _ ← Market.add_rewardAccrued m M.realizedPool
              let _ ← Dex.add_totalRewards d M.realizedPool
              k ()
            else do
              let _ ← Market.add_insurance m M.realizedPool
              let _ ← Dex.add_totalInsurance d M.realizedPool
              k ()
          else k ()) s = .ok () s' ∧
        (Dex.read s' d).magic = D.magic ∧
        (Market.read s' m).magic = M.magic ∧ (Market.read s' m).dex = M.dex ∧
        (Market.read s' m).status = STATUS_RESOLVED ∧ (Market.read s' m).totalPosPnl = 0 ∧
        (Market.read s' m).realizedPool = 0 ∧ (Market.read s' m).insFronted = 0 ∧
        MemStackOr s s' (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) := by
    intro bIA bRR k
    obtain ⟨sA, hDustRun, hDA, hMA, mfA⟩ := sweep_dust_step (!bIA) (!bRR) dspan mspan disj hD hM hf
    let sF := sA.writeU64 (m + Market.insFrontedOff) 0
    obtain ⟨rdF, wF⟩ := Market.read_after_set_insFronted m 0 sA sF mspan rfl
    obtain ⟨hDF, mfF⟩ := dm_frame_m dspan mspan disj (by decide) wF
    have hStA : (Market.read sA m).status = STATUS_RESOLVED := by
      rw [hMA]
      split
      · exact hSt
      · exact hSt
    have hMF : Market.read sF m = if (!bIA) = false ∧ (!bRR) = true
        then { M with realizedPool := 0, rewardAccrued := M.rewardAccrued + M.realizedPool, insFronted := 0 }
        else { M with realizedPool := 0, insurance := M.insurance + M.realizedPool, insFronted := 0 } := by
      rw [rdF, hMA]
      split
      · rfl
      · rfl
    obtain ⟨sB, hOrphRun, hBufM, hBufD, hMagM, hDexM, hStB, hTpB, hRpB, hIfB, hMagD,
      hR1, hR2, hI1, hI2, mfB⟩ :=
      sweep_orph_ins_step (!bIA) (!bRR) dspan mspan disj (hDF.trans hDA) hMF hP hSt hf
    obtain ⟨sC, hBufRun, hMagD', hMagM', hDexM', hStC, hTpC, hRpC, hIfC, mfC⟩ :=
      sweep_buf_step (!bIA) (!bRR) dspan mspan disj rfl rfl
        (hBufM.symm ▸ hBufD.symm ▸ hf.2.2.1)
        (fun h => hBufM.symm ▸ hR1 h) (fun h => hBufM.symm ▸ hR2 h)
        (fun h1 h2 => hBufM.symm ▸ hI1 h1 h2) (fun h1 h2 => hBufM.symm ▸ hI2 h1 h2)
    refine ⟨sC, ?_, hMagD'.trans hMagD, hMagM'.trans hMagM, hDexM'.trans hDexM,
      hStC.trans hStB, hTpC.trans hTpB, hRpC.trans hRpB, hIfC.trans hIfB,
      ((mfA.trans_same mfF).trans_same mfB).trans_same mfC⟩
    refine hDustRun k ?_
    dsimp only [k]
    refine bind_step (fieldRun Market.status (rfl : Market.read sA m = Market.read sA m)) ?_
    rw [hStA, ite_eq_left (by decide)]
    exact bind_step rfl (hOrphRun (fun _ => sweepBufProg d m (!bIA) (!bRR)) hBufRun)
  obtain ⟨sC, hRun, hRest⟩ := hMain
    (decide (readPubkey s (Market.ptr_insuranceAuth m) = Pubkey.zero))
    (decide (readPubkey s (Market.ptr_rewardRecipient m) = Pubkey.zero))
  refine ⟨sC, ?_, hRest⟩
  unfold Core.Kernels.sweepResolvedDust
  refine bind_step (fieldRun Market.totalPosPnl hM) ?_
  rw [hP, ite_eq_left (by decide)]
  exact bind_step (pubkeyIsZero_eq _ _) (bind_step (pubkeyIsZero_eq _ _)
    (bind_step (fieldRun Market.realizedPool hM) hRun))

#print axioms sweep_resolved_general

end Percolator.Verify.TypedResolvedSweepGeneral

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolvedSweepGeneral."
