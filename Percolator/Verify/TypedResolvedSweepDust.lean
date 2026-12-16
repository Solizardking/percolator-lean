import Percolator.Verify.TypedResolvedSweepHelpers

/-!
# General `sweepResolvedDust` Dust-Sweep Step (Issue #146 P1 #2)

Helper `sweep_dust_step` handling the `dust > 0` branch of `Core.Kernels.sweepResolvedDust` across
all `(hasIA, hasRR)` authority combinations.
-/

namespace Percolator.Verify.TypedResolvedSweepDust

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto
open ChainLiveness TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs
open AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit AbstractWindDownComplete
open AbstractWindDownMulti TypedGeneralLiveness AbstractWindDownZeroPnlSweep AbstractWindDownZeroPnlResolve
open TypedResolvedSweepHelpers

theorem sweep_dust_step {d m : Ptr} {s : SvmState} {D : Dex} {M : Market}
    (hasIA hasRR : Bool) (dspan : SpanValid d Dex.size) (mspan : SpanValid m Market.size)
    (disj : ∀ x, inSpan d Dex.size x → inSpan m Market.size x → False)
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hf : SweepFits D M) :
    ∃ sA, (∀ (k : Unit → SolanaM Unit) {t}, k () sA = .ok () t →
      (if M.realizedPool > 0 then do
        Market.set_realizedPool m 0
        let _ ← Dex.sub_totalResidual d M.realizedPool
        if hasIA = true then do
          let _ ← Market.add_insurance m M.realizedPool
          let _ ← Dex.add_totalInsurance d M.realizedPool
          k ()
        else if hasRR = true then do
          let _ ← Market.add_rewardAccrued m M.realizedPool
          let _ ← Dex.add_totalRewards d M.realizedPool
          k ()
        else do
          let _ ← Market.add_insurance m M.realizedPool
          let _ ← Dex.add_totalInsurance d M.realizedPool
          k ()
      else k ()) s = .ok () t) ∧
      (Dex.read sA d = if hasIA = false ∧ hasRR = true
        then { D with totalResidual := D.totalResidual - M.realizedPool,
                      totalRewards := D.totalRewards + M.realizedPool }
        else { D with totalResidual := D.totalResidual - M.realizedPool,
                      totalInsurance := D.totalInsurance + M.realizedPool }) ∧
      (Market.read sA m = if hasIA = false ∧ hasRR = true
        then { M with realizedPool := 0, rewardAccrued := M.rewardAccrued + M.realizedPool }
        else { M with realizedPool := 0, insurance := M.insurance + M.realizedPool }) ∧
      MemStackOr s sA (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) := by
  obtain ⟨hRes, hInsLe, hBufLe, hSum, hTot⟩ := hf
  by_cases hpos : M.realizedPool > 0
  · let s1 := s.writeU64 (m + Market.realizedPoolOff) 0
    obtain ⟨rd1, w1⟩ := Market.read_after_set_realizedPool m 0 s s1 mspan rfl
    obtain ⟨hD1, mf1⟩ := dm_frame_m dspan mspan disj (by decide) w1
    have hM1 : Market.read s1 m = { M with realizedPool := 0 } := rd1.trans (hM ▸ rfl)
    obtain ⟨_, s2, hk2⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
      (off := Dex.totalResidualOff) (delta := M.realizedPool) (s := s1) (by
        change M.realizedPool.toNat ≤ (Dex.read s1 d).totalResidual.toNat
        rw [hD1, hD]
        exact hRes)
    obtain ⟨rd2, -, -, -, w2⟩ := Dex.read_after_sub_totalResidual _ _ _ _ _ _ dspan hk2
    obtain ⟨hM2, mf2⟩ := dm_frame_d dspan mspan disj (by decide) w2
    have hD2 : Dex.read s2 d = { D with totalResidual := D.totalResidual - M.realizedPool } :=
      rd2.trans (by rw [hD1, hD])
    by_cases hC : hasIA = false ∧ hasRR = true
    · obtain ⟨s3, hr3, hD3, hM3, mf3⟩ :=
        add_rew_pair (amt := M.realizedPool) dspan mspan disj hD2 (hM2.trans hM1)
          (by dsimp only
              omega)
          (by dsimp only
              omega)
      refine ⟨s3, fun k _ hk => ?_, by simp [hC, hD3], by simp [hC, hM3], (mf1.trans_same mf2).trans_same mf3⟩
      simp only [hpos, ↓reduceIte, hC.1, hC.2, Bool.false_eq_true]
      exact bind_step rfl (bind_step hk2 (hr3 k hk))
    · obtain ⟨s3, hr3, hD3, hM3, mf3⟩ :=
        add_ins_pair (amt := M.realizedPool) dspan mspan disj hD2 (hM2.trans hM1)
          (by dsimp only
              omega)
          (by dsimp only
              omega)
      refine ⟨s3, fun k _ hk => ?_, by simp [hC, hD3], by simp [hC, hM3], (mf1.trans_same mf2).trans_same mf3⟩
      simp only [hpos, ↓reduceIte]
      by_cases hIA : hasIA = true
      · simp only [hIA, ↓reduceIte]
        exact bind_step rfl (bind_step hk2 (hr3 k hk))
      · have hIAf : hasIA = false := Bool.eq_false_iff.mpr hIA
        have hRRf : hasRR = false := Bool.eq_false_iff.mpr fun h => hC ⟨hIAf, h⟩
        simp only [hIAf, hRRf, Bool.false_eq_true, ↓reduceIte]
        exact bind_step rfl (bind_step hk2 (hr3 k hk))
  · have h0 : M.realizedPool = 0 := u64_zero_of_not_pos' hpos
    refine ⟨s, fun k _ hk => ?_, ?_, ?_, MemStackOr.refl _ _⟩
    · simp only [hpos, ↓reduceIte]
      exact hk
    · split
      · rw [hD, h0]
        simp
      · rw [hD, h0]
        simp
    · split
      · rw [hM, h0]
        cases M
        simp_all
      · rw [hM, h0]
        cases M
        simp_all

#print axioms sweep_dust_step

end Percolator.Verify.TypedResolvedSweepDust

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolvedSweepDust."
