import Percolator.Verify.AbstractIncSafetyData

/-!
# Concrete Pre-Claim Trace Steps (`InitEpochPool → slotTick → SubmitReceipt → slotTick`)

Executes Op 1 (`InitEpochPool`), slot tick `100 → 200`, Op 2 (`SubmitReceipt`), and slot tick
`200 → 260` on concrete chains `witnessIncChain0 → witnessChain1 → witnessChain2 → witnessChain3
→ witnessChain4`, yielding `witnessInc_trace_c4 : CompiledIncTrace witnessIncCfg witnessIncChain0 witnessChain4`.
-/

namespace Percolator.Verify.AbstractIncSafetySteps

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDispatchStep
open Percolator.Verify.TypedIncWitnessFixture Percolator.Verify.AbstractIncSafetyData

private def initMetas : List TxAccMeta :=
  initPoolMetas witnessIncCfg.cfgKey witnessIncTarget witnessIncPool0

private def subMetas : List TxAccMeta :=
  submitMetas witnessIncCfg.cfgKey witnessIncTarget witnessIncPool0 witnessIncChk
    witnessIncReceipt witnessIncOwner

private theorem step1_check :
    checkIncDispatch witnessIncChain0 initMetas [] (initPoolIx 0) [pool1Acct] = true := by
  decide +kernel

private theorem step1_bounds : AgaveTxBounds witnessIncChain0 initMetas [] (initPoolIx 0) :=
  agaveTxBounds_of_slot_sizes (by decide) (by decide) fun m hm => by
    simp only [initMetas, initPoolMetas, mkMetas, List.map, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    all_goals decide +kernel

private theorem step1_ro (k : Pubkey)
    (hk : ([pool1Acct] : List ChainAcct).find? (fun a => a.key == k) = none) :
    metaIsWritable initMetas k = false := by
  have hNe : witnessIncPool0 ≠ k := by
    intro hEq
    subst hEq
    simp [pool1Acct] at hk
  unfold metaIsWritable initMetas initPoolMetas mkMetas
  simp [List.any_cons, List.any_nil, hNe]

/-- Compiled Op 1 (`InitEpochPool`) step: `witnessIncChain0 → witnessChain1`. -/
theorem step1_compiled : CompiledIncStep witnessIncCfg witnessIncChain0 witnessChain1 := by
  obtain ⟨_, _, _, hStep⟩ := compiled_incDispatch_of_check step1_bounds (by decide) rfl step1_ro
    step1_check
  exact hStep

private theorem step3_check :
    checkIncDispatch witnessChain2 subMetas [witnessIncOwner] (submitIx 0)
      [pool3Acct, chk3Acct] = true := by
  decide +kernel

private theorem step3_bounds :
    AgaveTxBounds witnessChain2 subMetas [witnessIncOwner] (submitIx 0) :=
  agaveTxBounds_of_slot_sizes (by decide) (by decide) fun m hm => by
    simp only [subMetas, submitMetas, mkMetas, List.map, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem step3_ro (k : Pubkey)
    (hk : ([pool3Acct, chk3Acct] : List ChainAcct).find? (fun a => a.key == k) = none) :
    metaIsWritable subMetas k = false := by
  have hNeP : witnessIncPool0 ≠ k := by
    intro hEq
    subst hEq
    simp [pool3Acct] at hk
  have hNeK : witnessIncChk ≠ k := by
    intro hEq
    subst hEq
    simp [chk3Acct] at hk
  unfold metaIsWritable subMetas submitMetas mkMetas
  simp [List.any_cons, List.any_nil, hNeP, hNeK]

/-- Compiled Op 2 (`SubmitReceipt`) step: `witnessChain2 → witnessChain3`. -/
theorem step3_compiled : CompiledIncStep witnessIncCfg witnessChain2 witnessChain3 := by
  obtain ⟨_, _, _, hStep⟩ := compiled_incDispatch_of_check step3_bounds (by decide) rfl step3_ro
    step3_check
  exact hStep

/-- 4-step compiled trace prefix reaching `witnessChain4` (`slot = 260`, `totalScore = 1000`). -/
theorem witnessInc_trace_c4 : CompiledIncTrace witnessIncCfg witnessIncChain0 witnessChain4 :=
  CompiledIncTrace.step
    (CompiledIncTrace.step
      (CompiledIncTrace.step
        (CompiledIncTrace.step (CompiledIncTrace.genesis witnessInc_genesis) step1_compiled)
        (CompiledIncStep.slotTick 200 (show (100 : UInt64) ≤ 200 from by decide)))
      step3_compiled)
    (CompiledIncStep.slotTick 260 (show (200 : UInt64) ≤ 260 from by decide))

end Percolator.Verify.AbstractIncSafetySteps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncSafetySteps."
