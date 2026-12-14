import Percolator.Verify.TypedInsNoDilutionWitnessSteps

/-!
Compiled ground executions for Steps 5–6 of the Issue #149 concrete multi-step witness:
- Step 5: LP B Op 2 `bufWithdraw(1)` on `witBufPool` + `ndBufRecB` (`totalShares: 1000 → 999`,
  `ndBufRecB.shares: 50 → 49`, `slot = 10`).
- Step 6: LP C Op 3 `CloseReceipt` on `ndRecC` + `ndOwnerC` (`magic → MAGIC_CLOSED`, `slot = 10`).
Proves `ndChain6` agrees identically with `witChain0` on all 10 keys of `witMetas` and `slot = 10`,
so Step 7 (`Op 1 insDeposit(100)`) reuses `wit_dispatch_ok` verbatim!
-/
namespace Percolator.Verify.TypedInsNoDilutionWitnessStepsB

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticPoolWitnessSetup
open Percolator.Verify.TypedInsNoDilutionWitnessSetup
open Percolator.Verify.TypedInsNoDilutionWitnessSteps

-- Step 5: Op 2 bufWithdraw(1) on ndChain4 (slot = 10, totalShares: 1000 → 999, payout = 0)
def ndS5 : SvmState :=
  serializeLinkedCoreTx concreteTypedWorld.progId ndChainQ10 ndMetasBufWd [witUserKey]
    ndIxBufWd witModId witCpi

def ndPost5 : SvmState :=
  match InsuranceModule.dispatch ACC_MEM_LO ndS5 with | .ok _ p => p | .err _ p => p

theorem ndStep5_disp_flat : InsuranceModule.dispatch ACC_MEM_LO ndS5 = .ok () ndPost5 :=
  eval_dispatch_ok ndS5 (by decide +kernel)

theorem ndStep5_bounds_flat : AgaveTxBounds ndChainQ10 ndMetasBufWd [witUserKey] ndIxBufWd := by
  refine ⟨by decide, fun m hm => ?_, by decide +kernel⟩
  simp only [ndMetasBufWd, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

def ndChain5 : AccountDb := commitTx ndChain4 ndMetasBufWd [witUserKey] ndPost5

theorem ndStep5_disp :
    InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx concreteTypedWorld.progId ndChain4 ndMetasBufWd [witUserKey]
        ndIxBufWd witModId witCpi) = .ok () ndPost5 := by
  rw [serializeLinkedCoreTx_eq_of_accts_eq (c1 := ndChain4) (c2 := ndChainQ10) rfl rfl rfl rfl rfl rfl
    (fun m _ => ndChain3_accts_eq m.key)]
  exact ndStep5_disp_flat

theorem ndStep5_bounds : AgaveTxBounds ndChain4 ndMetasBufWd [witUserKey] ndIxBufWd :=
  agaveTxBounds_of_accts_eq (c1 := ndChain4) (c2 := ndChainQ10)
    (fun m _ => (show ndChain4.accts m.key = ndChain3.accts m.key from rfl).trans
      (ndChain3_accts_eq m.key))
    ndStep5_bounds_flat

theorem ndChain5_accts_eq (k : Pubkey) : ndChain5.accts k = ndChainW10.accts k := by
  have hSp : txAccSpecs ndChain4 ndMetasBufWd [witUserKey] =
      txAccSpecs ndChainQ10 ndMetasBufWd [witUserKey] :=
    txAccSpecs_eq_of_accts_eq (fun m _ => ndChain3_accts_eq m.key)
  by_cases hP : k = witBufPool
  · subst hP
    have hNd : ((txAccSpecs ndChain4 ndMetasBufWd [witUserKey])[0]'(by decide)).isDup = false := by
      have h0 : ((txAccSpecs ndChainQ10 ndMetasBufWd [witUserKey])[0]'(by decide)).isDup = false := by
        decide +kernel
      simpa only [hSp] using h0
    have hAt := commitTx_writable_at_slot ndChain4 ndMetasBufWd [witUserKey] ndPost5
      (k := witBufPool) (j := 0) (by decide) (by decide) rfl hNd
    have hEx : (ndChain4.acctOrEmpty witBufPool).executable = false := by
      unfold Chain.acctOrEmpty
      rw [show ndChain4.accts witBufPool = ndChain3.accts witBufPool from rfl,
        ndChain3_accts_eq witBufPool]
      rfl
    have hEq : readChainAcctFromSlot ndPost5 witBufPool
        (accPtr ACC_MEM_LO (txAccSpecs ndChainQ10 ndMetasBufWd [witUserKey]) 0) false =
        ndBufPoolAcct1 :=
      chainAcct_eq_of_beq (by decide +kernel)
    rw [ndChain5, hAt, hSp, hEx, hEq]
    rfl
  · by_cases hR : k = ndBufRecB
    · subst hR
      have hNd : ((txAccSpecs ndChain4 ndMetasBufWd [witUserKey])[1]'(by decide)).isDup = false := by
        have h0 : ((txAccSpecs ndChainQ10 ndMetasBufWd [witUserKey])[1]'(by decide)).isDup = false := by
          decide +kernel
        simpa only [hSp] using h0
      have hAt := commitTx_writable_at_slot ndChain4 ndMetasBufWd [witUserKey] ndPost5
        (k := ndBufRecB) (j := 1) (by decide) (by decide) rfl hNd
      have hEx : (ndChain4.acctOrEmpty ndBufRecB).executable = false := by
        unfold Chain.acctOrEmpty
        rw [show ndChain4.accts ndBufRecB = ndChain3.accts ndBufRecB from rfl,
          ndChain3_accts_eq ndBufRecB]
        rfl
      have hEq : readChainAcctFromSlot ndPost5 ndBufRecB
          (accPtr ACC_MEM_LO (txAccSpecs ndChainQ10 ndMetasBufWd [witUserKey]) 1) false =
          ndBufRecBAcctW :=
        chainAcct_eq_of_beq (by decide +kernel)
      rw [ndChain5, hAt, hSp, hEx, hEq]
      rfl
    · have hRO : metaIsWritable ndMetasBufWd k = false := by
        unfold ndMetasBufWd metaIsWritable
        simp only [List.any_cons, List.any_nil, Bool.and_false, Bool.and_true, Bool.or_false,
          beq_eq_false_iff_ne.mpr (Ne.symm hP), beq_eq_false_iff_ne.mpr (Ne.symm hR)]
      rw [ndChain5, commitTx_readOnly_eq ndChain4 ndMetasBufWd [witUserKey] ndPost5 hRO,
        show ndChain4.accts k = ndChain3.accts k from rfl, ndChain3_accts_eq k]
      change (if k == ndBufRecB then some ndBufRecBAcctQ else ndChain0.accts k) =
        (if k == witBufPool then some ndBufPoolAcct1
          else if k == ndBufRecB then some ndBufRecBAcctW else ndChain0.accts k)
      simp only [beq_eq_false_iff_ne.mpr hP, beq_eq_false_iff_ne.mpr hR,
        Bool.false_eq_true, ↓reduceIte]

-- Step 6: Op 3 CloseReceipt on ndChain5 (ndRecC + ndOwnerC, slot = 10)
def ndS6 : SvmState :=
  serializeLinkedCoreTx concreteTypedWorld.progId ndChainW10 ndMetasClose [ndOwnerC]
    ndIxClose witModId witCpi

def ndPost6 : SvmState :=
  match InsuranceModule.dispatch ACC_MEM_LO ndS6 with | .ok _ p => p | .err _ p => p

theorem ndStep6_disp_flat : InsuranceModule.dispatch ACC_MEM_LO ndS6 = .ok () ndPost6 :=
  eval_dispatch_ok ndS6 (by decide +kernel)

theorem ndStep6_bounds_flat : AgaveTxBounds ndChainW10 ndMetasClose [ndOwnerC] ndIxClose := by
  refine ⟨by decide, fun m hm => ?_, by decide +kernel⟩
  simp only [ndMetasClose, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  all_goals decide +kernel

def ndChain6 : AccountDb := commitTx ndChain5 ndMetasClose [ndOwnerC] ndPost6

theorem ndStep6_disp :
    InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx concreteTypedWorld.progId ndChain5 ndMetasClose [ndOwnerC]
        ndIxClose witModId witCpi) = .ok () ndPost6 := by
  rw [serializeLinkedCoreTx_eq_of_accts_eq (c1 := ndChain5) (c2 := ndChainW10) rfl rfl rfl rfl rfl rfl
    (fun m _ => ndChain5_accts_eq m.key)]
  exact ndStep6_disp_flat

theorem ndStep6_bounds : AgaveTxBounds ndChain5 ndMetasClose [ndOwnerC] ndIxClose :=
  agaveTxBounds_of_accts_eq (fun m _ => ndChain5_accts_eq m.key) ndStep6_bounds_flat

theorem ndChain6_accts_witMetas (m : TxAccMeta) (hm : m ∈ witMetas) :
    ndChain6.accts m.key = witChain0.accts m.key := by
  have hNeC : m.key ≠ ndRecC ∧ m.key ≠ ndOwnerC ∧ m.key ≠ witBufPool ∧ m.key ≠ ndBufRecB ∧
      m.key ≠ ndInsRecA ∧ m.key ≠ ndBufRecA := by
    simp only [witMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  have hRO6 : metaIsWritable ndMetasClose m.key = false := by
    unfold ndMetasClose metaIsWritable
    simp only [List.any_cons, List.any_nil, Bool.and_true, Bool.or_false,
      beq_eq_false_iff_ne.mpr (Ne.symm hNeC.1), beq_eq_false_iff_ne.mpr (Ne.symm hNeC.2.1)]
  rw [ndChain6, commitTx_readOnly_eq ndChain5 ndMetasClose [ndOwnerC] ndPost6 hRO6,
    ndChain5_accts_eq m.key]
  change (if m.key == witBufPool then some ndBufPoolAcct1
    else if m.key == ndBufRecB then some ndBufRecBAcctW else ndChain0.accts m.key) =
    witChain0.accts m.key
  simp only [beq_eq_false_iff_ne.mpr hNeC.2.2.1, beq_eq_false_iff_ne.mpr hNeC.2.2.2.1,
    Bool.false_eq_true, ↓reduceIte]
  exact ndAccts0_eq_wit m.key hNeC.2.2.1 hNeC.2.2.2.2.1 hNeC.2.2.2.2.2 hNeC.2.2.2.1
    hNeC.2.1 hNeC.1

theorem ndChain6_recC_closed :
    ∃ a, ndChain6.accts ndRecC = some a ∧ byteArrayReadU32 a.data 0 = MAGIC_CLOSED := by
  have hSp : txAccSpecs ndChain5 ndMetasClose [ndOwnerC] =
      txAccSpecs ndChainW10 ndMetasClose [ndOwnerC] :=
    txAccSpecs_eq_of_accts_eq (fun m _ => ndChain5_accts_eq m.key)
  have hNd : ((txAccSpecs ndChain5 ndMetasClose [ndOwnerC])[0]'(by decide)).isDup = false := by
    have h0 : ((txAccSpecs ndChainW10 ndMetasClose [ndOwnerC])[0]'(by decide)).isDup = false := by
      decide +kernel
    simpa only [hSp] using h0
  have hAt := commitTx_writable_at_slot ndChain5 ndMetasClose [ndOwnerC] ndPost6
    (k := ndRecC) (j := 0) (by decide) (by decide) rfl hNd
  refine ⟨_, hAt, ?_⟩
  simp only [readChainAcctFromSlot, hSp]
  decide +kernel

#print axioms ndStep5_disp
#print axioms ndStep6_disp
#print axioms ndChain6_accts_witMetas
#print axioms ndChain6_recC_closed
end Percolator.Verify.TypedInsNoDilutionWitnessStepsB
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsNoDilutionWitnessStepsB."
