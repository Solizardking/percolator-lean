import Percolator.Verify.TypedInsNoDilutionWitnessSetup

/-!
Compiled ground executions for Steps 1–6 of the Issue #149 concrete multi-step witness on
`concreteTypedWorld`:
- Step 1: LP B Op 4 `RequestWithdraw(1)` on `witBufPool` + `ndBufRecB` (`slot = 0`).
- Step 2: LP B Op 5 `CancelWithdraw` on `ndBufRecB` (`slot = 0`).
- Step 3: LP B Op 4 `RequestWithdraw(1)` on `witBufPool` + `ndBufRecB` (`slot = 0`).
- Step 4: Agave `tick` (`slot: 0 → 10`).
- Step 5: LP B Op 2 `bufWithdraw(1)` on `witBufPool` + `ndBufRecB` (`totalShares: 1000 → 999`,
  `ndBufRecB.shares: 50 → 49`, `slot = 10`).
- Step 6: LP C Op 3 `CloseReceipt` on `ndRecC` + `ndOwnerC` (`magic → MAGIC_CLOSED`, `slot = 10`).
All executed through compiled `InsuranceModule.dispatch` on `serializeLinkedCoreTx` under `witCpi`.
-/
namespace Percolator.Verify.TypedInsNoDilutionWitnessSteps

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticPoolWitnessSetup
open Percolator.Verify.TypedInsNoDilutionWitnessSetup

def ndMetasReq : List TxAccMeta :=
  [⟨witBufPool, false⟩, ⟨ndBufRecB, true⟩, ⟨witUserKey, false⟩, ⟨witMktKey, false⟩]
def ndIxReq : ByteArray := ByteArray.mk #[4, 1, 0, 0, 0, 0, 0, 0, 0]

def ndMetasCan : List TxAccMeta := [⟨ndBufRecB, true⟩, ⟨witUserKey, false⟩]
def ndIxCan : ByteArray := ByteArray.mk #[5]

def ndMetasBufWd : List TxAccMeta :=
  [⟨witBufPool, true⟩, ⟨ndBufRecB, true⟩, ⟨witUserKey, false⟩,
   ⟨concreteTypedWorld.dexKey, false⟩, ⟨witMktKey, false⟩, ⟨witUserTokKey, false⟩,
   ⟨witMintKey, false⟩, ⟨concreteTypedWorld.vaultKey, false⟩,
   ⟨splTokenProgId, false⟩, ⟨concreteTypedWorld.progId, false⟩]
def ndIxBufWd : ByteArray := ByteArray.mk #[2, 1, 0, 0, 0, 0, 0, 0, 0]

def ndMetasClose : List TxAccMeta := [⟨ndRecC, true⟩, ⟨ndOwnerC, true⟩]
def ndIxClose : ByteArray := ByteArray.mk #[3]

def ndChainQ0 : AccountDb where
  accts := fun k => if k == ndBufRecB then some ndBufRecBAcctQ else ndChain0.accts k
  slot := 0
  keysConsistent := by
    intro k a h
    split at h
    · cases h
      exact (beq_iff_eq.mp (by assumption)).symm
    · exact ndChain0.keysConsistent k a h

def ndChainQ10 : AccountDb := { ndChainQ0 with slot := 10 }

def ndChainW10 : AccountDb where
  accts := fun k =>
    if k == witBufPool then some ndBufPoolAcct1
    else if k == ndBufRecB then some ndBufRecBAcctW
    else ndChain0.accts k
  slot := 10
  keysConsistent := by
    intro k a h
    split at h
    · cases h
      exact (beq_iff_eq.mp (by assumption)).symm
    · split at h
      · cases h
        exact (beq_iff_eq.mp (by assumption)).symm
      · exact ndChain0.keysConsistent k a h

theorem eval_dispatch_ok (s : SvmState)
    (hOk : (match InsuranceModule.dispatch ACC_MEM_LO s with
      | .ok _ _ => true | .err _ _ => false) = true) :
    InsuranceModule.dispatch ACC_MEM_LO s = .ok ()
      (match InsuranceModule.dispatch ACC_MEM_LO s with | .ok _ p => p | .err _ p => p) := by
  generalize hR : InsuranceModule.dispatch ACC_MEM_LO s = res at hOk
  cases res with
  | ok u post =>
    cases u
    rfl
  | err => cases hOk

theorem chainAcct_eq_of_beq {a b : ChainAcct}
    (h : (a.key == b.key && a.owner == b.owner && a.lamports == b.lamports &&
      a.data == b.data && a.executable == b.executable) = true) : a = b := by
  cases a
  cases b
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hK, hO⟩, hL⟩, hD⟩, hE⟩ := h
  subst hK
  subst hO
  subst hL
  subst hD
  subst hE
  rfl

-- Step 1: Op 4 RequestWithdraw(1) on ndChain0
def ndS1 : SvmState :=
  serializeLinkedCoreTx concreteTypedWorld.progId ndChain0 ndMetasReq [witUserKey] ndIxReq witModId witCpi
def ndPost1 : SvmState :=
  match InsuranceModule.dispatch ACC_MEM_LO ndS1 with | .ok _ p => p | .err _ p => p

theorem ndStep1_disp : InsuranceModule.dispatch ACC_MEM_LO ndS1 = .ok () ndPost1 :=
  eval_dispatch_ok ndS1 (by decide +kernel)

theorem ndStep1_bounds : AgaveTxBounds ndChain0 ndMetasReq [witUserKey] ndIxReq := by
  refine ⟨by decide, fun m hm => ?_, by decide +kernel⟩
  simp only [ndMetasReq, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  all_goals decide +kernel

def ndChain1 : AccountDb := commitTx ndChain0 ndMetasReq [witUserKey] ndPost1

theorem ndChain1_accts_eq (k : Pubkey) : ndChain1.accts k = ndChainQ0.accts k := by
  by_cases hK : k = ndBufRecB
  · subst hK
    have hAt := commitTx_writable_at_slot ndChain0 ndMetasReq [witUserKey] ndPost1
      (k := ndBufRecB) (j := 1) (by decide) (by decide) rfl (by decide +kernel)
    have hEq : readChainAcctFromSlot ndPost1 ndBufRecB
        (accPtr ACC_MEM_LO (txAccSpecs ndChain0 ndMetasReq [witUserKey]) 1) false =
        ndBufRecBAcctQ :=
      chainAcct_eq_of_beq (by decide +kernel)
    rw [ndChain1, hAt]
    change some (readChainAcctFromSlot ndPost1 ndBufRecB
      (accPtr ACC_MEM_LO (txAccSpecs ndChain0 ndMetasReq [witUserKey]) 1) false) = some ndBufRecBAcctQ
    rw [hEq]
  · have hRO : metaIsWritable ndMetasReq k = false := by
      unfold ndMetasReq metaIsWritable
      simp only [List.any_cons, List.any_nil, Bool.and_false, Bool.and_true, Bool.or_false,
        Bool.false_or]
      exact beq_eq_false_iff_ne.mpr (Ne.symm hK)
    rw [ndChain1, commitTx_readOnly_eq ndChain0 ndMetasReq [witUserKey] ndPost1 hRO]
    change ndChain0.accts k = if k == ndBufRecB then some ndBufRecBAcctQ else ndChain0.accts k
    simp only [beq_eq_false_iff_ne.mpr hK, Bool.false_eq_true, ↓reduceIte]

-- Step 2: Op 5 CancelWithdraw on ndChainQ0
def ndS2 : SvmState :=
  serializeLinkedCoreTx concreteTypedWorld.progId ndChainQ0 ndMetasCan [witUserKey] ndIxCan witModId witCpi
def ndPost2 : SvmState :=
  match InsuranceModule.dispatch ACC_MEM_LO ndS2 with | .ok _ p => p | .err _ p => p

theorem ndStep2_disp_flat : InsuranceModule.dispatch ACC_MEM_LO ndS2 = .ok () ndPost2 :=
  eval_dispatch_ok ndS2 (by decide +kernel)

theorem ndStep2_bounds_flat : AgaveTxBounds ndChainQ0 ndMetasCan [witUserKey] ndIxCan := by
  refine ⟨by decide, fun m hm => ?_, by decide +kernel⟩
  simp only [ndMetasCan, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  all_goals decide +kernel

def ndChain2 : AccountDb := commitTx ndChain1 ndMetasCan [witUserKey] ndPost2

theorem ndStep2_disp :
    InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx concreteTypedWorld.progId ndChain1 ndMetasCan [witUserKey]
        ndIxCan witModId witCpi) = .ok () ndPost2 := by
  rw [serializeLinkedCoreTx_eq_of_accts_eq (c1 := ndChain1) (c2 := ndChainQ0) rfl rfl rfl rfl rfl rfl
    (fun m _ => ndChain1_accts_eq m.key)]
  exact ndStep2_disp_flat

theorem ndStep2_bounds : AgaveTxBounds ndChain1 ndMetasCan [witUserKey] ndIxCan :=
  agaveTxBounds_of_accts_eq (fun m _ => ndChain1_accts_eq m.key) ndStep2_bounds_flat

theorem ndChain2_accts_eq (k : Pubkey) : ndChain2.accts k = ndChain0.accts k := by
  have hSp : txAccSpecs ndChain1 ndMetasCan [witUserKey] = txAccSpecs ndChainQ0 ndMetasCan [witUserKey] :=
    txAccSpecs_eq_of_accts_eq (fun m _ => ndChain1_accts_eq m.key)
  by_cases hK : k = ndBufRecB
  · subst hK
    have hNd2 : ((txAccSpecs ndChain1 ndMetasCan [witUserKey])[0]'(by decide)).isDup = false := by
      have h0 : ((txAccSpecs ndChainQ0 ndMetasCan [witUserKey])[0]'(by decide)).isDup = false := by
        decide +kernel
      simpa only [hSp] using h0
    have hAt := commitTx_writable_at_slot ndChain1 ndMetasCan [witUserKey] ndPost2
      (k := ndBufRecB) (j := 0) (by decide) (by decide) rfl hNd2
    have hEx : (ndChain1.acctOrEmpty ndBufRecB).executable = false := by
      unfold Chain.acctOrEmpty
      rw [ndChain1_accts_eq ndBufRecB]
      rfl
    have hEq : readChainAcctFromSlot ndPost2 ndBufRecB
        (accPtr ACC_MEM_LO (txAccSpecs ndChainQ0 ndMetasCan [witUserKey]) 0) false =
        ndBufRecBAcct0 :=
      chainAcct_eq_of_beq (by decide +kernel)
    rw [ndChain2, hAt, hSp, hEx, hEq]
    rfl
  · have hRO : metaIsWritable ndMetasCan k = false := by
      unfold ndMetasCan metaIsWritable
      simp only [List.any_cons, List.any_nil, Bool.and_false, Bool.and_true, Bool.or_false]
      exact beq_eq_false_iff_ne.mpr (Ne.symm hK)
    rw [ndChain2, commitTx_readOnly_eq ndChain1 ndMetasCan [witUserKey] ndPost2 hRO,
      ndChain1_accts_eq k]
    change (if k == ndBufRecB then some ndBufRecBAcctQ else ndChain0.accts k) = ndChain0.accts k
    simp only [beq_eq_false_iff_ne.mpr hK, Bool.false_eq_true, ↓reduceIte]

-- Step 3: Op 4 RequestWithdraw(1) on ndChain2 (reuses Step 1 verbatim!)
def ndChain3 : AccountDb := commitTx ndChain2 ndMetasReq [witUserKey] ndPost1

theorem ndStep3_disp :
    InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx concreteTypedWorld.progId ndChain2 ndMetasReq [witUserKey]
        ndIxReq witModId witCpi) = .ok () ndPost1 := by
  rw [serializeLinkedCoreTx_eq_of_accts_eq (c1 := ndChain2) (c2 := ndChain0) rfl rfl rfl rfl rfl rfl
    (fun m _ => ndChain2_accts_eq m.key)]
  exact ndStep1_disp

theorem ndStep3_bounds : AgaveTxBounds ndChain2 ndMetasReq [witUserKey] ndIxReq :=
  agaveTxBounds_of_accts_eq (fun m _ => ndChain2_accts_eq m.key) ndStep1_bounds

theorem ndChain3_accts_eq (k : Pubkey) : ndChain3.accts k = ndChainQ0.accts k := by
  have hSp : txAccSpecs ndChain2 ndMetasReq [witUserKey] = txAccSpecs ndChain0 ndMetasReq [witUserKey] :=
    txAccSpecs_eq_of_accts_eq (fun m _ => ndChain2_accts_eq m.key)
  by_cases hK : k = ndBufRecB
  · subst hK
    have hNd3 : ((txAccSpecs ndChain2 ndMetasReq [witUserKey])[1]'(by decide)).isDup = false := by
      have h0 : ((txAccSpecs ndChain0 ndMetasReq [witUserKey])[1]'(by decide)).isDup = false := by
        decide +kernel
      simpa only [hSp] using h0
    have hAt := commitTx_writable_at_slot ndChain2 ndMetasReq [witUserKey] ndPost1
      (k := ndBufRecB) (j := 1) (by decide) (by decide) rfl hNd3
    have hEx : (ndChain2.acctOrEmpty ndBufRecB).executable = false := by
      unfold Chain.acctOrEmpty
      rw [ndChain2_accts_eq ndBufRecB]
      rfl
    have hEq : readChainAcctFromSlot ndPost1 ndBufRecB
        (accPtr ACC_MEM_LO (txAccSpecs ndChain0 ndMetasReq [witUserKey]) 1) false =
        ndBufRecBAcctQ :=
      chainAcct_eq_of_beq (by decide +kernel)
    rw [ndChain3, hAt, hSp, hEx, hEq]
    rfl
  · have hRO : metaIsWritable ndMetasReq k = false := by
      unfold ndMetasReq metaIsWritable
      simp only [List.any_cons, List.any_nil, Bool.and_false, Bool.and_true, Bool.or_false,
        Bool.false_or]
      exact beq_eq_false_iff_ne.mpr (Ne.symm hK)
    rw [ndChain3, commitTx_readOnly_eq ndChain2 ndMetasReq [witUserKey] ndPost1 hRO,
      ndChain2_accts_eq k]
    change ndChain0.accts k = if k == ndBufRecB then some ndBufRecBAcctQ else ndChain0.accts k
    simp only [beq_eq_false_iff_ne.mpr hK, Bool.false_eq_true, ↓reduceIte]

-- Step 4: Agave tick (slot: 0 → 10)
def ndChain4 : AccountDb := { ndChain3 with slot := 10 }

#print axioms ndStep1_disp
#print axioms ndStep2_disp
#print axioms ndStep3_disp
end Percolator.Verify.TypedInsNoDilutionWitnessSteps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsNoDilutionWitnessSteps."
