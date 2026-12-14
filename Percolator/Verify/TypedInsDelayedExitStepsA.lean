import Percolator.Verify.TypedInsDelayedExitFixture
import LeanSVM.Verify.Hygiene

/-!
# Concrete Multi-User Steps Part A: Bounds, Cancel (Op 5), and Request (Op 4) Commits

Proves `AgaveTxBounds` for every concrete chain in the Issue #148 witnesses, plus flat
`commitTx` equalities for compiled `InsuranceModule.dispatch` Op 5 (`CancelWithdraw`) and
Op 4 (`RequestWithdraw(400)`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitStepsA

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedInsDelayedExitFixture

def acctEqB (a b : Option ChainAcct) : Bool :=
  match a, b with
  | none, none => true
  | some x, some y =>
    x.key == y.key && x.owner == y.owner && x.lamports == y.lamports &&
    x.data.data == y.data.data && x.executable == y.executable
  | _, _ => false

theorem acctEqB_eq {a b : Option ChainAcct} (h : acctEqB a b = true) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some _ => simp [acctEqB] at h
  | some x =>
    cases b with
    | none => simp [acctEqB] at h
    | some y =>
      simp only [acctEqB, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hk, ho⟩, hl⟩, hd⟩, he⟩ := h
      cases x with
      | mk kx ox lx dx ex =>
        cases y with
        | mk ky oy ly dy ey =>
          cases dx
          cases dy
          dsimp only at hk ho hl hd he
          subst hk ho hl hd he
          rfl

theorem stride_of_all {slot : UInt64} {recAData recBData : ByteArray}
    {insCash totSh dexIns dexVlt srcBBal vltSplBal : UInt64}
    (hAll : (fAcctsOf recAData recBData insCash totSh dexIns dexVlt srcBBal vltSplBal).all
      (fun x => decide (x.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true) (k : Pubkey) :
    ((fChainOf slot recAData recBData insCash totSh dexIns dexVlt srcBBal vltSplBal).acctOrEmpty k).data.size +
      ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  unfold Chain.acctOrEmpty fChainOf
  dsimp only
  cases h : (fAcctsOf recAData recBData insCash totSh dexIns dexVlt srcBBal vltSplBal).find?
      (fun a => a.key == k) with
  | none =>
    dsimp only
    decide
  | some a => exact of_decide_eq_true (List.all_eq_true.mp hAll a (List.mem_of_find?_eq_some h))

theorem boundsC : AgaveTxBounds fChain0Cancel fMetasC fSgC fIxC :=
  ⟨by decide, fun m _ => stride_of_all (by decide +kernel) m.key, by decide +kernel⟩

theorem boundsR0 : AgaveTxBounds fChain0 fMetasR fSgR fIxR :=
  ⟨by decide, fun m _ => stride_of_all (by decide +kernel) m.key, by decide +kernel⟩

theorem boundsRC : AgaveTxBounds fChainAfterCancel fMetasR fSgR fIxR :=
  ⟨by decide, fun m _ => stride_of_all (by decide +kernel) m.key, by decide +kernel⟩

theorem boundsB0 : AgaveTxBounds (fChain1 0) fMetasB fSgB fIxB :=
  ⟨by decide, fun m _ => stride_of_all (by decide +kernel) m.key, by decide +kernel⟩

theorem boundsB2900 : AgaveTxBounds (fChain1 2900) fMetasB fSgB fIxB :=
  ⟨by decide, fun m _ => stride_of_all (by decide +kernel) m.key, by decide +kernel⟩

theorem boundsW0 : AgaveTxBounds (fChain3 0) fMetasW fSgW fIxW :=
  ⟨by decide, fun m _ => stride_of_all (by decide +kernel) m.key, by decide +kernel⟩

theorem boundsW2900 : AgaveTxBounds (fChain3 2900) fMetasW fSgW fIxW :=
  ⟨by decide, fun m _ => stride_of_all (by decide +kernel) m.key, by decide +kernel⟩

theorem accts_eq_except_recA (slot : UInt64) (rA1 rA2 : ByteArray) (k : Pubkey) (hNe : k ≠ fRecA) :
    (fChainOf slot rA1 fRecB0Data 4000 2000 4000 6000 5000 10000).accts k =
      (fChainOf slot rA2 fRecB0Data 4000 2000 4000 6000 5000 10000).accts k := by
  change (fAcctsOf rA1 fRecB0Data 4000 2000 4000 6000 5000 10000).find? (fun a => a.key == k) =
    (fAcctsOf rA2 fRecB0Data 4000 2000 4000 6000 5000 10000).find? (fun a => a.key == k)
  unfold fAcctsOf
  simp only [List.find?_cons]
  have hFalse : (fRecA == k) = false := beq_false_of_ne hNe.symm
  dsimp only [wAcct]
  simp only [hFalse]

theorem accts_eq_except_lpB (stSl : UInt64) (k : Pubkey)
    (h1 : k ≠ fMktKey) (h2 : k ≠ fInsPool) (h3 : k ≠ fDexKey) (h4 : k ≠ fRecB)
    (h5 : k ≠ fSrcB) (h6 : k ≠ fVaultKey) :
    (fChain2 stSl).accts k = (fChain1 stSl).accts k := by
  change (fAcctsOf (fRecAReqData stSl) fRecB1Data 3800 1900 3800 5800 5200 9800).find?
      (fun a => a.key == k) =
    (fAcctsOf (fRecAReqData stSl) fRecB0Data 4000 2000 4000 6000 5000 10000).find?
      (fun a => a.key == k)
  unfold fAcctsOf
  simp only [List.find?_cons]
  dsimp only [wAcct]
  simp only [beq_false_of_ne h1.symm, beq_false_of_ne h2.symm, beq_false_of_ne h3.symm,
    beq_false_of_ne h4.symm, beq_false_of_ne h5.symm, beq_false_of_ne h6.symm]

theorem cancel_commit_eq :
    ∀ sC, InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi fChain0Cancel fMetasC fSgC fIxC fModProg defaultCpiHandler) = .ok () sC →
      fSnapAfterCancel.chain = commitTx fChain0Cancel fMetasC fSgC sC := by
  have hChk : (match InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi fChain0Cancel fMetasC fSgC fIxC fModProg defaultCpiHandler) with
    | .ok () t => acctEqB (fChainAfterCancel.accts fRecA)
        ((commitTx fChain0Cancel fMetasC fSgC t).accts fRecA)
    | .err _ _ => false) = true := by decide +kernel
  intro sC hDisp
  rw [hDisp] at hChk
  have hAtA := acctEqB_eq hChk
  refine chain_ext (fun k => ?_) rfl rfl rfl rfl rfl rfl
  by_cases hk : k = fRecA
  · subst hk
    exact hAtA
  · have hRO : metaIsWritable fMetasC k = false := by
      unfold metaIsWritable fMetasC
      simp only [List.any_cons, List.any_nil, Bool.and_false, Bool.or_false, Bool.and_true]
      exact beq_false_of_ne (Ne.symm hk)
    exact (accts_eq_except_recA 2900 fRecACancData fRecAOldQData k hk).trans
      (commitTx_readOnly_eq fChain0Cancel fMetasC fSgC sC hRO).symm

theorem req0_commit_eq :
    ∀ s1, InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi fChain0 fMetasR fSgR fIxR fModProg defaultCpiHandler) = .ok () s1 →
      (fSnap1 0).chain = commitTx fChain0 fMetasR fSgR s1 := by
  have hChk : (match InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi fChain0 fMetasR fSgR fIxR fModProg defaultCpiHandler) with
    | .ok () t => acctEqB ((fChain1 0).accts fRecA)
        ((commitTx fChain0 fMetasR fSgR t).accts fRecA)
    | .err _ _ => false) = true := by decide +kernel
  intro s1 hDisp
  rw [hDisp] at hChk
  have hAtA := acctEqB_eq hChk
  refine chain_ext (fun k => ?_) rfl rfl rfl rfl rfl rfl
  by_cases hk : k = fRecA
  · subst hk
    exact hAtA
  · have hRO : metaIsWritable fMetasR k = false := by
      unfold metaIsWritable fMetasR
      simp only [List.any_cons, List.any_nil, Bool.and_false, Bool.or_false, Bool.and_true,
        Bool.false_or]
      exact beq_false_of_ne (Ne.symm hk)
    exact (accts_eq_except_recA 2900 (fRecAReqData 0) fRecA0Data k hk).trans
      (commitTx_readOnly_eq fChain0 fMetasR fSgR s1 hRO).symm

theorem reqC_commit_eq :
    ∀ s1, InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi fChainAfterCancel fMetasR fSgR fIxR fModProg defaultCpiHandler) =
        .ok () s1 →
      (fSnap1 2900).chain = commitTx fChainAfterCancel fMetasR fSgR s1 := by
  have hChk : (match InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi fChainAfterCancel fMetasR fSgR fIxR fModProg defaultCpiHandler) with
    | .ok () t => acctEqB ((fChain1 2900).accts fRecA)
        ((commitTx fChainAfterCancel fMetasR fSgR t).accts fRecA)
    | .err _ _ => false) = true := by decide +kernel
  intro s1 hDisp
  rw [hDisp] at hChk
  have hAtA := acctEqB_eq hChk
  refine chain_ext (fun k => ?_) rfl rfl rfl rfl rfl rfl
  by_cases hk : k = fRecA
  · subst hk
    exact hAtA
  · have hRO : metaIsWritable fMetasR k = false := by
      unfold metaIsWritable fMetasR
      simp only [List.any_cons, List.any_nil, Bool.and_false, Bool.or_false, Bool.and_true,
        Bool.false_or]
      exact beq_false_of_ne (Ne.symm hk)
    exact (accts_eq_except_recA 2900 (fRecAReqData 2900) fRecACancData k hk).trans
      (commitTx_readOnly_eq fChainAfterCancel fMetasR fSgR s1 hRO).symm

#print axioms boundsC
#print axioms boundsR0
#print axioms boundsRC
#print axioms boundsB0
#print axioms boundsB2900
#print axioms boundsW0
#print axioms boundsW2900
#print axioms cancel_commit_eq
#print axioms req0_commit_eq
#print axioms reqC_commit_eq

end Percolator.Verify.TypedInsDelayedExitStepsA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitStepsA."
