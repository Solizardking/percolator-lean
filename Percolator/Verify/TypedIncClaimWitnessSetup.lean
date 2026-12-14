import Percolator.Verify.TypedIncClaimWitnessData

/-!
# Concrete Pool Birth & Compiled `SubmitReceipt` Trace Proof (Issue #156)

Proves `wCfg_wellFormed`, `wBirth : IncPoolBirth wCfg wC0`, compiled `SubmitReceipt` transitions
`wStep1 : IncPoolStep wCfg wC0 wC1` and `wStep2 : IncPoolStep wCfg wC1 wC2`, and
`wTrace3 : IncPoolTrace wCfg wC0 wC3`.
-/

namespace Percolator.Verify.TypedIncClaimWitnessSetup

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.IncentivesModule Percolator.Verify.TypedGovUnlockLayout
open Percolator.Verify.TypedIncClaimLayout Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedIncClaimTrace Percolator.Verify.TypedIncClaimWitnessData

theorem wCfg_wellFormed : wCfg.WellFormed :=
  ⟨by decide, by decide, by decide +kernel, ⟨255, by decide +kernel⟩⟩

theorem wBirth : IncPoolBirth wCfg wC0 := by
  refine ⟨wCfg_wellFormed, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro k ⟨⟨a, ha, hOwn, hSz, _⟩, _, _, _⟩
    rcases wAcctsOf_cases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hSz (by decide +kernel)
    · exact absurd hSz (by decide +kernel)
    · rfl
    · exact absurd hSz (by decide +kernel)
    · exact absurd hSz (by decide +kernel)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
  · decide +kernel
  · decide +kernel
  · intro k ⟨a, ha, hOwn, hSz, hMag, _, _, _⟩
    rcases wAcctsOf_cases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hSz (by decide +kernel)
    · exact absurd hSz (by decide +kernel)
    · exact absurd hSz (by decide +kernel)
    · exact absurd hMag (by decide +kernel)
    · exact absurd hMag (by decide +kernel)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
  · decide +kernel

private def acctEq (a b : ChainAcct) : Bool :=
  decide (a.key = b.key ∧ a.owner = b.owner ∧ a.lamports = b.lamports ∧
    a.data.data = b.data.data ∧ a.executable = b.executable)

private theorem acctEq_eq {a b : ChainAcct} (h : acctEq a b = true) : a = b := by
  cases a with
  | mk k1 o1 l1 d1 e1 =>
    cases b with
    | mk k2 o2 l2 d2 e2 =>
      cases d1
      cases d2
      simp only [acctEq, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl

private def optAcctEq (o : Option ChainAcct) (b : ChainAcct) : Bool :=
  match o with | some a => acctEq a b | none => false

private theorem optAcctEq_eq {o : Option ChainAcct} {b : ChainAcct} (h : optAcctEq o b = true) :
    o = some b := by
  cases o with
  | none => cases h
  | some a => exact congrArg some (acctEq_eq h)

private def checkSubStep (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (chkK : Pubkey) (expPool expChk : ChainAcct) : Bool :=
  match IncentivesModule.dispatch ACC_MEM_LO (serializeTx c metas sg subIx wProg) with
  | .ok () sPost =>
    let c' := commitTx c metas sg sPost
    optAcctEq (c'.accts wPoolKey) expPool && optAcctEq (c'.accts chkK) expChk
  | .err _ _ => false

private theorem subStep_ok {c cNext : Chain} (chkK recK ownerK : Pubkey) (expPool expChk : ChainAcct)
    (hB : AgaveTxBounds c (subMetas chkK recK ownerK) [ownerK] subIx)
    (hCheck : checkSubStep c (subMetas chkK recK ownerK) [ownerK] chkK expPool expChk = true)
    (hMeta : cNext.slot = c.slot ∧ cNext.epochStartTimestamp = c.epochStartTimestamp ∧
      cNext.epoch = c.epoch ∧ cNext.leaderScheduleEpoch = c.leaderScheduleEpoch ∧
      cNext.unixTimestamp = c.unixTimestamp ∧ cNext.rent = c.rent)
    (hPoolN : cNext.accts wPoolKey = some expPool) (hChkN : cNext.accts chkK = some expChk)
    (hOther : ∀ k, k ≠ wPoolKey → k ≠ chkK → cNext.accts k = c.accts k) :
    IncPoolStep wCfg c cNext := by
  cases hD : IncentivesModule.dispatch ACC_MEM_LO
      (serializeTx c (subMetas chkK recK ownerK) [ownerK] subIx wProg) with
  | err _ _ => simp [checkSubStep, hD] at hCheck
  | ok u sPost =>
    cases u
    simp only [checkSubStep, hD, Bool.and_eq_true] at hCheck
    have hP := optAcctEq_eq hCheck.1
    have hC := optAcctEq_eq hCheck.2
    have hEq : commitTx c (subMetas chkK recK ownerK) [ownerK] sPost = cNext := by
      cases cNext with
      | mk accts sl est ep lse ut rt kc =>
        simp only [commitTx, Chain.mk.injEq] at hMeta hPoolN hChkN hOther ⊢
        refine ⟨funext fun k => ?_, hMeta.1.symm, hMeta.2.1.symm, hMeta.2.2.1.symm,
          hMeta.2.2.2.1.symm, hMeta.2.2.2.2.1.symm, hMeta.2.2.2.2.2.symm⟩
        by_cases hp : k = wPoolKey
        · subst hp
          exact hP.trans hPoolN.symm
        · by_cases hc : k = chkK
          · subst hc
            exact hC.trans hChkN.symm
          · have hRo : metaIsWritable (subMetas chkK recK ownerK) k = false := by
              unfold metaIsWritable subMetas mkMetas
              simp [List.any_cons, List.any_nil, Ne.symm hp, Ne.symm hc]
            exact (commitTx_not_writable_eq c (subMetas chkK recK ownerK) [ownerK] sPost hRo).trans
              (hOther k hp hc).symm
    exact hEq ▸ IncPoolStep.incDispatch (subMetas chkK recK ownerK) [ownerK] subIx sPost hB hD

private theorem wSubBounds (c : Chain) (chkK recK ownerK : Pubkey)
    (hSz : ∀ m ∈ subMetas chkK recK ownerK, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH) :
    AgaveTxBounds c (subMetas chkK recK ownerK) [ownerK] subIx :=
  agaveTxBounds_of_slot_sizes (by
    have : (subMetas chkK recK ownerK).length = 6 := rfl
    rw [this]
    decide) (by decide) hSz

private theorem wCheck1 : checkSubStep wC0 (subMetas wChkA wRecA wOwnerA) [wOwnerA] wChkA
    ⟨wPoolKey, wProg, 1, wPoolData 100, false⟩
    ⟨wChkA, wProg, 1, wChkData wRecA wOwnerA 100, false⟩ = true := by
  decide +kernel

theorem wStep1 : IncPoolStep wCfg wC0 wC1 :=
  subStep_ok wChkA wRecA wOwnerA ⟨wPoolKey, wProg, 1, wPoolData 100, false⟩
    ⟨wChkA, wProg, 1, wChkData wRecA wOwnerA 100, false⟩
    (wSubBounds wC0 wChkA wRecA wOwnerA fun m hm => by
      simp only [subMetas, mkMetas, List.map, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel)
    wCheck1 (by simp only [wC0, wC1, mkWChain, and_self])
    (by simp only [wC1, mkWChain, wAcctsOf, show wPoolKey ≠ wCfgKey by decide,
          show wPoolKey ≠ wTgtKey by decide, ↓reduceIte])
    (by simp only [wC1, mkWChain, wAcctsOf, show wChkA ≠ wCfgKey by decide,
          show wChkA ≠ wTgtKey by decide, show wChkA ≠ wPoolKey by decide, ↓reduceIte])
    fun k hp hc => by
      simp only [wC0, wC1, mkWChain, wAcctsOf, hp, hc, ↓reduceIte]

private theorem wCheck2 : checkSubStep wC1 (subMetas wChkB wRecB wOwnerB) [wOwnerB] wChkB
    ⟨wPoolKey, wProg, 1, wPoolData 300, false⟩
    ⟨wChkB, wProg, 1, wChkData wRecB wOwnerB 200, false⟩ = true := by
  decide +kernel

theorem wStep2 : IncPoolStep wCfg wC1 wC2 :=
  subStep_ok wChkB wRecB wOwnerB ⟨wPoolKey, wProg, 1, wPoolData 300, false⟩
    ⟨wChkB, wProg, 1, wChkData wRecB wOwnerB 200, false⟩
    (wSubBounds wC1 wChkB wRecB wOwnerB fun m hm => by
      simp only [subMetas, mkMetas, List.map, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel)
    wCheck2 (by simp only [wC1, wC2, mkWChain, and_self])
    (by simp only [wC2, mkWChain, wAcctsOf, show wPoolKey ≠ wCfgKey by decide,
          show wPoolKey ≠ wTgtKey by decide, ↓reduceIte])
    (by simp only [wC2, mkWChain, wAcctsOf, show wChkB ≠ wCfgKey by decide,
          show wChkB ≠ wTgtKey by decide, show wChkB ≠ wPoolKey by decide,
          show wChkB ≠ wChkA by decide, ↓reduceIte])
    fun k hp hc => by
      simp only [wC1, wC2, mkWChain, wAcctsOf, hp, hc, ↓reduceIte]

theorem wTrace3 : IncPoolTrace wCfg wC0 wC3 :=
  IncPoolTrace.step (IncPoolTrace.step (IncPoolTrace.step (IncPoolTrace.refl wC0) wStep1) wStep2)
    (IncPoolStep.slotTick 115 (by decide))

end Percolator.Verify.TypedIncClaimWitnessSetup

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimWitnessSetup."
