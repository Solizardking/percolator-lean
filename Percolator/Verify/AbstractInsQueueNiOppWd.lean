import Percolator.Verify.AbstractInsQueueNiOppDep
import Percolator.Verify.AbstractAuthenticModuleWithdraw
import LeanSVM.Verify.Hygiene
/-! Opposite-pool market byte preservation for compiled `InsuranceModule.handleWithdraw`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsQueueNiOppWd
open LeanSVM Verify MathSpecs Input Percolator InsuranceModule TypedChainComposition AbstractInsuranceSpecs
open TypedModuleMathAndIns AbstractAuthenticCorePoolFrame
  AbstractAuthenticModuleCpiStage AbstractAuthenticModuleCpiCalls
open AbstractAuthenticModuleLayout AbstractAuthenticModuleWithdrawStage AbstractAuthenticModuleWithdrawFrame
open AbstractCorePoolHistory AbstractShareLedgerIns AbstractInsQueueNiOppWdCpi AbstractInsQueueNiOppDep
private theorem validInput_with_linked {s0 : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    {linked : List (List UInt8)} (hv : ValidSerializedInput s0 input specs ixLen) : ValidSerializedInput { s0 with
    linkedCalleeProgs := linked } input specs ixLen :=
  ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64, hv.numAccsEq, hv.slotsValid, hv.ixLenEq⟩
/-- Compiled `handleWithdraw` under `AuthenticCpi` preserves every market byte outside its pool's cash field. -/
theorem handleWithdraw_opp_byte {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {modId : Pubkey} {hCpi : VerifyCpiHandler}
    {linked : List (List UInt8)} {t : SvmState} {v : InsLiquidityAccounts} {isBuf : Bool}
    (bounds : AgaveTxBounds c metas sg ix) (hAuth : AuthenticCpi w hCpi)
    (hKind : peekPoolKind ACC_MEM_LO
      { serializeTxWithCpi c metas sg ix modId hCpi with linkedCalleeProgs := linked } =
      .ok (if isBuf then 1 else 0)
        { serializeTxWithCpi c metas sg ix modId hCpi with linkedCalleeProgs := linked })
    (hRun : handleWithdraw ACC_MEM_LO
      { serializeTxWithCpi c metas sg ix modId hCpi with linkedCalleeProgs := linked } = .ok () t)
    (hParse : v.Parsed ACC_MEM_LO
      { serializeTxWithCpi c metas sg ix modId hCpi with linkedCalleeProgs := linked })
    (hCore : accKey { serializeTxWithCpi c metas sg ix modId hCpi with linkedCalleeProgs := linked }
      v.core = w.progId)
    (hMktLen : MktOff.size.toNat ≤
      ({ serializeTxWithCpi c metas sg ix modId hCpi with linkedCalleeProgs := linked }.readU64
        (v.market + ABI.accDataLenOffset)).toNat)
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hbDisj : let mOff := if isBuf then MktOff.buffer else MktOff.insurance
      bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff) :
    let s := { serializeTxWithCpi c metas sg ix modId hCpi with linkedCalleeProgs := linked }
    ∃ (h4 : 4 < metas.length),
      ((txAccSpecs c metas sg)[4]'(by rw [txAccSpecs_length]
                                      exact h4)).isDup = false ∧
      v.market = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4 ∧
      t.mem (v.market.dataPtr + UInt64.ofNat bOff) =
        s.mem (v.market.dataPtr + UInt64.ofNat bOff) := by
  intro s
  have hv0 := serializeTxWithCpi_valid_input_of_bounds c metas sg ix modId hCpi bounds
  have hv := validInput_with_linked (linked := linked) hv0
  unfold handleWithdraw at hRun
  obtain ⟨kind, uP, hPeek, hRunK⟩ := (bind_ok_iff ..).mp hRun
  have hInj := SvmStep.ok.inj (hPeek.symm.trans hKind)
  cases hInj.1
  cases hInj.2
  rw [handleWithdrawK_eq_stages] at hRunK
  obtain ⟨⟨a, bSh, curSh, totSh, delay, capLim, ins, pay, newTot⟩, pre, hPre, hRest1⟩ :=
    (bind_ok_iff ..).mp hRunK
  obtain ⟨⟨⟩, written, hWr, hRest2⟩ := (bind_ok_iff ..).mp hRest1
  obtain ⟨⟨⟩, cpiEnd, hBr, hLogRun⟩ := (bind_ok_iff ..).mp hRest2
  have hR120 : StackRoom s 120 := ⟨(by decide : 120 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩
  obtain ⟨hAdm, hRecSz, hStPre, hFrPre⟩ := wdPreWrites_facts hR120 hPre
  have hEqV : a = v := hAdm.parsed.unique hParse
  subst hEqV
  obtain ⟨b, hNdB, ep0, ep1, _, ep3, ep4, ep5, ep6, ep7, ep8, ep9, _⟩ :=
    deposit_bundle bounds (AbstractAuthenticModuleWithdrawFrame.admission_strip_linked hv0 hAdm)
  have hLen10 : 10 ≤ metas.length := b.hLen
  have hSL : 10 ≤ (txAccSpecs c metas sg).length :=
    Nat.le_trans hLen10 (Nat.le_of_eq (txAccSpecs_length c metas sg).symm)
  have hNd : ∀ k : Fin 10,
      ((txAccSpecs c metas sg)[k.val]'(Nat.lt_of_lt_of_le k.isLt hSL)).isDup = false :=
    fun k => b.hNonDup k (hNdB k)
  have hB (k : Nat) (hk : k < 10) := nonDupSlot_base_facts hv (Nat.lt_of_lt_of_le hk hSL) (hNd ⟨k, hk⟩)
  have hSz0 : InsPoolOff.size.toNat ≤
      ((txAccSpecs c metas sg)[0]'(Nat.lt_of_lt_of_le (by decide : 0 < 10) hSL)).dataLen.toNat := by
    have h := UInt64.le_iff_toNat_le.mp hAdm.poolSize
    rw [ep0] at h
    exact (hB 0 (by decide)).1 ▸ h
  have hSz1 : InsRecOff.size.toNat ≤
      ((txAccSpecs c metas sg)[1]'(Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL)).dataLen.toNat := by
    rw [ep1] at hRecSz
    exact Nat.le_of_eq (congrArg UInt64.toNat ((hB 1 (by decide)).1.symm.trans hRecSz)).symm
  have hSz4 : MktOff.size.toNat ≤
      ((txAccSpecs c metas sg)[4]'(Nat.lt_of_lt_of_le (by decide : 4 < 10) hSL)).dataLen.toNat := by
    rw [ep4] at hMktLen
    exact (hB 4 (by decide)).1 ▸ hMktLen
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size :=
    ep0 ▸ nonDupSlot_spanValid hv (k := 0) (by omega) (hNd 0) ABI.accDataOffset InsPoolOff.size (by omega)
  have hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size :=
    ep1 ▸ nonDupSlot_spanValid hv (k := 1) (by omega) (hNd 1) ABI.accDataOffset InsRecOff.size (by omega)
  obtain ⟨hWrSp, hWrFr⟩ := wdBurnWrites_frame hPoolSp hRecSp hWr
  have hPreM : MemStackOr s pre (fun _ => False) := fun x hx =>
    hFrPre.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt (Nat.le_refl _)) id)
  have hFrWr := (hPreM.weaken fun _ hf => False.elim hf).trans_same hWrFr
  refine ⟨by omega, hNd ⟨4, by decide⟩, ep4, ?_⟩
  rw [ep4, log64_mem hLogRun]
  by_cases hPay : pay > 0
  · simp only [hPay, ↓reduceIte] at hBr
    obtain ⟨⟨accs7, bump⟩, cpiStart, hPrep, hCpiRun⟩ := (bind_ok_iff ..).mp hBr
    have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hBig : 736 + 56 + 96 + 1 ≤ STACK_MEM_HI.toNat := by decide
    have hWrRoom : 56 ≤ written.stackSp.toNat := by
      rw [hWrSp]
      have := hStPre.1
      omega
    obtain ⟨hPrepSt, hPrepFr, hTblA⟩ := wdCpiPrep_frame hWrRoom (hWrSp ▸ hStPre.2) hPrep
    rw [ep3, ep4, ep0, ep5, ep6, ep7, ep8] at hTblA
    have hFrAll := hFrWr.trans_same (hPrepFr.weaken fun _ hf => False.elim hf)
    rw [ep0, ep1] at hFrAll
    obtain ⟨hDlCpi, hKeyCpi, hByte⟩ := oppFrame_slot_reads hv hSL hNd hSz0 hSz1 hSz4 hFrAll
    rw [ep9] at hCore hCpiRun
    have hSpC : 737 ≤ cpiStart.stackSp.toNat := by
      have := hStPre.1
      have := hPrepSt.1
      rw [hWrSp] at this
      omega
    have hOpEq : poolWithdrawOp (if isBuf then 1 else 0) =
        if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance := by
      cases isBuf
      all_goals rfl
    rw [hOpEq] at hCpiRun
    exact (cpiWithdrawInsurance_opp_byte hv hSL hNd
      (nonDup_keys_ne (by omega) (by omega) (by decide) (hNd 3) (hNd 4)) hDlCpi hSz4 (hKeyCpi 3 (by decide))
      (hKeyCpi 4 (by decide)) ((hKeyCpi 9 (by decide)).trans ((hB 9 (by decide)).2.1.symm.trans hCore)) hAuth
      ((cpiHandler_eq_of_free (cpiFree_wdCpiPrep _) hPrep).trans
        ((cpiHandler_eq_of_free (cpiFree_wdBurnWrites _ _ _ _ _ _) hWr).trans
          (cpiHandler_eq_of_free (cpiFree_wdPreWrites _ _) hPre))) isBuf
      ⟨by omega, Nat.le_trans hPrepSt.2 (hWrSp ▸ hStPre.2)⟩ (UInt64.lt_iff_toNat_lt.mpr (by
        change 736 < cpiStart.stackSp.toNat
        omega)) hTblA hCpiRun hbFit hbDisj).trans (hByte hbFit)
  · simp only [hPay, ↓reduceIte] at hBr
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hBr
    rw [ep0, ep1] at hFrWr
    exact (oppFrame_slot_reads hv hSL hNd hSz0 hSz1 hSz4 hFrWr).2.2 hbFit
end Percolator.Verify.AbstractInsQueueNiOppWd

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsQueueNiOppWd."
