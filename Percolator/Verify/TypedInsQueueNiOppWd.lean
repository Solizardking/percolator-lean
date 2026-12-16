import Percolator.Verify.TypedInsQueueNiOppDep
import Percolator.Verify.AbstractAuthenticModuleWithdraw
import LeanSVM.Verify.Hygiene

/-!
# Opposite-Pool Market Byte Preservation for Compiled `InsuranceModule.handleWithdraw`
-/

namespace Percolator.Verify.TypedInsQueueNiOppWd

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.AbstractAuthenticModuleCpiStage Percolator.Verify.AbstractAuthenticModuleCpiCalls
open Percolator.Verify.AbstractAuthenticModuleLayout Percolator.Verify.AbstractAuthenticModuleWithdrawStage
open Percolator.Verify.AbstractAuthenticModuleWithdrawFrame Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedShareLedgerIns Percolator.Verify.TypedInsQueueNiOppWdCpi
open Percolator.Verify.TypedInsQueueNiOppDep

private theorem validInput_with_linked {s0 : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64} {linked : List (List UInt8)}
    (hv : ValidSerializedInput s0 input specs ixLen) :
    ValidSerializedInput { s0 with linkedCalleeProgs := linked } input specs ixLen :=
  ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64, hv.numAccsEq, hv.slotsValid, hv.ixLenEq⟩

/-- Compiled `InsuranceModule.handleWithdraw` under `AuthenticCpi` preserves every
market byte outside its own pool's 8-byte cash field. -/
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
  have hR120 : StackRoom s 120 := ⟨by change 120 ≤ STACK_MEM_HI.toNat
                                      decide, Nat.le_refl _⟩
  obtain ⟨hAdm, hRecSz, hStPre, hFrPre⟩ := wdPreWrites_facts hR120 hPre
  have hEqV : a = v := hAdm.parsed.unique hParse
  subst hEqV
  obtain ⟨b, hNdB, ep0, ep1, _, ep3, ep4, ep5, ep6, ep7, ep8, ep9, _⟩ :=
    deposit_bundle bounds (AbstractAuthenticModuleWithdrawFrame.admission_strip_linked
      (serializeTxWithCpi_valid_input_of_bounds c metas sg ix modId hCpi bounds) hAdm)
  have hLen10 : 10 ≤ metas.length := b.hLen
  have hSL : 10 ≤ (txAccSpecs c metas sg).length := by
    rw [txAccSpecs_length]
    exact hLen10
  have hNd : ∀ k : Fin 10,
      ((txAccSpecs c metas sg)[k.val]'(Nat.lt_of_lt_of_le k.isLt hSL)).isDup = false :=
    fun k => b.hNonDup k (hNdB k)
  have hb (k : Nat) (hk : k < 10) := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le hk hSL) (hNd ⟨k, hk⟩)
  have hDl0 (k : Nat) (hk : k < 10) :
      s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + ABI.accDataLenOffset) =
        ((txAccSpecs c metas sg)[k]'(Nat.lt_of_lt_of_le hk hSL)).dataLen := (hb k hk).2.2.1
  have hKey0 (k : Nat) (hk : k < 10) :
      readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k)) =
        ((txAccSpecs c metas sg)[k]'(Nat.lt_of_lt_of_le hk hSL)).key := by
    have hs := hv.slotsValid k (Nat.lt_of_lt_of_le hk hSL)
    simp only [ValidAccSlot, hNd ⟨k, hk⟩, Bool.false_eq_true, ↓reduceIte] at hs
    exact hs.2.2.2.2.1
  have hSz0 : InsPoolOff.size.toNat ≤
      ((txAccSpecs c metas sg)[0]'(Nat.lt_of_lt_of_le (by decide : 0 < 10) hSL)).dataLen.toNat := by
    have h := UInt64.le_iff_toNat_le.mp hAdm.poolSize
    rw [ep0] at h
    exact (hDl0 0 (by decide)) ▸ h
  have hSz1 : InsRecOff.size.toNat ≤
      ((txAccSpecs c metas sg)[1]'(Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL)).dataLen.toNat := by
    rw [ep1] at hRecSz
    exact Nat.le_of_eq (congrArg UInt64.toNat ((hDl0 1 (by decide)).symm.trans hRecSz)).symm
  have hSz4 : MktOff.size.toNat ≤
      ((txAccSpecs c metas sg)[4]'(Nat.lt_of_lt_of_le (by decide : 4 < 10) hSL)).dataLen.toNat := by
    rw [ep4] at hMktLen
    exact (hDl0 4 (by decide)) ▸ hMktLen
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hSpan (k : Nat) (hk : k < 10) (off w : UInt64)
      (hFit : off.toNat + w.toNat ≤
        88 + ((txAccSpecs c metas sg)[k]'(Nat.lt_of_lt_of_le hk hSL)).dataLen.toNat) :
      SpanValid (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + off) w := by
    have hbk := hb k hk
    dsimp only at hbk
    rw [hbk.2.2.1] at hbk
    have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact ⟨by omega, by omega⟩
  have hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size :=
    ep0 ▸ hSpan 0 (by decide) ABI.accDataOffset InsPoolOff.size (by omega)
  have hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size :=
    ep1 ▸ hSpan 1 (by decide) ABI.accDataOffset InsRecOff.size (by omega)
  obtain ⟨hWrSp, hWrFr⟩ := wdBurnWrites_frame hPoolSp hRecSp hWr
  have hPreM : MemStackOr s pre (fun _ => False) := fun x hx =>
    hFrPre.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt (Nat.le_refl _)) id)
  have hFrWr : MemStackOr s written (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
      inSpan a.receipt.dataPtr InsRecOff.size x) :=
    (hPreM.weaken fun _ hf => False.elim hf).trans_same hWrFr
  have hPre4 := slot4_disj_pool_rec hv hSL hNd hSz0 hSz1 hSz4 hbFit
  have hWrH : written.cpiHandler = hCpi :=
    (cpiHandler_eq_of_free (cpiFree_wdBurnWrites _ _ _ _ _ _) hWr).trans
      (cpiHandler_eq_of_free (cpiFree_wdPreWrites _ _) hPre)
  have hBrByte : cpiEnd.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) +
      UInt64.ofNat bOff) =
      s.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) +
        UInt64.ofNat bOff) := by
    by_cases hPay : pay > 0
    · simp only [hPay, ↓reduceIte] at hBr
      obtain ⟨⟨accs7, bump⟩, cpiStart, hPrep, hCpiRun⟩ := (bind_ok_iff ..).mp hBr
      have hWrRoom : 56 ≤ written.stackSp.toNat := by
        rw [hWrSp]
        have := hStPre.1
        have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
        have hBig : 56 + 96 ≤ STACK_MEM_HI.toNat := by decide
        omega
      obtain ⟨hPrepSt, hPrepFr, hTblA⟩ := wdCpiPrep_frame hWrRoom (hWrSp ▸ hStPre.2) hPrep
      rw [ep3, ep4, ep0, ep5, ep6, ep7, ep8] at hTblA
      have hFrAll : MemStackOr s cpiStart (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
          inSpan a.receipt.dataPtr InsRecOff.size x) :=
        hFrWr.trans_same (hPrepFr.weaken fun _ hf => False.elim hf)
      have hDlCpi (k : Fin 10) :
          cpiStart.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k.val + ABI.accDataLenOffset) =
            ((txAccSpecs c metas sg)[k.val]'(Nat.lt_of_lt_of_le k.isLt hSL)).dataLen := by
        have hbk := hb k.val k.isLt
        dsimp only at hbk
        rw [hbk.2.2.1] at hbk
        have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k.val + ABI.accDataLenOffset).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k.val).toNat + 80 :=
          u64_add_toNat_noWrap (by omega)
        refine (memStackOr_readU64_outside hFrAll (by omega) (by omega) fun y hy => ?_).trans
          (hDl0 k.val k.isLt)
        rw [ep0, ep1]
        exact slot_hdr_disj_pool_rec hv hSL hNd hSz0 hSz1 k.isLt (by decide) y hy
      have hKeyCpi (k : Nat) (hk : k < 10) :
          readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k)) =
            ((txAccSpecs c metas sg)[k]'(Nat.lt_of_lt_of_le hk hSL)).key := by
        have hbk := hb k hk
        dsimp only at hbk
        rw [hbk.2.2.1] at hbk
        have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + ABI.accKeyOffset).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k).toNat + 8 := u64_add_toNat_noWrap (by omega)
        rw [AccountView.keyPtr]
        refine (memStackOr_readPubkey_outside hFrAll (by omega) (by omega) fun y hy => ?_).trans
          (hKey0 k hk)
        rw [ep0, ep1]
        exact slot_hdr_disj_pool_rec hv hSL hNd hSz0 hSz1 hk (by decide) y hy
      have hK9Cpi : readPubkey cpiStart (AccountView.keyPtr
          (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9)) = w.progId := by
        rw [hKeyCpi 9 (by decide), ← hKey0 9 (by decide)]
        exact (congrArg (fun p => readPubkey s (AccountView.keyPtr p)) ep9).symm.trans hCore
      have hSpC : 737 ≤ cpiStart.stackSp.toNat := by
        have := hStPre.1
        have := hPrepSt.1
        rw [hWrSp] at this
        have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
        have hBig : 736 + 56 + 96 + 1 ≤ STACK_MEM_HI.toNat := by decide
        omega
      have hCpiRoom : StackRoom cpiStart 736 :=
        ⟨by omega, Nat.le_trans hPrepSt.2 (hWrSp ▸ hStPre.2)⟩
      have hCpiNz : (736 : UInt64) < cpiStart.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
        change 736 < cpiStart.stackSp.toNat
        omega)
      have hKeyNe := nonDup_keys_ne (Nat.lt_of_lt_of_le (by decide : 3 < 10) hLen10)
        (Nat.lt_of_lt_of_le (by decide : 4 < 10) hLen10) (by decide) (hNd 3) (hNd 4)
      have hOpEq : poolWithdrawOp (if isBuf then 1 else 0) =
          if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance := by
        cases isBuf
        · rfl
        · rfl
      rw [ep9, hOpEq] at hCpiRun
      have hCpiByte := cpiWithdrawInsurance_opp_byte hv hSL hNd hKeyNe hDlCpi hSz4
        (hKeyCpi 3 (by decide)) (hKeyCpi 4 (by decide)) hK9Cpi hAuth
        ((cpiHandler_eq_of_free (cpiFree_wdCpiPrep _) hPrep).trans hWrH) isBuf hCpiRoom hCpiNz
        hTblA hCpiRun hbFit hbDisj
      have hEqStart : cpiStart.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) +
          UInt64.ofNat bOff) =
          s.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) +
            UInt64.ofNat bOff) := hFrAll _ fun hOr => hOr.elim (by omega) (by rw [ep0, ep1]
                                                                              exact hPre4.2)
      exact hCpiByte.trans hEqStart
    · simp only [hPay, ↓reduceIte] at hBr
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hBr
      exact hFrWr _ fun hOr => hOr.elim (by omega) (by rw [ep0, ep1]
                                                       exact hPre4.2)
  refine ⟨by omega, hNd ⟨4, by decide⟩, ep4, ?_⟩
  rw [ep4, log64_mem hLogRun]
  exact hBrByte

#print axioms handleWithdraw_opp_byte

end Percolator.Verify.TypedInsQueueNiOppWd

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsQueueNiOppWd."
