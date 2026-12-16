import Percolator.Verify.TypedInsQueueNiOppWdCpi
import Percolator.Verify.AbstractAuthenticModuleDepExtract
import Percolator.Verify.AbstractAuthenticModuleWithdraw
import LeanSVM.Verify.Hygiene

/-! # Opposite-Pool Market Byte Preservation for Compiled `InsuranceModule.handleDeposit` -/

namespace Percolator.Verify.TypedInsQueueNiOppDep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticModuleCpiStage
open Percolator.Verify.AbstractAuthenticModuleCpiCalls Percolator.Verify.AbstractAuthenticModuleLayout
open Percolator.Verify.AbstractAuthenticModuleDepositStage Percolator.Verify.AbstractAuthenticModuleWithdrawFrame
open Percolator.Verify.AbstractAuthenticModuleDepExtract Percolator.Verify.AbstractAuthenticModuleSlotRead
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedShareLedgerIns
open Percolator.Verify.TypedInsQueueNiOppDepCpi Percolator.Verify.TypedInsQueueNiOppWdCpi

theorem slot4_disj_pool_rec {s0 : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen)
    (hLen : 10 ≤ specs.length) (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    (hSz0 : InsPoolOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat)
    (hSz1 : InsRecOff.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat)
    (hSz4 : MktOff.size.toNat ≤ (specs[4]'(by omega)).dataLen.toNat)
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat) :
    let x := AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff
    STACK_MEM_HI.toNat ≤ x.toNat ∧
      ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) InsPoolOff.size x ∨
         inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) InsRecOff.size x) := by
  have hb0 := nonDup_slot_bounds hv (k := 0) (by omega) (hNd ⟨0, by decide⟩)
  have hb1 := nonDup_slot_bounds hv (k := 1) (by omega) (hNd ⟨1, by decide⟩)
  have hb4 := nonDup_slot_bounds hv (k := 4) (by omega) (hNd ⟨4, by decide⟩)
  dsimp only at hb0 hb1 hb4
  rw [hb0.2.2.1] at hb0
  rw [hb1.2.2.1] at hb1
  rw [hb4.2.2.1] at hb4
  have hD04 := slot_disj_other hv (i := 0) (j := 4) (by omega) (by omega) (by decide)
  have hD14 := slot_disj_other hv (i := 1) (j := 4) (by omega) (by omega) (by decide)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat =
      (accPtr ACC_MEM_LO specs 0).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hD1 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hD4 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4)).toNat =
      (accPtr ACC_MEM_LO specs 4).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hX : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff).toNat =
      (accPtr ACC_MEM_LO specs 4).toNat + 88 + bOff := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), hD4]
  refine ⟨by omega, fun h => h.elim (fun h0 => ?_) (fun h1 => ?_)⟩
  · unfold inSpan at h0
    omega
  · unfold inSpan at h1
    omega

theorem log64_mem {a b c d e : UInt64} {s t : SvmState}
    (h : log64 a b c d e s = .ok () t) : t.mem = s.mem := by
  unfold log64 sysLog64 at h
  cases h
  rfl

theorem handleDeposit_opp_byte {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {modId : Pubkey} {hCpi : VerifyCpiHandler}
    {t : SvmState} {v : InsLiquidityAccounts} {isBuf : Bool}
    (bounds : AgaveTxBounds c metas sg ix) (hAuth : AuthenticCpi w hCpi)
    (hKind : peekPoolKind ACC_MEM_LO (serializeTxWithCpi c metas sg ix modId hCpi) =
      .ok (if isBuf then 1 else 0) (serializeTxWithCpi c metas sg ix modId hCpi))
    (hRun : handleDeposit ACC_MEM_LO (serializeTxWithCpi c metas sg ix modId hCpi) = .ok () t)
    (hParse : v.Parsed ACC_MEM_LO (serializeTxWithCpi c metas sg ix modId hCpi))
    (hCore : accKey (serializeTxWithCpi c metas sg ix modId hCpi) v.core = w.progId)
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hbDisj : let mOff := if isBuf then MktOff.buffer else MktOff.insurance
      bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff) :
    let s := serializeTxWithCpi c metas sg ix modId hCpi
    ∃ (h4 : 4 < metas.length),
      ((txAccSpecs c metas sg)[4]'(by rw [txAccSpecs_length]
                                      exact h4)).isDup = false ∧
      v.market = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4 ∧
      t.mem (v.market.dataPtr + UInt64.ofNat bOff) =
        s.mem (v.market.dataPtr + UInt64.ofNat bOff) := by
  intro s
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix modId hCpi bounds
  unfold handleDeposit at hRun
  obtain ⟨kind, uP, hPeek, hRunK⟩ := (bind_ok_iff ..).mp hRun
  have hInj := SvmStep.ok.inj (hPeek.symm.trans hKind)
  cases hInj.1
  cases hInj.2
  rw [handleDepositK_eq_stages] at hRunK
  obtain ⟨⟨a, amount, minted, newTot, nav⟩, priced, hPre, hRest1⟩ := (bind_ok_iff ..).mp hRunK
  obtain ⟨⟨⟩, inited, hInit, hRest2⟩ := (bind_ok_iff ..).mp hRest1
  obtain ⟨accs7, cpiStart, hWr, hRest3⟩ := (bind_ok_iff ..).mp hRest2
  obtain ⟨⟨⟩, cpiEnd, hCpiRun, hLogRun⟩ := (bind_ok_iff ..).mp hRest3
  have hR16 : StackRoom s 16 := ⟨by change 16 ≤ STACK_MEM_HI.toNat
                                    decide, Nat.le_refl _⟩
  obtain ⟨hAdm, hMktSz, ⟨navSt, hNavFr, hRecSzNav⟩, hStPre, hFrPre⟩ := depPreInit_facts hR16 hPre
  have hEqV : a = v := hAdm.parsed.unique hParse
  subst hEqV
  obtain ⟨b, hNdB, ep0, ep1, ep2, ep3, ep4, ep5, ep6, ep7, ep8, ep9, _⟩ := deposit_bundle bounds hAdm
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
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hRecSz0 : s.readU64 (a.receipt + ABI.accDataLenOffset) = InsRecOff.size := by
    have hb1 := hb 1 (by decide)
    dsimp only at hb1
    rw [hb1.2.2.1] at hb1
    have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1).toNat + 80 := u64_add_toNat_noWrap (by omega)
    have hEq1 : navSt.readU64 (a.receipt + ABI.accDataLenOffset) =
        s.readU64 (a.receipt + ABI.accDataLenOffset) := by
      rw [ep1]
      change navSt.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset) = _
      exact readU64_eq_of_memEqRange (by omega) fun y hy => symFrame_mem_above hNavFr (by
        unfold inSpan at hy
        omega) (Nat.le_refl _)
    exact hEq1.symm.trans hRecSzNav
  have hSz1 : InsRecOff.size.toNat ≤
      ((txAccSpecs c metas sg)[1]'(Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL)).dataLen.toNat := by
    rw [ep1] at hRecSz0
    exact Nat.le_of_eq (congrArg UInt64.toNat ((hDl0 1 (by decide)).symm.trans hRecSz0)).symm
  have hSz4 : MktOff.size.toNat ≤
      ((txAccSpecs c metas sg)[4]'(Nat.lt_of_lt_of_le (by decide : 4 < 10) hSL)).dataLen.toNat := by
    have h := UInt64.le_iff_toNat_le.mp hMktSz
    rw [ep4] at h
    exact (hDl0 4 (by decide)) ▸ h
  have hPrRoom : 97 ≤ priced.stackSp.toNat := by
    have := hStPre.1
    have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hBig : 97 + 16 ≤ STACK_MEM_HI.toNat := by decide
    omega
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
  have hDisj (i j : Nat) (hi : i < 10) (hj : j < 10) (oi wi oj wj : UInt64) (hne : i ≠ j)
      (hfi : oi.toNat + wi.toNat ≤
        88 + ((txAccSpecs c metas sg)[i]'(Nat.lt_of_lt_of_le hi hSL)).dataLen.toNat)
      (hfj : oj.toNat + wj.toNat ≤
        88 + ((txAccSpecs c metas sg)[j]'(Nat.lt_of_lt_of_le hj hSL)).dataLen.toNat) :
      spansDisjoint (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i + oi) wi
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + oj) wj := by
    have hbi := hb i hi
    have hbj := hb j hj
    have hd := slot_disj_other hv (Nat.lt_of_lt_of_le hi hSL) (Nat.lt_of_lt_of_le hj hSL) hne
    dsimp only at hbi hbj
    rw [hbi.2.2.1] at hbi
    rw [hbj.2.2.1] at hbj
    have hai := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) i)
      (b := oi) (by omega)
    have haj := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)
      (b := oj) (by omega)
    unfold spansDisjoint
    omega
  have hInit' := hInit
  unfold depInitReceipt at hInit'
  have hInitBody := SvmPeel.bind_loadU32_ok hInit'
  have hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size :=
    ep0 ▸ hSpan 0 (by decide) ABI.accDataOffset InsPoolOff.size (by omega)
  have hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size :=
    ep1 ▸ hSpan 1 (by decide) ABI.accDataOffset InsRecOff.size (by omega)
  have hPoolRecD : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size :=
    ep0 ▸ ep1 ▸ hDisj 0 1 (by decide) (by decide) ABI.accDataOffset InsPoolOff.size
      ABI.accDataOffset InsRecOff.size (by decide) (by omega) (by omega)
  have hPoolKeySp : SpanValid a.pool.keyPtr 32 :=
    ep0 ▸ hSpan 0 (by decide) ABI.accKeyOffset 32 (by change 8 + 32 ≤ 88 + _
                                                      omega)
  have hOwnKeySp : SpanValid a.owner.keyPtr 32 :=
    ep2 ▸ hSpan 2 (by decide) ABI.accKeyOffset 32 (by change 8 + 32 ≤ 88 + _
                                                      omega)
  have hRecPoolK : spansDisjoint a.receipt.dataPtr InsRecOff.size a.pool.keyPtr 32 :=
    ep1 ▸ ep0 ▸ hDisj 1 0 (by decide) (by decide) ABI.accDataOffset InsRecOff.size ABI.accKeyOffset 32
      (by decide) (by omega) (by change 8 + 32 ≤ 88 + _
                                 omega)
  have hRecOwnK : spansDisjoint a.receipt.dataPtr InsRecOff.size a.owner.keyPtr 32 :=
    ep1 ▸ ep2 ▸ hDisj 1 2 (by decide) (by decide) ABI.accDataOffset InsRecOff.size ABI.accKeyOffset 32
      (by decide) (by omega) (by change 8 + 32 ≤ 88 + _
                                 omega)
  obtain ⟨hWrFr, hWrStep, _, _, _, _, _, _, _, _, _⟩ :=
    ins_deposit_init_writes_frame hPrRoom hStPre.2 hPoolSp hRecSp hPoolRecD
      hPoolKeySp hOwnKeySp hRecPoolK hRecOwnK hInitBody hWr
  have hInitSp : inited.stackSp = priced.stackSp :=
    (ins_deposit_initialize_frame hPoolSp hRecSp hPoolRecD
      hPoolKeySp hOwnKeySp hRecPoolK hRecOwnK hInitBody).2.1
  have hTblA := depWrites_table (hInitSp ▸ hPrRoom) (hInitSp ▸ hStPre.2) hWr
  rw [ep3, ep4, ep2, ep5, ep6, ep7, ep8] at hTblA
  have hPreM : MemStackOr s priced (fun _ => False) := fun x hx =>
    hFrPre.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt (Nat.le_refl _)) id)
  have hFrAll : MemStackOr s cpiStart (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
      inSpan a.receipt.dataPtr InsRecOff.size x) :=
    (hPreM.weaken fun _ hf => False.elim hf).trans_same hWrFr
  have hDlCpi (k : Fin 10) :
      cpiStart.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k.val + ABI.accDataLenOffset) =
        ((txAccSpecs c metas sg)[k.val]'(Nat.lt_of_lt_of_le k.isLt hSL)).dataLen := by
    have hbk := hb k.val k.isLt
    dsimp only at hbk
    rw [hbk.2.2.1] at hbk
    have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k.val + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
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
  have hK9Cpi : readPubkey cpiStart (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9)) =
      w.progId := by
    rw [hKeyCpi 9 (by decide), ← hKey0 9 (by decide)]
    exact (congrArg (fun p => readPubkey s (AccountView.keyPtr p)) ep9).symm.trans hCore
  have hCpiStartH : cpiStart.cpiHandler = hCpi :=
    (cpiHandler_eq_of_free (cpiFree_depWrites _ _ _) hWr).trans
      ((cpiHandler_eq_of_free (cpiFree_depInitReceipt _ _ _) hInit).trans
        (cpiHandler_eq_of_free (cpiFree_depPreInit _ _) hPre))
  have hSpC : 561 ≤ cpiStart.stackSp.toNat := by
    have := hStPre.1
    have := hWrStep.1
    have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hBig : 560 + 96 + 16 + 1 ≤ STACK_MEM_HI.toNat := by decide
    omega
  have hCpiRoom : StackRoom cpiStart 560 := ⟨by omega, Nat.le_trans hWrStep.2 hStPre.2⟩
  have hCpiNz : (560 : UInt64) < cpiStart.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
    change 560 < cpiStart.stackSp.toNat
    omega)
  have hKeyNe := nonDup_keys_ne (Nat.lt_of_lt_of_le (by decide : 3 < 10) hLen10)
    (Nat.lt_of_lt_of_le (by decide : 4 < 10) hLen10) (by decide) (hNd 3) (hNd 4)
  have hOpEq : poolDepositOp (if isBuf then 1 else 0) =
      if isBuf then IxOp.depositBuffer else IxOp.depositInsurance := by
    cases isBuf
    · rfl
    · rfl
  rw [ep9, hOpEq] at hCpiRun
  have hCpiByte := cpiDepositInsurance_opp_byte hv hSL hNd hKeyNe hDlCpi hSz4
    (hKeyCpi 3 (by decide)) (hKeyCpi 4 (by decide)) hK9Cpi hAuth hCpiStartH isBuf hCpiRoom hCpiNz
    hTblA hCpiRun hbFit hbDisj
  have hPre4 := slot4_disj_pool_rec hv hSL hNd hSz0 hSz1 hSz4 hbFit
  have hEqStart : cpiStart.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) +
      UInt64.ofNat bOff) =
      s.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) +
        UInt64.ofNat bOff) := hFrAll _ fun hOr => hOr.elim (by omega) (by rw [ep0, ep1]
                                                                          exact hPre4.2)
  refine ⟨by omega, hNd ⟨4, by decide⟩, ep4, ?_⟩
  rw [ep4, log64_mem hLogRun]
  exact hCpiByte.trans hEqStart

#print axioms handleDeposit_opp_byte

end Percolator.Verify.TypedInsQueueNiOppDep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsQueueNiOppDep."
