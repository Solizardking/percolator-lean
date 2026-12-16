import Percolator.Verify.AbstractInsQueueNiOppWdCpi
import Percolator.Verify.AbstractAuthenticModuleDepExtract
import Percolator.Verify.AbstractAuthenticModuleWithdraw
import LeanSVM.Verify.Hygiene
/-! Opposite-pool market byte preservation for compiled `InsuranceModule.handleDeposit`, plus the shared slot kit. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsQueueNiOppDep
open LeanSVM Verify MathSpecs Input Percolator InsuranceModule TypedChainComposition AbstractInsuranceSpecs
open TypedModuleMathAndIns AbstractAuthenticCorePoolFrame
  AbstractAuthenticModuleCpiStage AbstractAuthenticModuleCpiCalls
open AbstractAuthenticModuleLayout AbstractAuthenticModuleDepositStage AbstractAuthenticModuleWithdrawFrame
open AbstractAuthenticModuleDepExtract AbstractAuthenticModuleSlotRead AbstractCorePoolHistory
open AbstractShareLedgerIns AbstractInsQueueNiOppDepCpi AbstractInsQueueNiOppWdCpi
/-- Initial-state facts of a non-dup account slot: data length, key, and layout bounds. -/
theorem nonDupSlot_base_facts {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64} (hv :
    ValidSerializedInput s ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length) (hNd : (specs[k]'hk).isDup = false)
    : s.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) = (specs[k]'hk).dataLen ∧ readPubkey s
    (AccountView.keyPtr (accPtr ACC_MEM_LO specs k)) = (specs[k]'hk).key ∧ STACK_MEM_HI.toNat ≤ (accPtr ACC_MEM_LO specs
    k).toNat ∧ (accPtr ACC_MEM_LO specs k).toNat + 88 + (specs[k]'hk).dataLen.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat
    + (specs[k]'hk).stride.toNat ∧ (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'hk).stride.toNat < 2 ^ 64 := by
  have hb := nonDup_slot_bounds hv hk hNd
  have hs := hv.slotsValid k hk
  simp only [ValidAccSlot, hNd, Bool.false_eq_true, ↓reduceIte] at hs
  dsimp only at hb
  have hDl := hb.2.2.1
  rw [hDl] at hb
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨hDl, hs.2.2.2.2.1, by omega, by omega, hb.2.2.2.2.2⟩
/-- A field `[off, off + w)` inside a non-dup slot's header + data is a valid span. -/
theorem nonDupSlot_spanValid {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64} (hv : ValidSerializedInput
    s ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length) (hNd : (specs[k]'hk).isDup = false) (off w : UInt64)
    (hFit : off.toNat + w.toNat ≤ 88 + (specs[k]'hk).dataLen.toNat) : SpanValid (accPtr ACC_MEM_LO specs k + off) w :=
    by
  have hb := nonDupSlot_base_facts hv hk hNd
  have hAdd := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs k) (b := off) (by omega)
  exact ⟨by omega, by omega⟩
/-- Fields of two distinct non-dup slots are disjoint spans. -/
theorem nonDupSlot_spansDisjoint {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64} (hv :
    ValidSerializedInput s ACC_MEM_LO specs ixLen) {i j : Nat} (hi : i < specs.length) (hj : j < specs.length) (hne : i
    ≠ j) (hNi : (specs[i]'hi).isDup = false) (hNj : (specs[j]'hj).isDup = false) (oi wi oj wj : UInt64) (hfi : oi.toNat
    + wi.toNat ≤ 88 + (specs[i]'hi).dataLen.toNat) (hfj : oj.toNat + wj.toNat ≤ 88 + (specs[j]'hj).dataLen.toNat) :
    spansDisjoint (accPtr ACC_MEM_LO specs i + oi) wi (accPtr ACC_MEM_LO specs j + oj) wj := by
  have hbi := nonDupSlot_base_facts hv hi hNi
  have hbj := nonDupSlot_base_facts hv hj hNj
  have hd := slot_disj_other hv hi hj hne
  have hai := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs i) (b := oi) (by omega)
  have haj := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs j) (b := oj) (by omega)
  unfold spansDisjoint
  omega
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
  have hB (k : Nat) (hk : k < 10) := nonDupSlot_base_facts hv (Nat.lt_of_lt_of_le hk hLen) (hNd ⟨k, hk⟩)
  have hb0 := hB 0 (by decide)
  have hb1 := hB 1 (by decide)
  have hb4 := hB 4 (by decide)
  have hD04 := slot_disj_other hv (i := 0) (j := 4) (by omega) (by omega) (by decide)
  have hD14 := slot_disj_other hv (i := 1) (j := 4) (by omega) (by omega) (by decide)
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD (k : Nat) (h : (accPtr ACC_MEM_LO specs k).toNat + 88 < 2 ^ 64) :
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs k)).toNat = (accPtr ACC_MEM_LO specs k).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hD0 := hD 0 (by omega)
  have hD1 := hD 1 (by omega)
  have hD4 := hD 4 (by omega)
  have hX := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs 4)) (k := bOff) (by omega)
  refine ⟨by omega, fun h => h.elim (fun h0 => ?_) (fun h1 => ?_)⟩
  all_goals unfold inSpan at *
  all_goals omega
theorem log64_mem {a b c d e : UInt64} {s t : SvmState} (h : log64 a b c d e s = .ok () t) : t.mem = s.mem := by
  unfold log64 sysLog64 at h
  cases h
  rfl
/-- Reads surviving a frame that writes only the stack and the pool / receipt data: lengths, keys, market bytes. -/
theorem oppFrame_slot_reads {s cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64} (hv :
    ValidSerializedInput s ACC_MEM_LO specs ixLen) (hSL : 10 ≤ specs.length) (hNd : ∀ k : Fin 10, (specs[k.val]'(by
    omega)).isDup = false) (hSz0 : InsPoolOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat) (hSz1 :
    InsRecOff.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat) (hSz4 : MktOff.size.toNat ≤ (specs[4]'(by
    omega)).dataLen.toNat) (hFr : MemStackOr s cs fun x => inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
    InsPoolOff.size x ∨ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) InsRecOff.size x) : (∀ k : Fin 10,
    cs.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen) ∧ (∀ (k :
    Nat) (hk : k < 10), readPubkey cs (AccountView.keyPtr (accPtr ACC_MEM_LO specs k)) = (specs[k]'(by omega)).key) ∧ ∀
    {bOff : Nat}, bOff < MktOff.size.toNat → cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat
    bOff) = s.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff) := by
  have hB (k : Nat) (hk : k < 10) := nonDupSlot_base_facts hv (Nat.lt_of_lt_of_le hk hSL) (hNd ⟨k, hk⟩)
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
  refine ⟨fun k => ?_, fun k hk => ?_, fun hbFit => ?_⟩
  · have hbk := hB k.val k.isLt
    have hAdd := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs k.val) (b := ABI.accDataLenOffset) (by omega)
    exact (memStackOr_readU64_outside hFr (by omega) (by omega)
      (slot_hdr_disj_pool_rec hv hSL hNd hSz0 hSz1 k.isLt (by decide))).trans hbk.1
  · have hbk := hB k hk
    have hAdd := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs k) (b := ABI.accKeyOffset) (by omega)
    rw [AccountView.keyPtr]
    exact (memStackOr_readPubkey_outside hFr (by omega) (by omega)
      (slot_hdr_disj_pool_rec hv hSL hNd hSz0 hSz1 hk (by decide))).trans hbk.2.1
  · have hPre4 := slot4_disj_pool_rec hv hSL hNd hSz0 hSz1 hSz4 hbFit
    exact hFr _ fun hOr => hOr.elim (Nat.not_lt_of_le hPre4.1) hPre4.2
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
  have hR16 : StackRoom s 16 := ⟨(by decide : 16 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩
  obtain ⟨hAdm, hMktSz, ⟨navSt, hNavFr, hRecSzNav⟩, hStPre, hFrPre⟩ := depPreInit_facts hR16 hPre
  have hEqV : a = v := hAdm.parsed.unique hParse
  subst hEqV
  obtain ⟨b, hNdB, ep0, ep1, ep2, ep3, ep4, ep5, ep6, ep7, ep8, ep9, _⟩ := deposit_bundle bounds hAdm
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
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hRecSz0 : s.readU64 (a.receipt + ABI.accDataLenOffset) = InsRecOff.size := by
    have hb1 := hB 1 (by decide)
    have hAdd := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)
      (b := ABI.accDataLenOffset) (by omega)
    rw [← hRecSzNav, ep1]
    change s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset) =
      navSt.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset)
    exact (readU64_eq_of_memEqRange (by omega) fun y hy => symFrame_mem_above hNavFr (by
      unfold inSpan at hy
      omega) (Nat.le_refl _)).symm
  have hSz1 : InsRecOff.size.toNat ≤
      ((txAccSpecs c metas sg)[1]'(Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL)).dataLen.toNat := by
    rw [ep1] at hRecSz0
    exact Nat.le_of_eq (congrArg UInt64.toNat ((hB 1 (by decide)).1.symm.trans hRecSz0)).symm
  have hSz4 : MktOff.size.toNat ≤
      ((txAccSpecs c metas sg)[4]'(Nat.lt_of_lt_of_le (by decide : 4 < 10) hSL)).dataLen.toNat := by
    have h := UInt64.le_iff_toNat_le.mp hMktSz
    rw [ep4] at h
    exact (hB 4 (by decide)).1 ▸ h
  have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
  have hBig : 560 + 96 + 16 + 1 ≤ STACK_MEM_HI.toNat := by decide
  have hPrRoom : 97 ≤ priced.stackSp.toNat := by
    have := hStPre.1
    omega
  have hK : ABI.accKeyOffset.toNat + (32 : UInt64).toNat ≤ 88 := by decide
  have hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size :=
    ep0 ▸ nonDupSlot_spanValid hv (k := 0) (by omega) (hNd 0) ABI.accDataOffset InsPoolOff.size (by omega)
  have hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size :=
    ep1 ▸ nonDupSlot_spanValid hv (k := 1) (by omega) (hNd 1) ABI.accDataOffset InsRecOff.size (by omega)
  have hPoolRecD : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size :=
    ep0 ▸ ep1 ▸ nonDupSlot_spansDisjoint hv (i := 0) (j := 1) (by omega) (by omega) (by decide) (hNd 0) (hNd 1)
      ABI.accDataOffset InsPoolOff.size ABI.accDataOffset InsRecOff.size (by omega) (by omega)
  have hPoolKeySp : SpanValid a.pool.keyPtr 32 :=
    ep0 ▸ nonDupSlot_spanValid hv (k := 0) (by omega) (hNd 0) ABI.accKeyOffset 32 (Nat.le_add_right_of_le hK)
  have hOwnKeySp : SpanValid a.owner.keyPtr 32 :=
    ep2 ▸ nonDupSlot_spanValid hv (k := 2) (by omega) (hNd 2) ABI.accKeyOffset 32 (Nat.le_add_right_of_le hK)
  have hRecK (j : Nat) (hj : j < 10) (hne : 1 ≠ j) := nonDupSlot_spansDisjoint hv (i := 1) (j := j) (by omega)
    (by omega) hne (hNd 1) (hNd ⟨j, hj⟩) ABI.accDataOffset InsRecOff.size ABI.accKeyOffset 32 (by omega)
    (Nat.le_add_right_of_le hK)
  have hRecPoolK : spansDisjoint a.receipt.dataPtr InsRecOff.size a.pool.keyPtr 32 :=
    ep1 ▸ ep0 ▸ hRecK 0 (by decide) (by decide)
  have hRecOwnK : spansDisjoint a.receipt.dataPtr InsRecOff.size a.owner.keyPtr 32 :=
    ep1 ▸ ep2 ▸ hRecK 2 (by decide) (by decide)
  have hInitBody := SvmPeel.bind_loadU32_ok (show _ from (by
    unfold depInitReceipt at hInit
    exact hInit))
  obtain ⟨hWrFr, hWrStep, _⟩ := ins_deposit_init_writes_frame hPrRoom hStPre.2 hPoolSp hRecSp hPoolRecD
    hPoolKeySp hOwnKeySp hRecPoolK hRecOwnK hInitBody hWr
  have hInitSp : inited.stackSp = priced.stackSp := (ins_deposit_initialize_frame hPoolSp hRecSp hPoolRecD
    hPoolKeySp hOwnKeySp hRecPoolK hRecOwnK hInitBody).2.1
  have hTblA := depWrites_table (hInitSp ▸ hPrRoom) (hInitSp ▸ hStPre.2) hWr
  rw [ep3, ep4, ep2, ep5, ep6, ep7, ep8] at hTblA
  have hPreM : MemStackOr s priced (fun _ => False) := fun x hx =>
    hFrPre.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt (Nat.le_refl _)) id)
  have hFrAll := (hPreM.weaken fun _ hf => False.elim hf).trans_same hWrFr
  rw [ep0, ep1] at hFrAll
  obtain ⟨hDlCpi, hKeyCpi, hByte⟩ := oppFrame_slot_reads hv hSL hNd hSz0 hSz1 hSz4 hFrAll
  rw [ep9] at hCore hCpiRun
  have hCpiStartH : cpiStart.cpiHandler = hCpi :=
    (cpiHandler_eq_of_free (cpiFree_depWrites _ _ _) hWr).trans
      ((cpiHandler_eq_of_free (cpiFree_depInitReceipt _ _ _) hInit).trans
        (cpiHandler_eq_of_free (cpiFree_depPreInit _ _) hPre))
  have hSpC : 561 ≤ cpiStart.stackSp.toNat := by
    have := hStPre.1
    have := hWrStep.1
    omega
  have hOpEq : poolDepositOp (if isBuf then 1 else 0) =
      if isBuf then IxOp.depositBuffer else IxOp.depositInsurance := by
    cases isBuf
    all_goals rfl
  rw [hOpEq] at hCpiRun
  refine ⟨by omega, hNd ⟨4, by decide⟩, ep4, ?_⟩
  rw [ep4, log64_mem hLogRun]
  exact (cpiDepositInsurance_opp_byte hv hSL hNd (nonDup_keys_ne (by omega) (by omega) (by decide) (hNd 3) (hNd 4))
    hDlCpi hSz4 (hKeyCpi 3 (by decide)) (hKeyCpi 4 (by decide))
    ((hKeyCpi 9 (by decide)).trans ((hB 9 (by decide)).2.1.symm.trans hCore)) hAuth hCpiStartH isBuf
    ⟨by omega, Nat.le_trans hWrStep.2 hStPre.2⟩ (UInt64.lt_iff_toNat_lt.mpr (by
      change 560 < cpiStart.stackSp.toNat
      omega)) hTblA hCpiRun hbFit hbDisj).trans (hByte hbFit)
end Percolator.Verify.AbstractInsQueueNiOppDep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsQueueNiOppDep."
