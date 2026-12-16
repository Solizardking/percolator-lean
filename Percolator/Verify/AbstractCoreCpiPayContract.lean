import Percolator.Verify.AbstractCoreCpiPayPeel

/-! Part 1 of #101: compiled Core discharges `PayContract` for the Insurance/Buffer pool withdraw CPI. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe
  getClockSlot
open LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.InsuranceModule Percolator.Verify.AbstractInsWithdrawPayment

/-- `uomega` after unfolding every local `let` abbreviation (slot pointers, `specs`, `inv`). -/
local macro "zomega" : tactic => `(tactic| (
  dsimp +zetaDelta only [spansDisjoint, inSpan, stackOrRegion, SplTokenSpecs.SplTransferFootprintGen] at *
  uomega))

/-- **Direct Discharge (`AbstractInsWithdrawPayment.PayContract`, #82-A)**: any successful Core CPI via
    `calleeLinkedProgramCpiHandler (accKey P percProg) Core.dispatch fallback` satisfies exact vault
    debit, destination credit, and market cash bucket debit! -/
theorem core_discharges_PayContract {kind : UInt8} {P : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {payout : UInt64}
    {fallback : VerifyCpiHandler}
    (hHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hProgMem : inAccMem percProg 88)
    (hHandler : P.cpiHandler = calleeLinkedProgramCpiHandler (accKey P percProg) Core.dispatch fallback)
    (G : CorePoolPayGeom kind P dex mkt pool destTok mint vault tokProg) :
    AbstractInsWithdrawPayment.PayContract kind P percProg dex mkt pool destTok mint vault tokProg payout := by
  intro u prop wire hBytes hCall
  rw [hHandler] at hCall
  have hProg := cpi7_isProgInv hHi hProgMem wire
  obtain ⟨cs, cs', hM, hv, hDisp, rfl⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok (accKey P percProg) Core.dispatch fallback u.mem prop _ hProg hCall
  obtain ⟨hResOk, _, _, _, _⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok_resolved (accKey P percProg) Core.dispatch fallback u.mem
      (commitCpiCalleeWritable u.mem _ cs') _ hProg hCall
  let views := cpi7V dex mkt pool destTok mint vault tokProg
  have hWins : ∀ a ∈ views, AccWindow a := fun a ha => AccWindow.of_inAccMem88 (G.mems a ha)
  obtain ⟨hResP, hLenIP, hSpecsP, hNdI, hInfosP⟩ := cpi7_resolve_positional wire hHi hWins G.nodup
  obtain ⟨hSLen, hIAll, _, hSlotStr, _, hStr88⟩ := cpi7_slot_str_disj hHi hWins G.nodup hM wire
  obtain ⟨hND, hKeys, _, hLens, _, _, _, _, _, _, _, _⟩ :=
    cpi7_valid_slot_meta wire hHi hWins G.nodup hResOk hM
  obtain ⟨hPix, hUnp, _⟩ := valid7_parse_and_unpack hv hSLen (fun k => (hND k).2)
  obtain ⟨hOp, hAmt⟩ := cpi7_ix_read wire wire.dataLen hBytes hM
  have hFields := marshalCpiCalleeState_fields hM
  let inv := (WL P dex mkt pool destTok mint vault tokProg).call.inv u
  let specs := cpiCalleeAccSpecs u.mem inv
  let c0 := accPtr ACC_MEM_LO specs 0
  let c1 := accPtr ACC_MEM_LO specs 1
  let c3 := accPtr ACC_MEM_LO specs 3
  let c5 := accPtr ACC_MEM_LO specs 5
  have hSlotBnd := fun k (hk : k < 7) => cpi7_slot_bnd hv (k := k) (hSLen.symm ▸ hk) (hStr88 k hk)
  have hDisjSlotNat := fun {i j : Nat} (hi : i < 7) (hj : j < 7) =>
    hv.slots_disjoint (i := i) (j := j) (hSLen.symm ▸ hi) (hSLen.symm ▸ hj)
  have hS1 := hSlotStr 1 (by decide) mkt _ rfl rfl
  let dTotOff := if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer
  have hIx1 := Eq.mpr (congrArg (1 ≤ ·.toNat) wire.dataLen) (by decide : 1 ≤ (9 : UInt64).toNat)
  obtain ⟨cs3, hCs3Eq, hSpl, hNe53, hTok6, hDexLenCs, _⟩ :=
    core_pool_peel (kind := kind) (hKeys.2.2.2.2.2.2.trans G.tokId) hPix hIx1 hOp hUnp hAmt hDisp
  have hS0 := hSlotStr 0 (by decide) dex DexOff.size rfl (hLens.1.symm.trans hDexLenCs)
  have hC0T : dTotOff.toNat + 8 ≤ 136 := (pool_off_fits kind).2.2
  have hB0 := hSlotBnd 0 (by decide)
  have hB1 := hSlotBnd 1 (by decide)
  have hB3 := hSlotBnd 3 (by decide)
  have hB4 := hSlotBnd 4 (by decide)
  have hB5 := hSlotBnd 5 (by decide)
  have hB6 := hSlotBnd 6 (by decide)
  have := G.mFit
  have := G.vFit
  have := G.dFit
  have hGAt : ∀ (k : Nat) (hk : k < 7) {v : AccountView}, views[k]? = some v →
      88 + (P.readU64 (v + ABI.accDataLenOffset)).toNat + 10240 ≤ (specs[k]'(hSLen.symm ▸ hk)).stride.toNat :=
    fun k hk v hVk => by
      have hG := cpi7_stride_ge88 hM hResP hSpecsP (hSLen.symm ▸ hk)
      obtain ⟨_, hV⟩ := List.getElem_of_getElem? hVk
      rw [getElem_eq_of_eq hInfosP (hLenIP.symm ▸ hk),
        expectedCpiInfosList_getElem_dataLen P _ views k _, hV] at hG
      zomega
  have := hGAt 5 (by decide) rfl
  have := hGAt 3 (by decide) rfl
  have := hGAt 4 (by decide) rfl
  have hMcNW := dataPtr_add_toNat (a := c1) (off := poolCashOff kind) (by zomega)
  have hDtNW := dataPtr_add_toNat (a := c0) (off := dTotOff) (by zomega)
  have hVbNW := dataPtr_add_toNat (a := c0) (off := DexOff.vaultBalance) (by zomega)
  have hCs1Sub : MemStackOr cs cs3 (fun x =>
      inSpan (AccountView.dataPtr c1 + poolCashOff kind) 8 x ∨
      inSpan (AccountView.dataPtr c0 + dTotOff) 8 x ∨
      inSpan (AccountView.dataPtr c0 + DexOff.vaultBalance) 8 x) := by
    rw [hCs3Eq]
    exact (memStackOr_writeU64 _ (by zomega)).trans_union
      ((memStackOr_writeU64 _ (by zomega)).trans_union (memStackOr_writeU64 _ (by zomega)))
  have hKeep64 : ∀ {k : Nat} (hk : k < 7), k ≠ 0 → k ≠ 1 → ∀ (a : UInt64),
      (accPtr ACC_MEM_LO specs k).toNat ≤ a.toNat →
      a.toNat + 8 ≤ (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'(hSLen.symm ▸ hk)).stride.toNat →
      cs3.readU64 a = cs.readU64 a :=
    fun {k} hk hk0 hk1 a _ _ => by
      have hDj0 := hDisjSlotNat hk (by decide : 0 < 7) hk0
      have hDj1 := hDisjSlotNat hk (by decide : 1 < 7) hk1
      have := hSlotBnd k hk
      exact readU64_eq_of_memEqRange (by zomega) fun x hx => hCs1Sub x fun hSR => by zomega
  have hKeyKeep : ∀ {k : Nat} (hk : k < 7), k ≠ 0 → k ≠ 1 →
      accKey cs3 (accPtr ACC_MEM_LO specs k) = accKey cs (accPtr ACC_MEM_LO specs k) := fun {k} hk hk0 hk1 => by
    have hDj0 := hDisjSlotNat hk (by decide : 0 < 7) hk0
    have hDj1 := hDisjSlotNat hk (by decide : 1 < 7) hk1
    have := hSlotBnd k hk
    have := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs k) (b := ABI.accKeyOffset) (by zomega)
    unfold accKey AccountView.keyPtr
    exact readPubkey_eq_of_memEqRange (by zomega) fun x hx => hCs1Sub x fun hSR => by zomega
  have := u64_add_toNat_noWrap (a := c5) (b := ABI.accDataLenOffset) (by zomega)
  have := u64_add_toNat_noWrap (a := c3) (b := ABI.accDataLenOffset) (by zomega)
  have := dataPtr_add_toNat (a := c5) (off := 64) (by zomega)
  have := dataPtr_add_toNat (a := c3) (off := 64) (by zomega)
  have hLen5 := (hKeep64 (by decide : 5 < 7) (by decide) (by decide) _ (by zomega) (by zomega)).trans hLens.2.2.2.2
  have hLen3 := (hKeep64 (by decide : 3 < 7) (by decide) (by decide) _ (by zomega) (by zomega)).trans hLens.2.2.1
  have hDj53 := hDisjSlotNat (by decide : 5 < 7) (by decide : 3 < 7) (by decide)
  have hSeed8 : (AccountView.keyPtr c0).toNat = c0.toNat + 8 := u64_add_toNat_noWrap (by zomega)
  obtain ⟨_, _, _, _, _, _, hVBal', hDBal', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGenFrame,
      _, _, _, _, _, _, _⟩ :=
    SplTokenSpecs.tokenTransferCheckedSigned_general_ok
      (defaultCpiHandler_satisfies_cpiPolicyAgave (accKey P percProg)) (hCs3Eq ▸ hFields.2.2.2.2.2)
      (by simpa [hCs3Eq, poolWrite3, hFields.2.2.1] using (by decide : 449 ≤ STACK_MEM_HI.toNat))
      (by simp [hCs3Eq, poolWrite3, hFields.2.2.1])
      hB6.1 (by zomega) ((hKeyKeep (by decide) (by decide) (by decide)).trans hTok6)
      hB5.1 (hLen5 ▸ by zomega) hB3.1 (hLen3 ▸ by zomega) hB4.1 (by zomega) hB5.1 (by zomega)
      (by zomega)
      (by zomega)
      (by rwa [hKeyKeep (by decide) (by decide) (by decide), hKeyKeep (by decide) (by decide) (by decide)])
      (by zomega) hSpl
  have hCashC1' : cs'.readU64 (AccountView.dataPtr c1 + poolCashOff kind) =
      cs.readU64 (AccountView.dataPtr c1 + poolCashOff kind) - payout := by
    have hDj15 := hDisjSlotNat (by decide : 1 < 7) (by decide : 5 < 7) (by decide)
    have hDj13 := hDisjSlotNat (by decide : 1 < 7) (by decide : 3 < 7) (by decide)
    have hDj10 := hDisjSlotNat (by decide : 1 < 7) (by decide : 0 < 7) (by decide)
    have := u64_add_toNat_noWrap (a := c5) (b := ABI.accLamportsOffset) (by zomega)
    have := u64_add_toNat_noWrap (a := c3) (b := ABI.accLamportsOffset) (by zomega)
    refine (readU64_eq_of_memEqRange (by zomega) fun x hx => hGenFrame x (by zomega) fun hFt => by zomega).trans ?_
    rw [hCs3Eq, poolWrite3, readU64_writeU64_disjoint_span _ _ _ _ (by zomega) (by zomega) (by zomega),
      readU64_writeU64_disjoint_span _ _ _ _ (by zomega) (by zomega) (by zomega),
      SvmState.readU64_writeU64_same]
  have rb := cpi7_commit_word (cs' := cs') hHi G.mems G.nodup G.lens G.slotsDisj wire hM hResOk
  obtain ⟨hRb5, hCs5⟩ := rb 5 (by decide) vault rfl (by decide) SPL_TOKEN_AMOUNT_OFF (Nat.le_trans (by decide) G.vFit)
  obtain ⟨hRb3, hCs3⟩ := rb 3 (by decide) destTok rfl (by decide) SPL_TOKEN_AMOUNT_OFF (Nat.le_trans (by decide) G.dFit)
  obtain ⟨hRb1, hCs1⟩ := rb 1 (by decide) mkt rfl (by decide) (poolCashOff kind) G.mFit
  exact ⟨hRb5.trans (hVBal'.trans (congrArg (· - payout)
      ((hKeep64 (by decide : 5 < 7) (by decide) (by decide) _ (by zomega) (by zomega)).trans hCs5))),
    hRb3.trans (hDBal'.trans (congrArg (· + payout)
      ((hKeep64 (by decide : 3 < 7) (by decide) (by decide) _ (by zomega) (by zomega)).trans hCs3))),
    hRb1.trans (hCashC1'.trans (congrArg (· - payout) hCs1))⟩

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
