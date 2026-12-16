import Percolator.Verify.AbstractVaultLinkedDepositPre
import Percolator.Verify.AbstractVaultLinkedDepositCpi
import Percolator.Verify.AbstractVaultLinkedDepositSlots
import Percolator.Verify.AbstractLinkedCpi7CollateralRefine
import Percolator.Verify.AbstractInsLinkedDeposit
import LeanSVM.Verify.Hygiene

/-!
Compiled `PercolatorVault` Op 2 (`DepositVault`) with its linked Core Op 6 `DepositCollateral` CPI, refined to
the exact top-level `AbstractCoreStep` over `AbsRel` (Issue #176).

The handler run is on `serializeLinkedCoreTx` under the linked Core handler
`calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler`. No `TypedWorld` invariant, snapshot or
postcondition is assumed, and both the first-deposit and the priced arm are covered. The premises on the
pre-state are the invoked Core program key at account 9 and a classic-SPL vault for the DEX at account 4.
-/
namespace Percolator.Verify.AbstractVaultLinkedDeposit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.PercolatorVault Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractShareLedgerVaultDeposit Percolator.Verify.AbstractVaultQueueCpiPriv
open Percolator.Verify.AbstractAuthenticModuleSlotRead Percolator.Verify.AbstractVaultDeposit
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractInsLinkedDeposit Percolator.Verify.AbstractLinkedCpi7Bridge
open Percolator.Verify.AbstractLinkedCpi7CollateralRefine Percolator.Verify.AbstractVaultLinkedDepositTx
open Percolator.Verify.AbstractVaultLinkedDepositPre Percolator.Verify.AbstractVaultLinkedDepositCpi
open Percolator.Verify.AbstractVaultLinkedDepositSlots Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractCoreShareFrame

/-- Receipt queue and share words at the pre-CPI state `t` against the entry state `s`: the queue is empty
    for a fresh receipt and unchanged otherwise, and an existing receipt has the receipt magic and at least
    its entry shares. -/
def RecWords (s t : SvmState) (rD : Ptr) : Prop :=
  t.readU64 (rD + PvRecOff.pendingWithdrawShares) =
    (if s.readU32 (rD + PvRecOff.magic) == 0 then 0 else s.readU64 (rD + PvRecOff.pendingWithdrawShares)) ∧
  (s.readU32 (rD + PvRecOff.magic) ≠ 0 → s.readU32 (rD + PvRecOff.magic) = MAGIC_PVREC ∧
    (s.readU64 (rD + PvRecOff.shares)).toNat ≤ (t.readU64 (rD + PvRecOff.shares)).toNat)

/-- **Linked vault deposit, full export.** Besides the Core step of `vault_deposit_linked_core_refines`, the
    pre-CPI state `staged` and what the share projection needs: slots 0 to 9 are canonical, the vault and the
    receipt are writable accounts of the vault program of sizes 304 and 152, memory above the stack changed
    only inside their data, the receipt queue and share words at `staged`, the frame of every key off the
    four Core / SPL accounts, and the share frame of the CPI. -/
theorem vault_deposit_linked_full {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {post : SvmState} {w : AbstractWorld}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : vaultId ≠ coreId) (hNeSpl : vaultId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hCore9 : metaKeyOrZero metas 9 = coreId)
    (hV : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 4))
    (hRun : PercolatorVault.handleDepositVault ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCore coreId)) = .ok () post) :
    ∃ (hLen : 10 ≤ metas.length) (staged : SvmState),
      (∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
        Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false) ∧
      metaIsWritable metas (metas[0]'(by omega)).key = true ∧
      metaIsWritable metas (metas[1]'(by omega)).key = true ∧
      (c.acctOrEmpty (metas[0]'(by omega)).key).owner = vaultId ∧
      (c.acctOrEmpty (metas[1]'(by omega)).key).owner = vaultId ∧
      MemStackOr (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCore coreId)) staged (fun x =>
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0))
          ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1))
          ((txAccSpecs c metas sg)[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x) ∧
      (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = PvOff.size.toNat ∧
      (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PvRecOff.size.toNat ∧
      RecWords (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCore coreId)) staged
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)) ∧
      ∃ w', AbsRel coreId (commitTx c metas sg post) w' ∧ AbstractCoreStep w w' ∧
        (∀ key, key ≠ (metas[4]'(by omega)).key → key ≠ (metas[5]'(by omega)).key →
          key ≠ (metas[3]'(by omega)).key → key ≠ (metas[7]'(by omega)).key →
          (commitTx c metas sg post).accts key = (commitTx c metas sg staged).accts key) ∧
        (∀ track, CoreSep coreId track →
          sharesOf track (commitTx c metas sg post) = sharesOf track (commitTx c metas sg staged)) := by
  let s := serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCore coreId)
  obtain ⟨a, adm, hBody⟩ := deposit_handler_split hRun
  obtain ⟨hLen, hNd, hN, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, ep⟩ := vault_deposit_slots bounds adm
  have hSL : 10 ≤ (txAccSpecs c metas sg).length := (txAccSpecs_length c metas sg).symm ▸ hLen
  have hKey (j : Fin 10) : metaKeyOrZero metas j.val = (metas[j.val]'(by omega)).key := by
    unfold metaKeyOrZero
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix vaultId (linkedCore coreId) bounds
  have hb (k : Nat) (hk : k < 10) := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le hk hSL) (hNd ⟨k, hk⟩)
  have hHdr (j : Fin 10) := linked_slot_header (coreId := coreId) (modId := vaultId) (hCpi := linkedCore coreId)
    bounds (by omega) (hNd j)
  have hSz0 : PvOff.size.toNat ≤ ((txAccSpecs c metas sg)[0]'(by omega)).dataLen.toNat := by
    have hbk := hb 0 (by decide)
    dsimp only at hbk
    have h := adm.poolLength
    rw [e0] at h
    exact Nat.le_of_eq (congrArg UInt64.toNat (hbk.2.2.1.symm.trans h)).symm
  have hSz1 : PvRecOff.size.toNat ≤ ((txAccSpecs c metas sg)[1]'(by omega)).dataLen.toNat := by
    have hbk := hb 1 (by decide)
    dsimp only at hbk
    have h := adm.recLength
    rw [e1] at h
    exact Nat.le_of_eq (congrArg UInt64.toNat (hbk.2.2.1.symm.trans h)).symm
  have hC : ABI.accDataOffset.toNat = 88 ∧ PvOff.size.toNat = 304 ∧ PvRecOff.size.toNat = 152 ∧
      ABI.accKeyOffset.toNat = 8 := by decide
  have hSlotV (k : Nat) (hk : k < 10) (off w0 : UInt64)
      (hf : off.toNat + w0.toNat ≤ 88 + ((txAccSpecs c metas sg)[k]'(by omega)).dataLen.toNat) :=
    slot_subspan_valid (k := k) bounds (by omega) (hNd ⟨k, hk⟩) (off := off) (w0 := w0) hf
  have hK32 (k : Nat) (hk : k < 10) : ABI.accKeyOffset.toNat + (32 : UInt64).toNat ≤
      88 + ((txAccSpecs c metas sg)[k]'(by omega)).dataLen.toNat :=
    Nat.le_trans (by decide) (Nat.le_add_right 88 _)
  have hDisjK (j : Nat) (hj : j < 10) (hne : 1 ≠ j) :=
    slot_subspans_disj (i := 1) (j := j) bounds (by omega) (by omega) hne (hNd 1) (hNd ⟨j, hj⟩)
      (oi := ABI.accDataOffset) (wi := PvRecOff.size) (oj := ABI.accKeyOffset) (wj := 32)
      (by omega) (hK32 j hj)
  have hPoolSp : SpanValid a.vault.dataPtr PvOff.size :=
    e0 ▸ hSlotV 0 (by decide) ABI.accDataOffset PvOff.size (by omega)
  have hRecSp : SpanValid a.receipt.dataPtr PvRecOff.size :=
    e1 ▸ hSlotV 1 (by decide) ABI.accDataOffset PvRecOff.size (by omega)
  have hSep : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size :=
    e0 ▸ e1 ▸ slot_subspans_disj (i := 0) (j := 1) bounds (by omega) (by omega) (by decide)
      (hNd 0) (hNd 1) (oi := ABI.accDataOffset) (wi := PvOff.size)
      (oj := ABI.accDataOffset) (wj := PvRecOff.size) (by omega) (by omega)
  have hSep' : spansDisjoint a.receipt.dataPtr PvRecOff.size a.vault.dataPtr PvOff.size := by
    unfold spansDisjoint at hSep ⊢
    omega
  have hRoom : StackRoom s 4000 := ⟨by
    change 4000 ≤ STACK_MEM_HI.toNat
    decide, Nat.le_refl _⟩
  obtain ⟨staged, accs, hFr0, hPrivCfg, hTx, hStRoom, ⟨t0, t1, t2, t3, t4, t5, t6⟩, hCpi, hWp, hWs⟩ :=
    deposit_body_to_cpi_words hPoolSp hRecSp hSep hSep'
      (e0 ▸ hSlotV 0 (by decide) ABI.accKeyOffset 32 (hK32 0 (by decide)))
      (e2 ▸ hSlotV 2 (by decide) ABI.accKeyOffset 32 (hK32 2 (by decide)))
      (e1 ▸ e0 ▸ hDisjK 0 (by decide) (by decide)) (e1 ▸ e2 ▸ hDisjK 2 (by decide) (by decide))
      hRoom (hN ▸ bounds.1) adm.count hBody
  rw [e4] at t0
  rw [e5] at t1
  rw [e2] at t2
  rw [e3] at t3
  rw [e6] at t4
  rw [e7] at t5
  rw [e8] at t6
  have hMem (k : Nat) (hk : k < 10) :
      WireAuto.CpiBufAuto.inAccMem (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) 88 := by
    have hbk := hb k hk
    dsimp only at hbk
    rw [hbk.2.2.1] at hbk
    exact ⟨by omega, by omega⟩
  have h1208 : (1208 : UInt64).toNat = 1208 := rfl
  obtain ⟨u, hWire, hSys, uTx, uLk, hOp, hAmt⟩ := deposit_cpi_linked_spec (pp := a.percProg)
    (amount := s.readU64 (a.ix.ptr + 1)) ⟨by
      have := hStRoom.1
      omega, hStRoom.2⟩ (UInt64.lt_iff_toNat_lt.mpr (by
      have := hStRoom.1
      omega)) (fun v hvm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvm
      rcases hvm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hMem 4 (by decide)
      · exact hMem 5 (by decide)
      · exact hMem 2 (by decide)
      · exact hMem 3 (by decide)
      · exact hMem 6 (by decide)
      · exact hMem 7 (by decide)
      · exact hMem 8 (by decide)) t0 t1 t2 t3 t4 t5 t6 hCpi
  rw [e9] at hWire
  have hFr : MemStackOr s staged (fun x =>
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0))
        ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1))
        ((txAccSpecs c metas sg)[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x) :=
    hFr0.weaken fun x hx => hx.imp
      (fun h => ⟨(e0 ▸ h).1, Nat.lt_of_lt_of_le (e0 ▸ h).2 (Nat.add_le_add_left hSz0 _)⟩)
      (fun h => ⟨(e1 ▸ h).1, Nat.lt_of_lt_of_le (e1 ▸ h).2 (Nat.add_le_add_left hSz1 _)⟩)
  have hProgEq : readPubkey s (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size) =
      vaultId := serializeTx_progId_eq c metas sg ix vaultId bounds
  have hOwn0 : (c.acctOrEmpty (metas[0]'(by omega)).key).owner = vaultId := by
    have h := adm.poolOwned
    rw [e0, ep] at h
    exact (hHdr ⟨0, by decide⟩).2.1.symm.trans (h.trans hProgEq)
  have hOwn1 : (c.acctOrEmpty (metas[1]'(by omega)).key).owner = vaultId := by
    have h := adm.recOwned
    rw [e1, ep] at h
    exact (hHdr ⟨1, by decide⟩).2.1.symm.trans (h.trans hProgEq)
  have hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true := (hHdr 0).2.2.2.2 (e0 ▸ adm.wp)
  have hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true := (hHdr 1).2.2.2.2 (e1 ▸ adm.wr)
  have hDp : (staged.stackSp - 1208 + 1120).toNat + 9 ≤ STACK_MEM_HI.toNat := by
    have h1 := hStRoom.1
    have h2 := hStRoom.2
    have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hSub : (staged.stackSp - 1208).toNat = staged.stackSp.toNat - 1208 := u64_sub_toNat_noWrap (by omega)
    have hAdd : (staged.stackSp - 1208 + 1120).toNat = (staged.stackSp - 1208).toNat + 1120 :=
      u64_add_toNat_noWrap (by
        change (staged.stackSp - 1208).toNat + 1120 < 2 ^ 64
        omega)
    omega
  obtain ⟨w', hR', hStep, hOth, hShare⟩ :=
    linked_collateral_deposit_full (j0 := 4) (j1 := 5) (j2 := 2) (j3 := 3) (j4 := 6) (j5 := 7) (j6 := 8)
      bounds hLen hNd hW0 hW1 (by
        unfold Distinct7
        decide) ((hKey 9).symm.trans hCore9) hFr hStRoom.2 hDp hWire
      ((hWire.handler.trans hPrivCfg.1).trans rfl) ((uLk.trans hPrivCfg.2.2).trans rfl)
      ((uTx.trans hTx).trans rfl) hPrivCfg.2.1 hOp hAmt hSys hR hOwn0 hOwn1 hNeCore hNeSpl hNe22
      ((hKey 4) ▸ lift_single_vault_spl hR hV)
  have hSzEq (k : Nat) (hk : k < 10) {sz : UInt64}
      (h : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + ABI.accDataLenOffset) = sz) :
      (c.acctOrEmpty (metas[k]'(by omega)).key).data.size = sz.toNat := by
    have hEq := congrArg UInt64.toNat ((hHdr ⟨k, hk⟩).2.2.1.symm.trans h)
    have hLt : (c.acctOrEmpty (metas[k]'(by omega)).key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
      bounds.2.1 _ (List.getElem_mem _)
    dsimp only at hEq
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hLt)] at hEq
    exact hEq
  rw [e1] at hWp hWs
  exact ⟨hLen, staged, hNd, hW0, hW1, hOwn0, hOwn1, hFr, hSzEq 0 (by decide) (e0 ▸ adm.poolLength),
    hSzEq 1 (by decide) (e1 ▸ adm.recLength), ⟨hWp, hWs⟩, w', hR', hStep, hOth, hShare⟩

/-- **Linked vault deposit as a top-level Core step**: every successful compiled `handleDepositVault` on a
    linked Core transaction commits a chain whose Core world is reached by the exact `AbstractCoreStep`
    (`DepositCollateral`) from the pre-state world. -/
theorem vault_deposit_linked_core_refines {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {post : SvmState} {w : AbstractWorld}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : vaultId ≠ coreId) (hNeSpl : vaultId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hCore9 : metaKeyOrZero metas 9 = coreId)
    (hV : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 4))
    (hRun : PercolatorVault.handleDepositVault ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCore coreId)) = .ok () post) :
    ∃ w', AbsRel coreId (commitTx c metas sg post) w' ∧ AbstractCoreStep w w' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, w', hR', hStep, -⟩ :=
    vault_deposit_linked_full hR bounds hNeCore hNeSpl hNe22 hCore9 hV hRun
  exact ⟨w', hR', hStep⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedDeposit."
end Percolator.Verify.AbstractVaultLinkedDeposit
