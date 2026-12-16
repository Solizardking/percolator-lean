import Percolator.Verify.AbstractAuthenticModuleDepositExec
import Percolator.Verify.AbstractInsLinkedCpiPool
import Percolator.Verify.AbstractCoreHelpers
import LeanSVM.Verify.Hygiene

/-!
Compiled `InsuranceModule` Op 1 (`Deposit`, insurance or buffer pool kind) with its linked Core Op 8 / 24 CPI,
refined to the exact top-level Core `AbstractPoolStep` over `AbsRel` (Issue #176).

The handler run is on `serializeLinkedCoreTx` under the linked Core handler
`calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler`. No `TypedWorld` invariant, snapshot or
postcondition is assumed. The premises on the pre-state are the invoked Core program key at account 9, a
positive pool supply (a first deposit into an empty pool is not covered), and a classic-SPL vault for the DEX
at account 3.
-/
namespace Percolator.Verify.AbstractInsLinkedDeposit

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticModuleLayout Percolator.Verify.AbstractAuthenticModuleDepositStage
open Percolator.Verify.AbstractAuthenticLinkedStage Percolator.Verify.AbstractAuthenticLinkedCpiPost
open Percolator.Verify.AbstractAuthenticLinkedMetaPres Percolator.Verify.AbstractAuthenticModulePoolHelpers
open Percolator.Verify.AbstractAuthenticModuleSlotRead Percolator.Verify.AbstractAuthenticModuleDepExtract
open Percolator.Verify.AbstractAuthenticModulePoolNav Percolator.Verify.AbstractAuthenticModuleCpiCalls
open Percolator.Verify.AbstractAuthenticModuleDepositExec
open Percolator.Verify.AbstractShareLedgerIns Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedCorePoolNavComplete
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCorePoolOps Percolator.Verify.AbstractInsLinkedCpiPool
open Percolator.Verify.AbstractShareLedgerTrace

/-- The linked Core handler every CPI-backed companion step runs under. -/
abbrev linkedCore (coreId : Pubkey) : VerifyCpiHandler :=
  calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler

theorem ins_deposit_linked_core_refines {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {post : SvmState} {w : AbstractWorld} (isBuf : Bool)
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : modId ≠ coreId) (hNeSpl : modId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hCore9 : metaKeyOrZero metas 9 = coreId)
    (hTot : 0 < insTotalShares c (metaKeyOrZero metas 0))
    (hV : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 3))
    (hRun : handleDepositK (if isBuf then 1 else 0) ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix modId (linkedCore coreId)) = .ok () post) :
    ∃ w', AbsRel coreId (commitTx c metas sg post) w' ∧ AbstractPoolStep w w' := by
  let s := serializeLinkedCoreTx coreId c metas sg ix modId (linkedCore coreId)
  let _ := hTot
  rw [handleDepositK_eq_stages] at hRun
  obtain ⟨⟨a, amount, minted, newTot, nav⟩, priced, hPre, hRest1⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, inited, hInit, hRest2⟩ := (bind_ok_iff ..).mp hRest1
  obtain ⟨accs7, cpiStart, hWr, hRest3⟩ := (bind_ok_iff ..).mp hRest2
  obtain ⟨⟨⟩, cpiEnd, hCpiRun, hLogRun⟩ := (bind_ok_iff ..).mp hRest3
  rw [show commitTx c metas sg post = commitTx c metas sg cpiEnd from
    commitTx_eq_of_mem_eq c metas sg (log64_mem_eq hLogRun)]
  have hR16 : StackRoom s 16 := ⟨by
      change 16 ≤ STACK_MEM_HI.toNat
      decide, Nat.le_refl _⟩
  obtain ⟨hAdm, _, hStPre, hFrPre, _, _, _, _, navSt, hNavFr, hRecSzNav, hRecOwnNav, _, _⟩ :=
    depPreInit_core hR16 hPre
  obtain ⟨b, hNdB, ep0, ep1, ep2, ep3, ep4, ep5, ep6, ep7, ep8, ep9, epP⟩ := linked_deposit_bundle bounds hAdm
  dsimp only [TxSlotBundle.slotPtr, TxSlotBundle.progIdPtr, TxSlotBundle.specs]
    at ep0 ep1 ep2 ep3 ep4 ep5 ep6 ep7 ep8 ep9 epP
  have hLen10 : 10 ≤ metas.length := b.hLen
  have hSL : 10 ≤ (txAccSpecs c metas sg).length := (txAccSpecs_length c metas sg).symm ▸ hLen10
  have hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen10)).isDup = false := fun j => b.hNonDup j (hNdB j)
  have hKey (j : Fin 10) : metaKeyOrZero metas j.val = (metas[j.val]'(by omega)).key := by
    unfold metaKeyOrZero
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId (linkedCore coreId) bounds
  have hb (k : Nat) (hk : k < 10) := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le hk hSL) (hNd ⟨k, hk⟩)
  have hHdr (j : Fin 10) := linked_slot_header (coreId := coreId) (modId := modId) (hCpi := linkedCore coreId)
    bounds (by omega) (hNd j)
  have hSz0 : InsPoolOff.size.toNat ≤ ((txAccSpecs c metas sg)[0]'(by omega)).dataLen.toNat := by
    have hbk := hb 0 (by decide)
    dsimp only at hbk
    have h := UInt64.le_iff_toNat_le.mp hAdm.poolSize
    rw [ep0] at h
    rw [← hbk.2.2.1]
    exact h
  have hRecSz0 : s.readU64 (a.receipt + ABI.accDataLenOffset) = InsRecOff.size := by
    have hb1 := hb 1 (by decide)
    dsimp only at hb1
    rw [hb1.2.2.1] at hb1
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hEq1 : navSt.readU64 (a.receipt + ABI.accDataLenOffset) = s.readU64 (a.receipt + ABI.accDataLenOffset) := by
      rw [ep1]
      change navSt.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset) =
        s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset)
      have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1).toNat + 80 := u64_add_toNat_noWrap (by omega)
      refine readU64_eq_of_memEqRange (by omega) fun y hy => symFrame_mem_above hNavFr (by
        unfold inSpan at hy
        omega) (Nat.le_refl _)
    exact hEq1.symm.trans hRecSzNav
  have hSz1 : InsRecOff.size.toNat ≤ ((txAccSpecs c metas sg)[1]'(by omega)).dataLen.toNat := by
    have hbk := hb 1 (by decide)
    dsimp only at hbk
    rw [ep1] at hRecSz0
    exact Nat.le_of_eq (congrArg UInt64.toNat (hbk.2.2.1.symm.trans hRecSz0)).symm
  have hC : ABI.accDataOffset.toNat = 88 ∧ InsPoolOff.size.toNat = 168 ∧
      InsRecOff.size.toNat = 136 := by decide
  have hSlotV (k : Nat) (hk : k < 10) (off w0 : UInt64)
      (hf : off.toNat + w0.toNat ≤ 88 + ((txAccSpecs c metas sg)[k]'(by omega)).dataLen.toNat) :=
    slot_subspan_valid (k := k) bounds (by omega) (hNd ⟨k, hk⟩) (off := off) (w0 := w0) hf
  have hDisjK (j : Nat) (hj : j < 10) (hne : 1 ≠ j) :=
    slot_subspans_disj (i := 1) (j := j) bounds (by omega) (by omega) hne (hNd 1) (hNd ⟨j, hj⟩)
      (oi := ABI.accDataOffset) (wi := InsRecOff.size) (oj := ABI.accKeyOffset) (wj := 32)
      (by omega) (Nat.le_trans (by decide) (Nat.le_add_right 88 _))
  have hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size :=
    ep0 ▸ hSlotV 0 (by decide) ABI.accDataOffset InsPoolOff.size (by omega)
  have hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size :=
    ep1 ▸ hSlotV 1 (by decide) ABI.accDataOffset InsRecOff.size (by omega)
  have hPoolK : SpanValid a.pool.keyPtr 32 :=
    ep0 ▸ hSlotV 0 (by decide) ABI.accKeyOffset 32 (Nat.le_trans (by decide) (Nat.le_add_right 88 _))
  have hOwnK : SpanValid a.owner.keyPtr 32 :=
    ep2 ▸ hSlotV 2 (by decide) ABI.accKeyOffset 32 (Nat.le_trans (by decide) (Nat.le_add_right 88 _))
  have hSep : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size :=
    ep0 ▸ ep1 ▸ slot_subspans_disj (i := 0) (j := 1) bounds (by omega) (by omega) (by decide)
      (hNd 0) (hNd 1) (oi := ABI.accDataOffset) (wi := InsPoolOff.size)
      (oj := ABI.accDataOffset) (wj := InsRecOff.size) (by omega) (by omega)
  have hRecPK : spansDisjoint a.receipt.dataPtr InsRecOff.size a.pool.keyPtr 32 :=
    ep1 ▸ ep0 ▸ hDisjK 0 (by decide) (by decide)
  have hRecOK : spansDisjoint a.receipt.dataPtr InsRecOff.size a.owner.keyPtr 32 :=
    ep1 ▸ ep2 ▸ hDisjK 2 (by decide) (by decide)
  have hFrM : MemStackOr s navSt (fun _ => False) := fun x hx =>
    hNavFr.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt hR16.2) id)
  have hRecOwnSp := hSlotV 1 (by decide) ABI.accOwnerOffset 32 (Nat.le_trans (by decide) (Nat.le_add_right 88 _))
  have hProgB := linked_progPtr_bounds bounds
  have hRecOwnEq : readPubkey s (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)) =
      readPubkey s (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size) := by
    rw [AccountView.ownerPtr]
    exact (memStackOr_readPubkey_outside hFrM hRecOwnSp.1 (Nat.le_of_lt hRecOwnSp.2) fun _ _ => id).symm.trans
      ((ep1 ▸ epP ▸ hRecOwnNav).trans (memStackOr_readPubkey_outside hFrM hProgB.1 hProgB.2 fun _ _ => id))
  have hProgEq : readPubkey s (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size) = modId :=
    serializeTx_progId_eq c metas sg ix modId bounds
  have hOwn0 : (c.acctOrEmpty (metas[0]'(by omega)).key).owner = modId := by
    have h := hAdm.poolOwner
    rw [ep0, epP] at h
    exact (hHdr ⟨0, by decide⟩).2.1.symm.trans (h.trans hProgEq)
  have hOwn1 : (c.acctOrEmpty (metas[1]'(by omega)).key).owner = modId :=
    (hHdr ⟨1, by decide⟩).2.1.symm.trans (hRecOwnEq.trans hProgEq)
  have hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true :=
    (hHdr 0).2.2.2.2 (ep0 ▸ hAdm.poolWritable)
  have hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true :=
    (hHdr 1).2.2.2.2 (ep1 ▸ hAdm.receiptWritable)
  have hPrRoom : 97 ≤ priced.stackSp.toNat := by
    have h1 := hStPre.1
    have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hBig : 97 + 16 ≤ STACK_MEM_HI.toNat := by decide
    omega
  have hPrHi : priced.stackSp.toNat ≤ STACK_MEM_HI.toNat := hStPre.2
  have hInitBody := SvmPeel.bind_loadU32_ok
    (show (loadU32 a.receipt.dataPtr InsRecOff.magic >>= _) priced = .ok () inited from hInit)
  obtain ⟨hWrFr, hWrStep, _⟩ :=
    ins_deposit_init_writes_frame hPrRoom hPrHi hPoolSp hRecSp hSep hPoolK hOwnK hRecPK hRecOK hInitBody hWr
  have hInSp : inited.stackSp = priced.stackSp :=
    (ins_deposit_initialize_frame hPoolSp hRecSp hSep hPoolK hOwnK hRecPK hRecOK hInitBody).2.1
  have hTblA := depWrites_table (hInSp ▸ hPrRoom) (hInSp ▸ hPrHi) hWr
  rw [ep3, ep4, ep2, ep5, ep6, ep7, ep8] at hTblA
  have hPreM : MemStackOr s priced (fun _ => False) := fun x hx =>
    hFrPre.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt (Nat.le_refl _)) id)
  have hFr : MemStackOr s cpiStart (fun x =>
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0))
        ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1))
        ((txAccSpecs c metas sg)[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x) :=
    ((hPreM.weaken fun _ hf => False.elim hf).trans_same hWrFr).weaken fun x hx => hx.imp
      (fun h => ⟨(ep0 ▸ h).1, Nat.lt_of_lt_of_le (ep0 ▸ h).2 (Nat.add_le_add_left hSz0 _)⟩)
      (fun h => ⟨(ep1 ▸ h).1, Nat.lt_of_lt_of_le (ep1 ▸ h).2 (Nat.add_le_add_left hSz1 _)⟩)
  have hMeta := (linkedMeta_depPreInit _ _ _ _ _ hPre).trans
    ((linkedMeta_depInitReceipt _ _ _ _ _ _ hInit).trans (linkedMeta_depWrites _ _ _ _ _ _ hWr))
  have hCpiRoom : StackRoom cpiStart 560 := by
    have h1 := hStPre.1
    have h2 := hWrStep.1
    have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hBig : 560 + 96 + 16 + 1 ≤ STACK_MEM_HI.toNat := by decide
    exact ⟨by omega, Nat.le_trans hWrStep.2 hPrHi⟩
  have hCpiNz : (560 : UInt64) < cpiStart.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
    have h1 := hStPre.1
    have h2 := hWrStep.1
    have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have h560 : (560 : UInt64).toNat = 560 := rfl
    have hBig : 560 + 96 + 16 + 1 ≤ STACK_MEM_HI.toNat := by decide
    omega)
  obtain ⟨u, buf, call, hBufHi, hWire, hUCpi, hULk, hUAlloc, hOpU, hAmtU, hSys⟩ :=
    cpiDepositInsurance_extract_spec hv hSL (fun k => hNd k) hCpiRoom hCpiNz hTblA hCpiRun
  rw [ep9] at hWire
  have hOpK := poolOp_kind false isBuf
  simp only [Bool.false_eq_true, ↓reduceIte] at hOpK
  rw [hOpK] at hOpU
  obtain ⟨w', hR', hStep, _⟩ :=
    linked_pool_cpi7_refines false isBuf bounds hLen10 hNd hW0 hW1 (j2 := ⟨2, by decide⟩) (by decide)
      ((hKey 9).symm.trans hCore9) hFr hCpiRoom.2 hBufHi hWire (hUCpi.trans hMeta.1) (hULk.trans hMeta.2.1)
      (hUAlloc.trans hMeta.2.2.1) hMeta.2.2.2 hOpU hAmtU hSys hR hOwn0 hOwn1 hNeCore hNeSpl hNe22
      ((hKey 3) ▸ lift_single_vault_spl hR hV)
  exact ⟨w', hR', hStep⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsLinkedDeposit."
end Percolator.Verify.AbstractInsLinkedDeposit
