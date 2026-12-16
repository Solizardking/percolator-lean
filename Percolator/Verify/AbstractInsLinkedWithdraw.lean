import Percolator.Verify.AbstractAuthenticModuleExec
import Percolator.Verify.AbstractInsLinkedCpiPool
import Percolator.Verify.AbstractCoreHelpers
import LeanSVM.Verify.Hygiene

/-!
Compiled `InsuranceModule` Op 2 (`Withdraw`, insurance or buffer pool kind) refined over `AbsRel` (Issue #176).

The handler run is on `serializeLinkedCoreTx` under the linked Core handler, so every check of Op 2 (receipt
owner, share balance, queue timer and cooldown gates, payout pricing) has passed. A positive payout runs the
PDA-signed CPI into Core Op 9 / 25 and refines the exact top-level `AbstractPoolStep`. A zero payout makes no CPI
and writes only the pool and receipt, so the Core world is unchanged. No `TypedWorld` invariant, snapshot or
postcondition is assumed. The premises on the pre-state are the invoked Core program key at account 9, a market
account at account 4 of at least `MktOff.size` bytes, and a classic-SPL vault for the DEX at account 3.
-/
namespace Percolator.Verify.AbstractInsLinkedWithdraw

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticModuleLayout Percolator.Verify.AbstractAuthenticModuleWithdrawStage
open Percolator.Verify.AbstractAuthenticModuleWithdrawFrame Percolator.Verify.AbstractAuthenticLinkedStage
open Percolator.Verify.AbstractAuthenticLinkedCpiPost Percolator.Verify.AbstractAuthenticLinkedMetaPres
open Percolator.Verify.AbstractAuthenticModulePoolHelpers Percolator.Verify.AbstractAuthenticModuleSlotRead
open Percolator.Verify.AbstractAuthenticModulePoolNav Percolator.Verify.AbstractAuthenticModuleCpiWithdraw
open Percolator.Verify.AbstractAuthenticModuleDepositExec Percolator.Verify.AbstractAuthenticModuleExec
open Percolator.Verify.AbstractCorePoolHistory
open Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.AbstractInsuranceSpecs
open Percolator.Verify.AbstractBufferNavAndBounty Percolator.Verify.AbstractCorePoolNav
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCorePoolOps Percolator.Verify.AbstractInsLinkedCpiRefine
open Percolator.Verify.AbstractInsLinkedCpiPool

theorem ins_withdraw_linked_core_refines {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {post : SvmState} {w : AbstractWorld} (isBuf : Bool)
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : modId ≠ coreId) (hNeSpl : modId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hCore9 : metaKeyOrZero metas 9 = coreId)
    (hMktSz : MktOff.size.toNat ≤ (c.acctOrEmpty (metaKeyOrZero metas 4)).data.size)
    (hV : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 3))
    (hRun : handleWithdrawK (if isBuf then 1 else 0) ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix modId
        (calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler)) = .ok () post) :
    ∃ w', AbsRel coreId (commitTx c metas sg post) w' ∧ (AbstractPoolStep w w' ∨ w' = w) := by
  let hCpi : VerifyCpiHandler := calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler
  let s := serializeLinkedCoreTx coreId c metas sg ix modId hCpi
  let _ := hMktSz
  rw [handleWithdrawK_eq_stages] at hRun
  obtain ⟨⟨a, bSh, curSh, totSh, delay, capLim, ins, pay, newTot⟩, pre, hPre, hRest1⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, written, hWr, hRest2⟩ := (bind_ok_iff ..).mp hRest1
  obtain ⟨⟨⟩, cpiEnd, hBr, hLogRun⟩ := (bind_ok_iff ..).mp hRest2
  rw [show commitTx c metas sg post = commitTx c metas sg cpiEnd from
    commitTx_eq_of_mem_eq c metas sg (log64_mem_eq hLogRun)]
  have hR120 : StackRoom s 120 := ⟨show 120 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  obtain ⟨hAdm, hRecSz0, hStPre, hFrPre⟩ := wdPreWrites_facts hR120 hPre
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
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hb (k : Nat) (hk : k < 10) := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le hk hSL) (hNd ⟨k, hk⟩)
  have hHdr (j : Fin 10) := linked_slot_header (coreId := coreId) (modId := modId) (hCpi := hCpi)
    bounds (by omega) (hNd j)
  have hSz0 : InsPoolOff.size.toNat ≤ ((txAccSpecs c metas sg)[0]'(by omega)).dataLen.toNat := by
    have hbk := hb 0 (by decide)
    dsimp only at hbk
    have h := UInt64.le_iff_toNat_le.mp hAdm.poolSize
    rw [ep0] at h
    rw [← hbk.2.2.1]
    exact h
  have hSz1 : InsRecOff.size.toNat ≤ ((txAccSpecs c metas sg)[1]'(by omega)).dataLen.toNat := by
    have hbk := hb 1 (by decide)
    dsimp only at hbk
    rw [ep1] at hRecSz0
    exact Nat.le_of_eq (congrArg UInt64.toNat (hbk.2.2.1.symm.trans hRecSz0)).symm
  have hC : ABI.accDataOffset.toNat = 88 ∧ InsPoolOff.size.toNat = 168 ∧
      InsRecOff.size.toNat = 136 := by decide
  have hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size := ep0 ▸
    slot_subspan_valid (k := 0) bounds (by omega) (hNd 0) (off := ABI.accDataOffset) (w0 := InsPoolOff.size) (by omega)
  have hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size := ep1 ▸
    slot_subspan_valid (k := 1) bounds (by omega) (hNd 1) (off := ABI.accDataOffset) (w0 := InsRecOff.size) (by omega)
  have hRecOwnEq := (wdPreWrites_spec hR120 hPre).2.2.2.2.2.1
  have hProgEq : readPubkey s (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size) = modId :=
    serializeTx_progId_eq c metas sg ix modId bounds
  have hOwn0 : (c.acctOrEmpty (metas[0]'(by omega)).key).owner = modId := by
    have h := hAdm.poolOwner
    rw [ep0, epP] at h
    exact (hHdr ⟨0, by decide⟩).2.1.symm.trans (h.trans hProgEq)
  have hOwn1 : (c.acctOrEmpty (metas[1]'(by omega)).key).owner = modId := by
    rw [ep1, epP] at hRecOwnEq
    exact (hHdr ⟨1, by decide⟩).2.1.symm.trans (hRecOwnEq.trans hProgEq)
  have hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true :=
    (hHdr 0).2.2.2.2 (ep0 ▸ hAdm.poolWritable)
  have hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true :=
    (hHdr 1).2.2.2.2 (ep1 ▸ hAdm.receiptWritable)
  obtain ⟨hWrSp, hWrFr⟩ := wdBurnWrites_frame hPoolSp hRecSp hWr
  have hPreM : MemStackOr s pre (fun _ => False) := fun x hx =>
    hFrPre.mem x fun hOr => hx (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt (Nat.le_refl _)) id)
  have hFrWr : MemStackOr s written (fun x =>
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0))
        ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1))
        ((txAccSpecs c metas sg)[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x) :=
    ((hPreM.weaken fun _ hf => False.elim hf).trans_same hWrFr).weaken fun x hx => hx.imp
      (fun h => ⟨(ep0 ▸ h).1, Nat.lt_of_lt_of_le (ep0 ▸ h).2 (Nat.add_le_add_left hSz0 _)⟩)
      (fun h => ⟨(ep1 ▸ h).1, Nat.lt_of_lt_of_le (ep1 ▸ h).2 (Nat.add_le_add_left hSz1 _)⟩)
  by_cases hPayPos : pay > 0
  · simp only [hPayPos, ↓reduceIte] at hBr
    obtain ⟨⟨accs7, bump⟩, cpiStart, hPrep, hCpiRun⟩ := (bind_ok_iff ..).mp hBr
    have hSpS : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hWrHi : written.stackSp.toNat ≤ STACK_MEM_HI.toNat := hWrSp ▸ hStPre.2
    have hWrRoom : 56 ≤ written.stackSp.toNat := by
      have h1 := hStPre.1
      have hBig : 56 + 96 ≤ STACK_MEM_HI.toNat := by decide
      rw [hWrSp]
      omega
    obtain ⟨hPrepSt, hPrepFr, hTblA⟩ := wdCpiPrep_frame hWrRoom hWrHi hPrep
    rw [ep3, ep4, ep0, ep5, ep6, ep7, ep8] at hTblA
    have hFrCpi : MemStackOr s cpiStart (fun x =>
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0))
          ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1))
          ((txAccSpecs c metas sg)[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x) :=
      hFrWr.trans_same (hPrepFr.weaken fun _ hf => False.elim hf)
    have hMeta := (linkedMeta_wdPreWrites _ _ _ _ _ hPre).trans
      ((linkedMeta_wdBurnWrites _ _ _ _ _ _ _ _ _ hWr).trans (linkedMeta_wdCpiPrep _ _ _ _ hPrep))
    have hSp736 : 736 + 1 ≤ cpiStart.stackSp.toNat := by
      have h1 := hStPre.1
      have h2 := hPrepSt.1
      rw [hWrSp] at h2
      have hBig : 736 + 56 + 96 + 1 ≤ STACK_MEM_HI.toNat := by decide
      omega
    have hCpiRoom : StackRoom cpiStart 736 := ⟨by omega, Nat.le_trans hPrepSt.2 hWrHi⟩
    have hCpiNz : (736 : UInt64) < cpiStart.stackSp :=
      UInt64.lt_iff_toNat_lt.mpr (show 736 < cpiStart.stackSp.toNat by omega)
    obtain ⟨u, buf, call, hBufHi, hWire, hUCpi, hULk, hUAlloc, hOpU, hAmtU, hSys⟩ :=
      cpiWithdrawInsurance_extract_spec hv hSL (fun k => hNd k) hCpiRoom hCpiNz hTblA hCpiRun
    rw [ep9] at hWire
    have hOpK := poolOp_kind true isBuf
    simp only [↓reduceIte] at hOpK
    rw [hOpK] at hOpU
    obtain ⟨w', hR', hStep, _⟩ :=
      linked_pool_cpi7_refines true isBuf bounds hLen10 hNd hW0 hW1 (j2 := ⟨0, by decide⟩) (by decide)
        ((hKey 9).symm.trans hCore9) hFrCpi hCpiRoom.2 hBufHi hWire (hUCpi.trans hMeta.1)
        (hULk.trans hMeta.2.1) (hUAlloc.trans hMeta.2.2.1) hMeta.2.2.2 hOpU hAmtU hSys hR hOwn0 hOwn1
        hNeCore hNeSpl hNe22 ((hKey 3) ▸ lift_single_vault_spl hR hV)
    exact ⟨w', hR', Or.inl hStep⟩
  · simp only [hPayPos, ↓reduceIte, Pure.pure, SolanaM.pure] at hBr
    cases hBr
    exact ⟨w, absRel_cMid bounds hLen10 hNd hW0 hW1 hFrWr hR hOwn0 hOwn1 hNeCore hNeSpl, Or.inr rfl⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsLinkedWithdraw."
end Percolator.Verify.AbstractInsLinkedWithdraw
