import Percolator.Verify.TypedInsNoDilutionSwap
import Percolator.Verify.TypedSameSlotPoolInsInit

/-!
Linked-tx opcode extraction for non-liquidity `InsuranceModule.dispatch` opcodes (Ops 0, 3, 4, 5),
`SwapCpiFree` handler proofs for Ops 3/4/5 (`CloseReceipt`, `RequestWithdraw`, `CancelWithdraw`),
and SystemProgram CPI replay (`sysInvokeSignedC_swap_sys`) under `AuthenticCpi` when
`w.progId ≠ systemProgId`.
-/
namespace Percolator.Verify.TypedInsNoDilutionReplay

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.CPI LeanSVM.Math
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedInsNoDilutionSwap

/-- Extract the exact handler execution for Ops 0, 3, 4, 5 from `InsuranceModule.dispatch`
on `serializeLinkedCoreTx`. -/
theorem dispatch_linked_nonliq_run {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {t : SvmState} {op : UInt8}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = op)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) = .ok () t) :
    let s := serializeLinkedCoreTx coreId c metas sg ix modId hCpi
    (op = 0 → handleInitPool ACC_MEM_LO s = .ok () t) ∧
    (op = 3 → handleCloseReceipt ACC_MEM_LO s = .ok () t) ∧
    (op = 4 → handleRequestWithdraw ACC_MEM_LO s = .ok () t) ∧
    (op = 5 → handleCancelWithdraw ACC_MEM_LO s = .ok () t) := by
  intro s
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hP := hv.parseIxOnly_valid
  have hIxLt : ix.size < 2 ^ 64 := by
    have := bounds.2.2
    omega
  have hLenNat : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
  have h1Nat : (1 : UInt64).toNat = 1 := rfl
  have hRd0 : s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 0) = op := by
    have hr := ChainLiveness.serializeTx_ix_readU8 c metas sg ix modId bounds 0 hLen
    rw [show UInt64.ofNat 0 = 0 from rfl] at hr
    exact hr.trans hOp
  have hStep : (if (op == 0) = true then handleInitPool ACC_MEM_LO
      else if (op == 1) = true then handleDeposit ACC_MEM_LO
      else if (op == 2) = true then handleWithdraw ACC_MEM_LO
      else if (op == 3) = true then handleCloseReceipt ACC_MEM_LO
      else if (op == 4) = true then handleRequestWithdraw ACC_MEM_LO
      else if (op == 5) = true then handleCancelWithdraw ACC_MEM_LO
      else SolanaM.fail PErr.invalidInstruction) s = .ok () t := by
    unfold InsuranceModule.dispatch at hDisp
    obtain ⟨⟨n, a0, slice, pid⟩, s1, hP1, hRest⟩ := (bind_ok_iff ..).mp hDisp
    have hInj := SvmStep.ok.inj (hP1.symm.trans hP)
    cases hInj.1
    cases hInj.2
    obtain ⟨⟨⟩, s2, hReq, hRest⟩ := (bind_ok_iff ..).mp hRest
    have hc : decide ((UInt64.ofNat ix.size) ≥ 1) = true :=
      decide_eq_true (UInt64.le_iff_toNat_le.mpr (by omega))
    unfold SolanaM.require at hReq
    simp only [hc, ↓reduceIte, SolanaM.pure] at hReq
    cases hReq
    obtain ⟨op0, s3, hLd, hRest⟩ := (bind_ok_iff ..).mp hRest
    have hInj2 := SvmStep.ok.inj hLd
    cases hInj2.1
    cases hInj2.2
    rw [hRd0] at hRest
    exact hRest
  refine ⟨fun h0 => ?_, fun h3 => ?_, fun h4 => ?_, fun h5 => ?_⟩
  · subst h0
    simpa only [show ((0 : UInt8) == 0) = true from by decide, ↓reduceIte] using hStep
  · subst h3
    simpa only [show ((3 : UInt8) == 0) = false from by decide,
      show ((3 : UInt8) == 1) = false from by decide,
      show ((3 : UInt8) == 2) = false from by decide,
      show ((3 : UInt8) == 3) = true from by decide, Bool.false_eq_true, ↓reduceIte] using hStep
  · subst h4
    simpa only [show ((4 : UInt8) == 0) = false from by decide,
      show ((4 : UInt8) == 1) = false from by decide,
      show ((4 : UInt8) == 2) = false from by decide,
      show ((4 : UInt8) == 3) = false from by decide,
      show ((4 : UInt8) == 4) = true from by decide, Bool.false_eq_true, ↓reduceIte] using hStep
  · subst h5
    simpa only [show ((5 : UInt8) == 0) = false from by decide,
      show ((5 : UInt8) == 1) = false from by decide,
      show ((5 : UInt8) == 2) = false from by decide,
      show ((5 : UInt8) == 3) = false from by decide,
      show ((5 : UInt8) == 4) = false from by decide,
      show ((5 : UInt8) == 5) = true from by decide, Bool.false_eq_true, ↓reduceIte] using hStep

theorem scf_closeReceipt (input : Ptr) : SwapCpiFree (handleCloseReceipt input) := by
  unfold handleCloseReceipt AccountView.dataLen AccountView.lamports AccountView.setLamports
    loadU32 loadU64 storeU32
  exact scf_bind (scf_parseStrict2 ..) fun _ => scf_bind (scf_isWritable _) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_isWritable _) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_isSigner _) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_pubkeyEq ..) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_rawLoadU64 _) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_rawLoadU32 _) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_pubkeyEq ..) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_rawLoadU64 _) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_zeroWords ..) fun _ =>
    scf_bind (scf_rawStoreU32 ..) fun _ => scf_bind (scf_rawLoadU64 _) fun _ =>
    scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_checkedAdd64 ..) fun _ =>
    scf_bind (scf_rawStoreU64 ..) fun _ => scf_bind (scf_rawStoreU64 ..) fun _ => scf_log64 ..

theorem scf_cancelWithdraw (input : Ptr) : SwapCpiFree (handleCancelWithdraw input) := by
  unfold handleCancelWithdraw AccountView.dataLen loadU32 storeU64
  exact scf_bind (scf_parseStrict2 ..) fun _ => scf_bind (scf_isWritable _) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_isSigner _) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_pubkeyEq ..) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_rawLoadU64 _) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_rawLoadU32 _) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_pubkeyEq ..) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind scf_getClockSlot fun _ =>
    scf_bind (scf_rawStoreU64 ..) fun _ => scf_bind (scf_rawStoreU64 ..) fun _ =>
    scf_bind (scf_rawStoreU64 ..) fun _ => scf_bind (scf_rawStoreU64 ..) fun _ =>
    scf_bind (scf_rawStoreU64 ..) fun _ => scf_log64 ..

private theorem scf_reqTail (rData reqShares totSh delay navAtReq : UInt64) :
    SwapCpiFree (do
      let capPayout ← mulDiv64 reqShares navAtReq totSh
      let curSlot ← InsuranceModule.getClockSlot
      let unlockSlot ← checkedAdd64 curSlot delay
      rawStoreU64 (rData + InsRecOff.pendingWithdrawShares) reqShares
      rawStoreU64 (rData + InsRecOff.withdrawRequestSlot) curSlot
      rawStoreU64 (rData + InsRecOff.withdrawUnlockSlot) unlockSlot
      rawStoreU64 (rData + InsRecOff.exitCapPayout) capPayout
      log64 EVT_INS_REQ_WITHDRAW reqShares unlockSlot capPayout curSlot) :=
  scf_bind (scf_mulDiv64 ..) fun _ => scf_bind scf_getClockSlot fun _ =>
  scf_bind (scf_checkedAdd64 ..) fun _ => scf_bind (scf_rawStoreU64 ..) fun _ =>
  scf_bind (scf_rawStoreU64 ..) fun _ => scf_bind (scf_rawStoreU64 ..) fun _ =>
  scf_bind (scf_rawStoreU64 ..) fun _ => scf_log64 ..

theorem scf_requestWithdraw (input : Ptr) : SwapCpiFree (handleRequestWithdraw input) := by
  unfold handleRequestWithdraw handleRequestWithdrawK AccountView.dataLen loadU32 loadU64 storeU64
  refine scf_bind (scf_peekPoolKind _) fun kind => scf_bind (scf_parseStrict4 ..) fun accs => ?_
  rcases accs with ⟨pool, receipt, owner, mkt, ix, progId⟩
  refine scf_bind (scf_require ..) fun _ => scf_bind (scf_isWritable _) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_isSigner _) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_checkInsPool ..) fun _ =>
    scf_bind (scf_pubkeyEq ..) fun _ => scf_bind (scf_require ..) fun _ =>
    scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_require ..) fun _ =>
    scf_bind (scf_rawLoadU32 _) fun _ => scf_bind (scf_require ..) fun _ =>
    scf_bind (scf_pubkeyEq ..) fun _ => scf_bind (scf_require ..) fun _ =>
    scf_bind (scf_pubkeyEq ..) fun _ => scf_bind (scf_require ..) fun _ =>
    scf_bind (scf_rawLoadU64 _) fun reqShares => scf_bind (scf_require ..) fun _ =>
    scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_rawLoadU64 _) fun delay =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_pubkeyEq ..) fun _ =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_rawLoadU64 _) fun totSh =>
    scf_bind (scf_require ..) fun _ => scf_bind (scf_require ..) fun _ =>
    scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_require ..) fun _ =>
    scf_bind (scf_pubkeyEq ..) fun _ => scf_bind (scf_rawLoadU64 _) fun _ =>
    scf_bind (scf_rawLoadU32 _) fun _ => scf_bind (scf_rawLoadU64 _) fun _ =>
    scf_bind (scf_rawLoadU64 _) fun _ => ?_
  exact scf_ite _
    (scf_bind (scf_requestNav kind mkt.dataPtr) (scf_reqTail receipt.dataPtr reqShares totSh delay))
    (scf_bind (scf_pure 0) (scf_reqTail receipt.dataPtr reqShares totSh delay))

/-- Swapping an authentic linked CPI handler to `defaultCpiHandler` with `linkedCalleeProgs = []`
preserves any successful `sysInvokeSignedC` whose callee is `systemProgId` (when `coreId ≠ systemProgId`). -/
theorem sysInvokeSignedC_swap_sys {coreId : Pubkey} {ix infos n seeds ns rc : UInt64} {s t : SvmState}
    (hCoreNeSys : coreId ≠ systemProgId)
    (hH : s.cpiHandler = calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler)
    (hLk : s.linkedCalleeProgs = [pubkeyToBytes coreId])
    (hSys : isSystemProgInv s.mem (decodeCpiInvocation s.mem ix infos n seeds ns
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges))
    (hRun : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) :
    sysInvokeSignedC ix infos n seeds ns { s with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] } =
      .ok rc { t with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] } := by
  let s2 : SvmState := { s with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] }
  let inv := decodeCpiInvocation s.mem ix infos n seeds ns
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
  have hPkSys : memReadPubkey s.mem inv.progKeyPtr = systemProgId :=
    (isSystemProgInv_iff_readPubkey s inv).mp hSys
  have hNotCore : ¬ isProgInv coreId s.mem inv := fun hC =>
    hCoreNeSys (((isProgInv_iff_readPubkey coreId s inv).mp hC).symm.trans hPkSys)
  have hFallback : s.cpiHandler s.mem inv = defaultCpiHandler s.mem inv := by
    rw [hH]
    exact calleeLinkedCpiHandler_fallback coreId (calleeEntryOfProgram Core.dispatch)
      defaultCpiHandler s.mem inv hNotCore
  have hMode1 : cpiModeOf s inv = .direct := by
    unfold cpiModeOf
    rw [hLk]
    have hBy : memReadBytes s.mem inv.progKeyPtr 32 = pubkeyToBytes systemProgId := by
      rw [← hPkSys]
      exact memReadBytes_32_eq_pubkeyToBytes s inv.progKeyPtr
    have hNe : pubkeyToBytes systemProgId ≠ pubkeyToBytes coreId := fun h =>
      hCoreNeSys (pubkeyToBytes_injective h.symm)
    simp [hBy, hNe]
  have hMode2 : cpiModeOf s2 inv = .direct := rfl
  unfold sysInvokeSignedC at hRun ⊢
  dsimp only at hRun ⊢
  have hInv2 : decodeCpiInvocation s2.mem ix infos n seeds ns s2.callerProgramId s2.txDataAllocated
      s2.callerSlotPrivileges = inv := rfl
  change _ = _ at hRun
  rw [show decodeCpiInvocation s.mem ix infos n seeds ns s.callerProgramId s.txDataAllocated
      s.callerSlotPrivileges = inv from rfl] at hRun
  rw [hInv2]
  simp only [hFallback, hMode1] at hRun ⊢
  by_cases c0 : (ix == 0 || (n != 0 && infos == 0) || n > 255) = true
  · simp only [c0, ↓reduceIte] at hRun
    cases hRun
  · simp only [c0] at hRun ⊢
    by_cases c1 : (!cpiPrivilegesValid s.mem inv || !cpiAccountInfosValid inv) = true
    · simp only [c1, ↓reduceIte] at hRun
      cases hRun
    · simp only [c1] at hRun ⊢
      by_cases c2 : (s.cpiBaselineMem.isSome && !cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem
          s.callerProgramId s.cpiBaselineSlots) = true
      · simp only [c2, ↓reduceIte] at hRun
        cases hRun
      · simp only [c2] at hRun ⊢
        by_cases c3 : ((defaultCpiHandler s.mem inv).1 != 0) = true
        · simp only [c3, ↓reduceIte] at hRun
          cases hRun
        · simp only [c3] at hRun ⊢
          by_cases c4 : (CpiWritebackMode.direct == .committed &&
              !cpiCommittedWritebackOk s.mem (defaultCpiHandler s.mem inv).2 inv) = true
          · simp only [c4, ↓reduceIte] at hRun
            cases hRun
          · simp only [c4] at hRun ⊢
            by_cases c5 : (!cpiDataLensValid s.mem (defaultCpiHandler s.mem inv).2 inv inv.infos) = true
            · simp only [c5, ↓reduceIte] at hRun
              cases hRun
            · simp only [c5] at hRun ⊢
              by_cases c6 : (s.txDataAllocated + cpiTotalDataIncrease s.mem (defaultCpiHandler s.mem inv).2
                  inv inv.infos < s.txDataAllocated || s.txDataAllocated + cpiTotalDataIncrease s.mem
                  (defaultCpiHandler s.mem inv).2 inv inv.infos > MAX_TX_DATA_ALLOC) = true
              · simp only [c6, ↓reduceIte] at hRun
                cases hRun
              · simp only [c6] at hRun ⊢
                cases hRun
                rfl

#print axioms dispatch_linked_nonliq_run
#print axioms scf_closeReceipt
#print axioms scf_cancelWithdraw
#print axioms scf_requestWithdraw
#print axioms sysInvokeSignedC_swap_sys
end Percolator.Verify.TypedInsNoDilutionReplay
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsNoDilutionReplay."
