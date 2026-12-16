import Percolator.Verify.AbstractVaultLpTakeoverLiqAux
import Percolator.Verify.AbstractShareLedgerOpsH
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.Hygiene

/-!
VM header-preservation for `defaultCpiHandler` SPL transfer and `Core.dispatch` Op 12 dispatch
peeling on `ValidSerializedInput cs ACC_MEM_LO specs 10` (Issue #150, Astra 6.3 P1 #2).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpTakeoverLiqVm

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto
open Percolator.Verify.AbstractAuthenticCorePoolFrame
open Percolator.Verify.AbstractVaultLpTakeoverLiqAux

private theorem writeMeta_handler {p a : Ptr} {w sg : UInt8} {u v : SvmState}
    (h : CPI.writeMeta p a w sg u = .ok () v) : v.cpiHandler = u.cpiHandler := by
  unfold CPI.writeMeta at h
  cases h
  rfl

private theorem writeInfo_handler {p a : Ptr} {u v : SvmState}
    (h : CPI.writeAccountInfo p a u = .ok () v) : v.cpiHandler = u.cpiHandler := by
  unfold CPI.writeAccountInfo at h
  cases h
  rfl

private theorem writeInst_handler {p k m n d l : Ptr} {u v : SvmState}
    (h : CPI.writeInstruction p k m n d l u = .ok () v) : v.cpiHandler = u.cpiHandler := by
  unfold CPI.writeInstruction at h
  cases h
  rfl

/-- A successful `mirrorExecTransferChecked` under `defaultCpiHandler` with a nonzero first key word can
only have targeted SPL Token v1. -/
private theorem mirror_tokId {s s' : SvmState} {tok : AccountView} {accs4 amount signersPtr : UInt64}
    {dec : UInt8} (hCpi : s.cpiHandler = defaultCpiHandler)
    (hTok : s.readU64 (AccountView.keyPtr tok) ≠ 0)
    (hSp : 344 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLo : ACC_MEM_LO.toNat ≤ tok.toNat) (hNW : tok.toNat + 88 < 2 ^ 64)
    (hRun : SplTokenSpecs.mirrorExecTransferChecked tok accs4 amount dec signersPtr s = .ok () s') :
    accKey s tok = splTokenProgId := by
  unfold SplTokenSpecs.mirrorExecTransferChecked at hRun
  svm_symexec hRun 17
  obtain ⟨rc, sPost, hcpi, hreq⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hRc0, rfl⟩ := (require_ok_iff ..).mp hreq
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  let call : CpiCallArgs := ⟨buf, buf + 104, 4, signersPtr, if signersPtr == 0 then 0 else 1⟩
  have hOk := signedCall_of_run (call := call) hcpi
  have hH : s₁₃.cpiHandler = s.cpiHandler := by
    rw [writeInst_handler hwriteInstruction, writeInfo_handler hwriteAccountInfo_3,
      writeInfo_handler hwriteAccountInfo_2, writeInfo_handler hwriteAccountInfo_1,
      writeInfo_handler hwriteAccountInfo, writeMeta_handler hwriteMeta_3, writeMeta_handler hwriteMeta_2,
      writeMeta_handler hwriteMeta_1, writeMeta_handler hwriteMeta, hs₄, writeU8_cpiHandler, hs₃,
      writeU64_cpiHandler, hs₂, writeU8_cpiHandler, hs₁]
    rfl
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hF : MemStackOr s s₁₃ (fun _ => False) := by svm_frame_close
  have hK := keyPtr_toNat_of_lt (a := tok) (by omega)
  have hPk : readPubkey s₁₃ (AccountView.keyPtr tok) = accKey s tok :=
    SplTokenSpecs.pk_eq_abv _ (by omega) (by omega) fun x hx =>
      hF x fun h => h.elim (fun hlo => by omega) id
  have hProgPtr : (call.inv s₁₃).progKeyPtr = AccountView.keyPtr tok :=
    (memReadU64_eq_readU64 s₁₃ buf).trans hwriteInstruction_1.program
  have hDef : defaultCpiHandler s₁₃.mem (call.inv s₁₃) = (0, CpiInvokeAuto.proposal call s₁₃) :=
    (hH.trans hCpi) ▸ hOk.success
  rw [← hProgPtr] at hPk
  have hNotSys : ¬ isSystemProgInv s₁₃.mem (call.inv s₁₃) := fun h => hTok
    (congrArg Pubkey.w0 (hPk.symm.trans ((isSystemProgInv_iff_readPubkey s₁₃ _).mp h)))
  exact hPk.symm.trans ((isSplTokenV1Inv_iff_readPubkey s₁₃ _).mp (Classical.byContradiction fun hN =>
    absurd (congrArg Prod.fst ((AbstractShareLedgerOps.defaultCpiHandler_external_rejects hN hNotSys).symm.trans
      hDef)) (by simp)))

private theorem mirrorTransfer_hdrs {cs s sMid s' : SvmState}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen)
    (hLen : 7 ≤ specs.length) (hNd : ∀ j : Fin 7, (specs[j.val]'(by omega)).isDup = false)
    (hCpi : sMid.cpiHandler = defaultCpiHandler)
    (hTok : s.readU64 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)) ≠ 0)
    (hFMid : MemStackOr s sMid (fun _ => False))
    (hSp : 344 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {accs4 amount signersPtr : UInt64} {dec : UInt8}
    (hE0 : sMid.readU64 (accs4 + 0) = accPtr ACC_MEM_LO specs 5)
    (hE2 : sMid.readU64 (accs4 + 16) = accPtr ACC_MEM_LO specs 3)
    (hRun : SplTokenSpecs.mirrorExecTransferChecked (accPtr ACC_MEM_LO specs 6)
      accs4 amount dec signersPtr sMid = .ok () s') :
    (∀ k (hk : k < specs.length), (specs[k]'hk).isDup = false →
      ∀ x : Ptr, hdrSpan specs k x → s'.mem x = s.mem x) ∧ StackStep sMid s' 344 := by
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAbv : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx =>
    hFMid x fun h => h.elim (fun hlo => by omega) id
  have h6 := nonDup_slot_bounds hv (k := 6) (by omega) (hNd 6)
  have h5 := nonDup_slot_bounds hv (k := 5) (by omega) (hNd 5)
  have h3 := nonDup_slot_bounds hv (k := 3) (by omega) (hNd 3)
  dsimp only at h6 h5 h3
  have hK6 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 6) (by omega)
  have hTokId := mirror_tokId hCpi (fun h => hTok ((readU64_eq_of_memEqRange (by omega) fun y hy =>
    (hAbv y (by
      unfold inSpan at hy
      omega)).symm).trans h)) hSp (by omega) (by omega) hRun
  obtain ⟨sPrep, _, _, mem', _, _, _, hAbvP, _, _, _, _, hSpPost, _, _, _, _, hInvDP, hInvDL, hOp12, _,
    hInfos, ⟨hMPtr, hMLen, hMNe, hM0, hM1, hM2, hM3⟩, hSpl, hDef, hPost⟩ :=
    SplTokenSpecs.mirrorExecTransferChecked_base (defaultCpiHandler_satisfies_cpiPolicyAgave splTokenProgId)
      hCpi hSp.1 hSp.2 (u64_add_0 accs4 ▸ hE0) rfl hE2 rfl (by omega) (by omega) hTokId
      (by omega) (by omega) (by omega) (by omega) hRun
  obtain ⟨dst', auth', hDstOr, _, _, _, _, hRes⟩ :=
    SplTokenSpecs.resolveDefaultCpiInfos_splTransferChecked_of_metas4 sPrep.mem mem' _ _ _ _ _ hSpl
      (hInvDL.symm ▸ (by decide : (10 : UInt64) ≥ 10)) (hInvDP.symm ▸ hOp12) hInfos hMLen hMNe
      (hMPtr.symm ▸ hM0) (hMPtr.symm ▸ hM1) (hMPtr.symm ▸ hM2) (hMPtr.symm ▸ hM3) hDef
  refine ⟨fun k hk hNdK x hx => ?_, ?_⟩
  · have hG (j : Fin 7) :
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs j.val) + 64).toNat + 65 ≤ 2 ^ 64 ∧
        (accPtr ACC_MEM_LO specs j.val + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 ∧
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs j.val) + 64) 65 x ∧
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs j.val) + 64) 8 x ∧
        ¬ inSpan (accPtr ACC_MEM_LO specs j.val + ABI.accLamportsOffset) 8 x := by
      have hb := nonDup_slot_bounds hv (k := j.val) (by omega) (hNd j)
      dsimp only at hb
      rw [hb.2.2.1] at hb
      have hC : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 ∧ ABI.accLamportsOffset.toNat = 72 ∧
          (64 : UInt64).toNat = 64 ∧ (65 : UInt64).toNat = 65 ∧ (8 : UInt64).toNat = 8 := by decide
      have hN := hdrSpan_nat hv hk hNdK hx
      have hD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs j.val) (by omega)
      have hDo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs j.val))
        (b := 64) (by omega)
      have hLo := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs j.val)
        (b := ABI.accLamportsOffset) (by omega)
      exact ⟨by omega, by omega,
        head_not_in_data hv (by omega) hk (hNd j) (off := 64) (sz := 65) (by omega) (by omega),
        head_not_in_data hv (by omega) hk (hNd j) (off := 64) (sz := 8) (by omega) (by omega),
        hdrSpan_not_in_lamports hv (by omega) hk (hNd j) hNdK hx⟩
    have hGe := hdrSpan_ge_accLo hv hk hNdK hx
    have hMemEq : mem' x = sPrep.mem x := by
      rcases hDstOr with rfl | rfl
      · exact (defaultCpiHandler_splTransferChecked_general_frame _ _ _ _ _ _ _ [] hSpl
          (hInvDL.symm ▸ (by decide : (10 : UInt64) ≥ 10)) (hInvDP.symm ▸ hOp12) hRes hDef (hG 5).1
          (Nat.le_trans (Nat.add_le_add_left (by decide) _) (hG 5).1) (hG 5).2.1 (hG 5).2.1).2.2 x
          (hG 5).2.2.1 (hG 5).2.2.2.1 (hG 5).2.2.2.2 (hG 5).2.2.2.2
      · exact (defaultCpiHandler_splTransferChecked_general_frame _ _ _ _ _ _ _ [] hSpl
          (hInvDL.symm ▸ (by decide : (10 : UInt64) ≥ 10)) (hInvDP.symm ▸ hOp12) hRes hDef (hG 5).1
          (Nat.le_trans (Nat.add_le_add_left (by decide) _) (hG 3).1) (hG 5).2.1 (hG 3).2.1).2.2 x
          (hG 5).2.2.1 (hG 3).2.2.2.1 (hG 5).2.2.2.2 (hG 3).2.2.2.2
    rw [hPost x, hMemEq, ite_self]
    exact (hAbvP x hGe).trans (hAbv x hGe)
  · have hSub := u64_sub_toNat_noWrap (a := sMid.stackSp) (b := 344) hSp.1
    rw [← hSpPost] at hSub
    exact ⟨Nat.le_of_eq hSub.symm, by omega⟩

theorem defaultCpi_transfer_preserves_hdrs {cs s s' : SvmState}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen)
    (hLen : 7 ≤ specs.length) (hNd : ∀ j : Fin 7, (specs[j.val]'(by omega)).isDup = false)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hTok : s.readU64 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)) ≠ 0)
    (hSp : 448 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amt dexKey : UInt64} {dec bump : UInt8} {tag : UInt32}
    (hRun : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO specs 6)
      (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 4)
      (accPtr ACC_MEM_LO specs 3) (accPtr ACC_MEM_LO specs 5)
      amt dec tag dexKey bump s = .ok () s') :
    (∀ k (hk : k < specs.length), (specs[k]'hk).isDup = false →
      ∀ x : Ptr, hdrSpan specs k x → s'.mem x = s.mem x) ∧ StackStep s s' 448 := by
  unfold CPI.tokenTransferCheckedSigned at hRun
  svm_symexec hRun 15
  obtain ⟨hS1, hS2⟩ := hstack
  have hCpiMid : s₁₅.cpiHandler = defaultCpiHandler := (by svm_pres_close : _ = s.cpiHandler).trans hCpi
  obtain ⟨hHdr, hSt⟩ := mirrorTransfer_hdrs hv hLen hNd hCpiMid hTok (by svm_frame_close)
    ⟨by omega, by omega⟩ (by svm_frame_close) (by svm_frame_close) hRun
  exact ⟨hHdr, ⟨Nat.le_trans (by omega) hSt.1, Nat.le_trans hSt.2 hS2⟩⟩

#print axioms defaultCpi_transfer_preserves_hdrs

end Percolator.Verify.AbstractVaultLpTakeoverLiqVm

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpTakeoverLiqVm."
