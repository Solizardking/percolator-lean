import Percolator.Verify.TypedVaultQueueCpiLiqLen
import LeanSVM.Verify.Hygiene

/-!
Preservation of `accDataLenOffset` (bytes `80..88`) across `CPI.tokenTransferCheckedSigned`
under `s.cpiHandler = defaultCpiHandler` for EVERY non-duplicate slot `k < specs.length`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiLiqAllLens

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedVaultQueueCpiGeom
open Percolator.Verify.TypedVaultQueueCpiLiqVm Percolator.Verify.TypedVaultQueueCpiLiqGeom
open Percolator.Verify.TypedVaultQueueCpiLiqPost Percolator.Verify.TypedVaultQueueCpiLiqLen

private theorem slot_len_outside_info {cs : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen)
    {j k : Nat} (hj : j < specs.length) (hk : k < specs.length)
    (hNdJ : (specs[j]'hj).isDup = false) (hNdK : (specs[k]'hk).isDup = false)
    {off : Nat} (hOff : off < 8) :
    let x := accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off
    ((accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 ∧
      ¬ inSpan (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset) 8 x) ∧
    ((AccountView.dataPtr (accPtr ACC_MEM_LO specs j)).toNat + (specs[j]'hj).dataLen.toNat ≤ 2 ^ 64 ∧
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO specs j)) (specs[j]'hj).dataLen.toNat x) := by
  intro x
  have hBj := nonDup_slot_bounds hv hj hNdJ
  have hBk := nonDup_slot_bounds hv hk hNdK
  dsimp only at hBj hBk
  rw [hBj.2.2.1] at hBj
  rw [hBk.2.2.1] at hBk
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hLamJ : (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset).toNat =
      (accPtr ACC_MEM_LO specs j).toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  have hDataJ : (AccountView.dataPtr (accPtr ACC_MEM_LO specs j)).toNat =
      (accPtr ACC_MEM_LO specs j).toNat + 88 := by
    change (accPtr ACC_MEM_LO specs j + ABI.accDataOffset).toNat = _
    rw [u64_add_toNat_noWrap (by omega), h88]
  have hX : x.toNat = (accPtr ACC_MEM_LO specs k).toNat + 80 + off := by
    change (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), h80]
                                       omega), u64_add_toNat_noWrap (by omega), h80]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  by_cases hEq : j = k
  · subst hEq
    refine ⟨⟨by omega, fun hIn => by
      unfold inSpan at hIn
      omega⟩, ⟨by omega, fun hIn => by
      unfold inSpanNat at hIn
      omega⟩⟩
  · have hDisj := slot_disj_other hv hj hk hEq
    refine ⟨⟨by omega, fun hIn => by
      unfold inSpan at hIn
      omega⟩, ⟨by omega, fun hIn => by
      unfold inSpanNat at hIn
      omega⟩⟩

private theorem decode_written_info {s s' : SvmState} {specs : List SerializedAccSpec}
    {p : UInt64} {j : Nat} (hj : j < specs.length)
    (hp : p.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hw : CPI.writeAccountInfo p (accPtr ACC_MEM_LO specs j) s = .ok () s')
    (hDl : s.readU64 (accPtr ACC_MEM_LO specs j + ABI.accDataLenOffset) = (specs[j]'hj).dataLen)
    {mem : UInt64 → UInt8} (hEq : ∀ y, inSpanNat p 40 y → mem y = s'.mem y) :
    let info := CpiAccountInfo.mk p (memReadU64 mem p) (memReadU64 mem (p + 8))
      (memReadU64 mem (p + 16)) (memReadU64 mem (p + 24)) (memReadU64 mem (p + 32))
      (mem (p + 48) != 0) (mem (p + 49) != 0)
    info.lamportsPtr = accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset ∧
    info.dataPtr = AccountView.dataPtr (accPtr ACC_MEM_LO specs j) ∧
    info.dataLen = (specs[j]'hj).dataLen := by
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hW := writeAccountInfo_ok_spec p (accPtr ACC_MEM_LO specs j) s s' (by omega) hw
  have hRd (off : UInt64) (ho : off.toNat + 8 ≤ 40) : memReadU64 mem (p + off) = s'.readU64 (p + off) :=
    memReadU64_eq_readU64_of_bytes fun k hk => hEq _ (by
      unfold inSpanNat
      rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega)]
                                         omega), u64_add_toNat_noWrap (by omega)]
      omega)
  refine ⟨(hRd 8 (by decide)).trans hW.2.2.2.2.2.1,
    (hRd 24 (by decide)).trans hW.2.2.2.2.2.2.2.1,
    ((hRd 16 (by decide)).trans hW.2.2.2.2.2.2.1).trans hDl⟩

private theorem writeMeta_cpiH {p a : Ptr} {w sg : UInt8} {s t : SvmState}
    (h : CPI.writeMeta p a w sg s = .ok () t) : t.cpiHandler = s.cpiHandler := by
  unfold CPI.writeMeta at h
  svm_symexec h
  subst_vars
  rfl

private theorem writeAccInfo_cpiH {p a : Ptr} {s t : SvmState}
    (h : CPI.writeAccountInfo p a s = .ok () t) : t.cpiHandler = s.cpiHandler := by
  unfold CPI.writeAccountInfo at h
  svm_symexec h
  subst_vars
  rfl

private theorem writeIx_cpiH {p k m n d l : Ptr} {s t : SvmState}
    (h : CPI.writeInstruction p k m n d l s = .ok () t) : t.cpiHandler = s.cpiHandler := by
  unfold CPI.writeInstruction at h
  svm_symexec h
  subst_vars
  rfl

private theorem mirrorTransfer_all_lens {cs s sMid s' : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hDef : sMid.cpiHandler = defaultCpiHandler)
    (hDlS : ∀ k : Fin 7, k.val < 6 →
      s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen)
    (hFMid : MemStackOr s sMid (fun _ => False))
    (hSp : 344 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {tok accs4 amount signersPtr : UInt64} {dec : UInt8}
    (hE0 : sMid.readU64 (accs4 + 0) = accPtr ACC_MEM_LO specs 5)
    (hE1 : sMid.readU64 (accs4 + 8) = accPtr ACC_MEM_LO specs 4)
    (hE2 : sMid.readU64 (accs4 + 16) = accPtr ACC_MEM_LO specs 3)
    (hE3 : sMid.readU64 (accs4 + 24) = accPtr ACC_MEM_LO specs 5)
    (hRun : SplTokenSpecs.mirrorExecTransferChecked tok accs4 amount dec signersPtr sMid = .ok () s') :
    ∀ (k : Nat) (hk : k < specs.length), (specs[k]'hk).isDup = false →
      ∀ off < 8, s'.mem (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off) =
        s.mem (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off) := by
  unfold SplTokenSpecs.mirrorExecTransferChecked at hRun
  svm_symexec hRun 17
  have hB6 := nonDup_slot_bounds hv (k := 6) (by omega) (hNd ⟨6, by decide⟩)
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := hB6.1
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hAlloc : buf.toNat + 344 ≤ sMid.stackSp.toNat := by
    have := hstack.1
    have := hstack.2
    omega
  have hAbv (u : SvmState) (hF : MemStackOr sMid u (fun _ => False)) :
      ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x := fun x hx =>
    (hF x fun h => h.elim (fun hlo => by omega) id).trans (hFMid x fun h => h.elim (fun hlo => by omega) id)
  have hReadDl (u : SvmState) (hF : MemStackOr sMid u (fun _ => False)) (j : Fin 7) (hj : j.val < 6) :
      u.readU64 (accPtr ACC_MEM_LO specs j.val + ABI.accDataLenOffset) = (specs[j.val]'(by omega)).dataLen := by
    have hBj := nonDup_slot_bounds hv (k := j.val) (by omega) (hNd j)
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    exact (readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega), h80]
                                        omega) fun y hy => hAbv u hF y (by
      unfold inSpan at hy
      rw [u64_add_toNat_noWrap (by omega), h80] at hy
      omega)).trans (hDlS j hj)
  have hNoW : ∀ q : UInt64, q.toNat ≤ 344 → (buf + q).toNat = buf.toNat + q.toNat := fun q hq =>
    u64_add_toNat_noWrap (by omega)
  have hP0 : (buf + 104).toNat = buf.toNat + 104 := hNoW 104 (by decide)
  have hP1 : (buf + 104 + 56).toNat = buf.toNat + 160 :=
    (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 160 (by decide))
  have hEq2 : buf + 104 + 56 + 56 = buf + 104 + 112 := by
    rw [u64_add_assoc, u64_add_assoc, u64_add_assoc]
    rfl
  have hEq3 : buf + 104 + 56 + 56 + 56 = buf + 104 + 168 := by
    rw [hEq2, u64_add_assoc, u64_add_assoc, u64_add_assoc]
    rfl
  have hP2 : (buf + 104 + 112).toNat = buf.toNat + 216 :=
    (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 216 (by decide))
  have hP3 : (buf + 104 + 168).toNat = buf.toNat + 272 :=
    (congrArg UInt64.toNat (u64_add_assoc ..)).trans (hNoW 272 (by decide))
  have hS10 := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_1).2.2.2.2.2.2.2.2.2.2.2
  have hS11 := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_2).2.2.2.2.2.2.2.2.2.2.2
  have hS12 := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_3).2.2.2.2.2.2.2.2.2.2.2
  have hW13 := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hwriteInstruction
  have hD (a b n m : Nat) (p q : Ptr) (hp : p.toNat = buf.toNat + a) (hq : q.toNat = buf.toNat + b)
      (hsep : a + n ≤ b ∨ b + m ≤ a) {y : Ptr} (hy : inSpanNat p n y) : ¬ inSpanNat q m y := by
    unfold inSpanNat at hy ⊢
    omega
  obtain ⟨rc, sPost, hcpi, hreq⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hRcEq, rfl⟩ := (require_ok_iff ..).mp hreq
  have hRc0 : rc = 0 := beq_iff_eq.mp hRcEq
  subst hRc0
  have hDef13 : sMid₁₃.cpiHandler = defaultCpiHandler := by
    rw [writeIx_cpiH hwriteInstruction, writeAccInfo_cpiH hwriteAccountInfo_3,
      writeAccInfo_cpiH hwriteAccountInfo_2, writeAccInfo_cpiH hwriteAccountInfo_1,
      writeAccInfo_cpiH hwriteAccountInfo, writeMeta_cpiH hwriteMeta_3,
      writeMeta_cpiH hwriteMeta_2, writeMeta_cpiH hwriteMeta_1, writeMeta_cpiH hwriteMeta,
      hsMid₄, hsMid₃, hsMid₂, hsMid₁]
    exact hDef
  have hInvDl : (decodeCpiInvocation sMid₁₃.mem buf (buf + 104) 4 signersPtr
      (if (signersPtr == 0) = true then 0 else 1)
      sMid₁₃.callerProgramId sMid₁₃.txDataAllocated sMid₁₃.callerSlotPrivileges).dataLen = 10 := by
    dsimp only [decodeCpiInvocation]
    rw [memReadU64_eq_readU64]
    exact hW13.2.2.2.2.2.2.2.2.1
  have hInvDp : (decodeCpiInvocation sMid₁₃.mem buf (buf + 104) 4 signersPtr
      (if (signersPtr == 0) = true then 0 else 1)
      sMid₁₃.callerProgramId sMid₁₃.txDataAllocated sMid₁₃.callerSlotPrivileges).dataPtr = buf + 328 := by
    dsimp only [decodeCpiInvocation]
    rw [memReadU64_eq_readU64]
    exact hW13.2.2.2.2.2.2.2.1
  have hInvOp : sMid₁₃.mem (decodeCpiInvocation sMid₁₃.mem buf (buf + 104) 4 signersPtr
      (if (signersPtr == 0) = true then 0 else 1)
      sMid₁₃.callerProgramId sMid₁₃.txDataAllocated sMid₁₃.callerSlotPrivileges).dataPtr = 12 := by
    rw [hInvDp]
    change sMid₁₃.readU8 (buf + 328) = 12
    have hP328 : (buf + 328).toNat = buf.toNat + 328 := hNoW 328 (by decide)
    have hEq4 : sMid₁₃.readU8 (buf + 328) = sMid₂.readU8 (buf + 328) := by svm_frame_close
    rw [hEq4, hsMid₂, u64_add_0]
    simp [SvmState.readU8, SvmState.writeU8]
  intro k hk hNdK off hOff
  have hBk := nonDup_slot_bounds hv hk hNdK
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hXGe : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off).toNat := by
    rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), h80]
                                       omega), u64_add_toNat_noWrap (by omega), h80]
    omega
  have hSys := sysInvokeSignedC_defaultSpl12_preserves hDef13 hcpi hInvDl hInvOp
    (x := accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off) (fun info hMem => by
    dsimp only [decodeCpiInvocation] at hMem
    rw [show (4 : UInt64).toNat = 4 from rfl] at hMem
    simp only [decodeCpiInfos, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · obtain ⟨h1, h2, h3⟩ := decode_written_info (j := 5) (by omega) (by omega)
        (hE0 ▸ hwriteAccountInfo) (hReadDl sMid₈ (by svm_frame_close) ⟨5, by decide⟩ (by decide))
        (fun y hy => (hW13.2.2.2.2.2.2.2.2.2 y (hD 104 0 40 40 _ _ hP0 (by omega) (Or.inr (by omega)) hy)).trans
          ((hS12 y (hD 104 272 40 51 _ _ hP0 hP3 (Or.inl (by omega)) hy)).trans
          ((hS11 y (hD 104 216 40 51 _ _ hP0 hP2 (Or.inl (by omega)) hy)).trans
          (hS10 y (hD 104 160 40 51 _ _ hP0 hP1 (Or.inl (by omega)) hy)))))
      rw [h1, h2, h3]
      exact slot_len_outside_info hv (by omega) hk (hNd ⟨5, by decide⟩) hNdK hOff
    · obtain ⟨h1, h2, h3⟩ := decode_written_info (j := 4) (by omega) (by omega)
        (hE1 ▸ hwriteAccountInfo_1) (hReadDl sMid₉ (by svm_frame_close) ⟨4, by decide⟩ (by decide))
        (fun y hy => (hW13.2.2.2.2.2.2.2.2.2 y (hD 160 0 40 40 _ _ hP1 (by omega) (Or.inr (by omega)) hy)).trans
          ((hS12 y (hD 160 272 40 51 _ _ hP1 hP3 (Or.inl (by omega)) hy)).trans
          (hS11 y (hD 160 216 40 51 _ _ hP1 hP2 (Or.inl (by omega)) hy))))
      rw [h1, h2, h3]
      exact slot_len_outside_info hv (by omega) hk (hNd ⟨4, by decide⟩) hNdK hOff
    · rw [hEq2]
      obtain ⟨h1, h2, h3⟩ := decode_written_info (j := 3) (by omega) (by omega)
        (hE2 ▸ hwriteAccountInfo_2) (hReadDl sMid₁₀ (by svm_frame_close) ⟨3, by decide⟩ (by decide))
        (fun y hy => (hW13.2.2.2.2.2.2.2.2.2 y (hD 216 0 40 40 _ _ hP2 (by omega) (Or.inr (by omega)) hy)).trans
          (hS12 y (hD 216 272 40 51 _ _ hP2 hP3 (Or.inl (by omega)) hy)))
      rw [h1, h2, h3]
      exact slot_len_outside_info hv (by omega) hk (hNd ⟨3, by decide⟩) hNdK hOff
    · rw [hEq3]
      obtain ⟨h1, h2, h3⟩ := decode_written_info (j := 5) (by omega) (by omega)
        (hE3 ▸ hwriteAccountInfo_3) (hReadDl sMid₁₁ (by svm_frame_close) ⟨5, by decide⟩ (by decide))
        (fun y hy => hW13.2.2.2.2.2.2.2.2.2 y (hD 272 0 40 40 _ _ hP3 (by omega) (Or.inr (by omega)) hy))
      rw [h1, h2, h3]
      exact slot_len_outside_info hv (by omega) hk (hNd ⟨5, by decide⟩) hNdK hOff)
  exact hSys.trans (hAbv sMid₁₃ (by svm_frame_close) _ hXGe)

/-- `CPI.tokenTransferCheckedSigned` under `s.cpiHandler = defaultCpiHandler` preserves every
non-duplicate slot's 8-byte `accDataLenOffset` header. -/
theorem tokenTransferSigned_all_lens {cs s s' : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hDef : s.cpiHandler = defaultCpiHandler)
    (hDl : ∀ k : Fin 7, k.val < 6 →
      s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen)
    {tok amount keySeedPtr : UInt64} {dec bump : UInt8} {tagU32 : UInt32}
    (hSp : 448 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : CPI.tokenTransferCheckedSigned tok (accPtr ACC_MEM_LO specs 5)
      (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 3)
      (accPtr ACC_MEM_LO specs 5) amount dec tagU32 keySeedPtr bump s = .ok () s') :
    ∀ (k : Nat) (hk : k < specs.length), (specs[k]'hk).isDup = false →
      ∀ off < 8, s'.mem (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off) =
        s.mem (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off) := by
  unfold CPI.tokenTransferCheckedSigned at hRun
  svm_symexec hRun 15
  have hS1 := hstack.1
  have hS2 := hstack.2
  refine mirrorTransfer_all_lens hv hLen hNd ?_ hDl (by svm_frame_close) ⟨by omega, by omega⟩
    (by svm_frame_close) (by svm_frame_close) (by svm_frame_close) (by svm_frame_close) hRun
  subst_vars
  exact hDef

#print axioms tokenTransferSigned_all_lens

end Percolator.Verify.TypedVaultQueueCpiLiqAllLens

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiLiqAllLens."
