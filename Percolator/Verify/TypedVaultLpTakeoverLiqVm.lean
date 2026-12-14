import Percolator.Verify.TypedVaultLpTakeoverLiqAux
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.Hygiene

/-!
VM header-preservation for `defaultCpiHandler` SPL transfer and `Core.dispatch` Op 12 dispatch
peeling on `ValidSerializedInput cs ACC_MEM_LO specs 10` (Issue #150, Astra 6.3 P1 #2).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpTakeoverLiqVm

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers
open Percolator.Verify.TypedVaultLpTakeoverLiqAux

private theorem u64_or_eq_zero_left {a b : UInt64} (h : a ||| b = 0) : a = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have hi := congrArg (fun v : UInt64 => v.toBitVec.getLsbD i) h
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_zero, BitVec.getLsbD_or,
    BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi ⊢
  exact hi.1
private theorem defaultCpi_isSpl_of_w0_ne_zero {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (hW0 : memReadU64 mem inv.progKeyPtr ≠ 0) (hOk : defaultCpiHandler mem inv = (0, mem')) :
    isSplTokenV1Inv mem inv := by
  unfold isSplTokenV1Inv
  exact Classical.byContradiction fun hNotSpl => by
    have hSysF : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
        memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false :=
      Bool.eq_false_iff.mpr fun h =>
        hW0 (u64_or_eq_zero_left (u64_or_eq_zero_left (u64_or_eq_zero_left (beq_iff_eq.mp h))))
    have hTokF : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
        memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
        memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
        memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = false :=
      Bool.eq_false_iff.mpr fun h => by
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact hNotSpl ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    unfold defaultCpiHandler at hOk
    simp only [hSysF, hTokF, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hOk

private def mkInfo (mem : UInt64 → UInt8) (p : Ptr) : CpiAccountInfo :=
  ⟨p, memReadU64 mem p, memReadU64 mem (p + 8), memReadU64 mem (p + 16), memReadU64 mem (p + 24),
   memReadU64 mem (p + 32), mem (p + 48) != 0, mem (p + 49) != 0⟩
private theorem decodeCpiInfos_4 (mem : UInt64 → UInt8) (p : Ptr) :
    decodeCpiInfos mem p 4 = [mkInfo mem p, mkInfo mem (p + 56), mkInfo mem (p + 56 + 56),
      mkInfo mem (p + 56 + 56 + 56)] := rfl
private theorem writeMeta_meta {p a : Ptr} {w sg : UInt8} {u v : SvmState}
    (h : CPI.writeMeta p a w sg u = .ok () v) : v.cpiHandler = u.cpiHandler ∧ v.stackSp = u.stackSp := by
  unfold CPI.writeMeta at h
  svm_symexec h
  subst_vars
  exact ⟨rfl, rfl⟩
private theorem writeInfo_meta {p a : Ptr} {u v : SvmState}
    (h : CPI.writeAccountInfo p a u = .ok () v) : v.cpiHandler = u.cpiHandler ∧ v.stackSp = u.stackSp := by
  unfold CPI.writeAccountInfo at h
  svm_symexec h
  subst_vars
  exact ⟨rfl, rfl⟩
private theorem writeInst_meta {p k m n d l : Ptr} {u v : SvmState}
    (h : CPI.writeInstruction p k m n d l u = .ok () v) :
    v.cpiHandler = u.cpiHandler ∧ v.stackSp = u.stackSp := by
  unfold CPI.writeInstruction at h
  svm_symexec h
  subst_vars
  exact ⟨rfl, rfl⟩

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
  unfold SplTokenSpecs.mirrorExecTransferChecked at hRun
  svm_symexec hRun 17
  obtain ⟨rc, sPost, hcpi, hreq⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hRc0, rfl⟩ := (require_ok_iff ..).mp hreq
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  let call : CpiCallArgs := ⟨buf, buf + 104, 4, signersPtr, if signersPtr == 0 then 0 else 1⟩
  have hOk := signedCall_of_run (call := call) hcpi
  have hM13 : sMid₁₃.cpiHandler = defaultCpiHandler ∧ sMid₁₃.stackSp = sMid₄.stackSp := by
    have h1 : sMid₄.cpiHandler = sMid.cpiHandler := by
      rw [hsMid₄, writeU8_cpiHandler, hsMid₃, writeU64_cpiHandler, hsMid₂, writeU8_cpiHandler, hsMid₁]
      rfl
    have hc := writeInst_meta hwriteInstruction
    have hb : _ ∧ _ ∧ _ ∧ _ := ⟨writeInfo_meta hwriteAccountInfo_3, writeInfo_meta hwriteAccountInfo_2,
      writeInfo_meta hwriteAccountInfo_1, writeInfo_meta hwriteAccountInfo⟩
    have ha : _ ∧ _ ∧ _ ∧ _ := ⟨writeMeta_meta hwriteMeta_3, writeMeta_meta hwriteMeta_2,
      writeMeta_meta hwriteMeta_1, writeMeta_meta hwriteMeta⟩
    exact ⟨by rw [hc.1, hb.1.1, hb.2.1.1, hb.2.2.1.1, hb.2.2.2.1, ha.1.1, ha.2.1.1, ha.2.2.1.1, ha.2.2.2.1, h1, hCpi],
      by rw [hc.2, hb.1.2, hb.2.1.2, hb.2.2.1.2, hb.2.2.2.2, ha.1.2, ha.2.1.2, ha.2.2.1.2, ha.2.2.2.2]⟩
  have hAbv : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sMid₁₃.mem x = s.mem x := fun x hx => by
    have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hF : MemStackOr sMid sMid₁₃ (fun _ => False) := by svm_frame_close
    exact (hF x fun h => h.elim (fun hlo => by omega) id).trans
      (hFMid x fun h => h.elim (fun hlo => by omega) id)
  obtain ⟨hSt1, hSt2⟩ := hstack
  have hAlloc : buf.toNat + 344 ≤ sMid.stackSp.toNat := by omega
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hNoW : ∀ q : UInt64, q.toNat ≤ 344 → (buf + q).toNat = buf.toNat + q.toNat := fun q hq =>
    u64_add_toNat_noWrap (by omega)
  have hNoW2 (a b : UInt64) (hab : a.toNat + b.toNat ≤ 344) :
      (buf + a + b).toNat = buf.toNat + (a.toNat + b.toNat) := by
    have ha := hNoW a (by omega)
    rw [u64_add_toNat_noWrap (by omega), ha]
    omega
  have hP0 : (buf + 104).toNat = buf.toNat + 104 := hNoW 104 (by decide)
  have hP1 : (buf + 104 + 56).toNat = buf.toNat + 160 := hNoW2 104 56 (by decide)
  have hEq2 : buf + 104 + 56 + 56 = buf + 104 + 112 := by
    rw [u64_add_assoc, u64_add_assoc, u64_add_assoc]
    rfl
  have hP2 : (buf + 104 + 112).toNat = buf.toNat + 216 := hNoW2 104 112 (by decide)
  have hP3 : (buf + 104 + 168).toNat = buf.toNat + 272 := hNoW2 104 168 (by decide)
  have hW0 := writeAccountInfo_ok_spec _ _ _ _ (by omega) (hE0 ▸ hwriteAccountInfo)
  have hW2 := writeAccountInfo_ok_spec _ _ _ _ (by omega) (hE2 ▸ hwriteAccountInfo_2)
  have hS10 := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_1).2.2.2.2.2.2.2.2.2.2.2
  have hS11 := hW2.2.2.2.2.2.2.2.2.2.2.2
  have hS12 := (writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_3).2.2.2.2.2.2.2.2.2.2.2
  have hS13 := (writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hwriteInstruction).2.2.2.2.2.2.2.2.2
  have hD (a b n m : Nat) (p q : Ptr) (hp : p.toNat = buf.toNat + a) (hq : q.toNat = buf.toNat + b)
      (hsep : a + n ≤ b ∨ b + m ≤ a) {y : Ptr} (hy : inSpanNat p n y) : ¬ inSpanNat q m y := by
    unfold inSpanNat at hy ⊢
    omega
  let inv := call.inv sMid₁₃
  have hDef : defaultCpiHandler sMid₁₃.mem inv = (0, CpiInvokeAuto.proposal call sMid₁₃) :=
    hM13.1 ▸ hOk.success
  let mem' := CpiInvokeAuto.proposal call sMid₁₃
  have hProgPtr : inv.progKeyPtr = AccountView.keyPtr (accPtr ACC_MEM_LO specs 6) :=
    (memReadU64_eq_readU64 sMid₁₃ buf).trans hwriteInstruction_1.program
  have hDataPtr : inv.dataPtr = buf + 328 :=
    (memReadU64_eq_readU64 sMid₁₃ (buf + 24)).trans hwriteInstruction_1.data
  have hDataLen : inv.dataLen = 10 :=
    (memReadU64_eq_readU64 sMid₁₃ (buf + 32)).trans hwriteInstruction_1.length
  have hOp12 : sMid₁₃.mem inv.dataPtr = 12 := by
    rw [hDataPtr]
    have hF : SymFrame (fun x =>
        WSpan (buf + 328 + 1) 8 x ∨ WSpan (buf + 328 + 9) 1 x ∨
        inSpanNat (buf + 40) 16 x ∨ inSpanNat (buf + 40 + 16) 16 x ∨
        inSpanNat (buf + 40 + 32) 16 x ∨ inSpanNat (buf + 40 + 48) 16 x ∨
        inSpanNat (buf + 104) 56 x ∨ inSpanNat (buf + 104 + 56) 56 x ∨
        inSpanNat (buf + 104 + 112) 56 x ∨ inSpanNat (buf + 104 + 168) 56 x ∨
        inSpanNat buf 40 x) sMid₂ sMid₁₃ := by svm_frame_close
    have hEq328 : sMid₁₃.mem (buf + 328) = sMid₂.mem (buf + 328) := hF.mem (buf + 328) (by
      have hSp2 : sMid₂.stackSp = buf := by
        rw [hsMid₂, hsMid₁]
        rfl
      simp only [WSpan, inSpanNat, not_or, hSp2, hNoW 328 (by decide), hNoW2 328 1 (by decide),
        hNoW2 328 9 (by decide), hNoW 40 (by decide), hNoW2 40 16 (by decide),
        hNoW2 40 32 (by decide), hNoW2 40 48 (by decide), hP0, hP1, hP2, hP3]
      change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      have : (328 : UInt64).toNat = 328 ∧ (1 : UInt64).toNat = 1 ∧ (9 : UInt64).toNat = 9 ∧
          (40 : UInt64).toNat = 40 ∧ (16 : UInt64).toNat = 16 ∧ (32 : UInt64).toNat = 32 ∧
          (48 : UInt64).toNat = 48 ∧ (104 : UInt64).toNat = 104 ∧ (56 : UInt64).toNat = 56 ∧
          (112 : UInt64).toNat = 112 ∧ (168 : UInt64).toNat = 168 := by decide
      omega)
    rw [hEq328, hsMid₂, u64_add_0]
    simp [SvmState.writeU8]
  have hW0Ne : memReadU64 sMid₁₃.mem inv.progKeyPtr ≠ 0 := by
    rw [hProgPtr, memReadU64_eq_readU64]
    have h6b := nonDup_slot_bounds hv (k := 6) (by omega) (hNd ⟨6, by decide⟩)
    dsimp only at h6b
    have h8k : ABI.accKeyOffset.toNat = 8 := rfl
    have hK6 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)).toNat =
        (accPtr ACC_MEM_LO specs 6).toNat + 8 := by
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), h8k]
    have hEq6 : sMid₁₃.readU64 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)) =
        s.readU64 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)) :=
      readU64_eq_of_memEqRange (by omega) fun y hy => by
        unfold inSpan at hy
        exact hAbv y (by omega)
    rwa [hEq6]
  have hSpl := defaultCpi_isSpl_of_w0_ne_zero hW0Ne hDef
  have hRdInfo (p : Ptr) (uMid : SvmState) (off : UInt64) (hp : p.toNat + 40 ≤ STACK_MEM_HI.toNat)
      (hOff : off.toNat + 8 ≤ 40)
      (hAg : ∀ y, inSpanNat p 40 y → sMid₁₃.mem y = uMid.mem y) :
      memReadU64 sMid₁₃.mem (p + off) = uMid.readU64 (p + off) := by
    have hpo : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    refine (memReadU64_eq_readU64 sMid₁₃ (p + off)).trans
      (readU64_eq_of_memEqRange (by omega) fun y hy => ?_)
    unfold inSpan at hy
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at hy
    exact hAg y ⟨by omega, by omega⟩
  have hAg0 : ∀ y, inSpanNat (buf + 104) 40 y → sMid₁₃.mem y = sMid₉.mem y := fun y hyP =>
    (hS13 y (hD 104 0 40 40 _ _ hP0 (by omega) (Or.inr (by omega)) hyP)).trans
      ((hS12 y (hD 104 272 40 51 _ _ hP0 hP3 (Or.inl (by omega)) hyP)).trans
      ((hS11 y (hD 104 216 40 51 _ _ hP0 hP2 (Or.inl (by omega)) hyP)).trans
      (hS10 y (hD 104 160 40 51 _ _ hP0 hP1 (Or.inl (by omega)) hyP))))
  have hAg2 : ∀ y, inSpanNat (buf + 104 + 112) 40 y → sMid₁₃.mem y = sMid₁₁.mem y := fun y hyP =>
    (hS13 y (hD 216 0 40 40 _ _ hP2 (by omega) (Or.inr (by omega)) hyP)).trans
      (hS12 y (hD 216 272 40 51 _ _ hP2 hP3 (Or.inl (by omega)) hyP))
  let i0 := mkInfo sMid₁₃.mem (buf + 104)
  let i1 := mkInfo sMid₁₃.mem (buf + 104 + 56)
  let i2 := mkInfo sMid₁₃.mem (buf + 104 + 56 + 56)
  let i3 := mkInfo sMid₁₃.mem (buf + 104 + 56 + 56 + 56)
  have hInfL : inv.infos = [i0, i1, i2, i3] := decodeCpiInfos_4 sMid₁₃.mem (buf + 104)
  have hSD : i0.dataPtr = AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) :=
    (hRdInfo (buf + 104) sMid₉ 24 (by omega) (by decide) hAg0).trans hW0.2.2.2.2.2.2.2.1
  have hSL : i0.lamportsPtr = accPtr ACC_MEM_LO specs 5 + ABI.accLamportsOffset :=
    (hRdInfo (buf + 104) sMid₉ 8 (by omega) (by decide) hAg0).trans hW0.2.2.2.2.2.1
  have hDD : i2.dataPtr = AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) := by
    dsimp only [i2, mkInfo]
    rw [hEq2]
    exact (hRdInfo (buf + 104 + 112) sMid₁₁ 24 (by omega) (by decide) hAg2).trans hW2.2.2.2.2.2.2.2.1
  have hDL : i2.lamportsPtr = accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset := by
    dsimp only [i2, mkInfo]
    rw [hEq2]
    exact (hRdInfo (buf + 104 + 112) sMid₁₁ 8 (by omega) (by decide) hAg2).trans hW2.2.2.2.2.2.1
  have h5b := nonDup_slot_bounds hv (k := 5) (by omega) (hNd ⟨5, by decide⟩)
  have h3b := nonDup_slot_bounds hv (k := 3) (by omega) (hNd ⟨3, by decide⟩)
  dsimp only at h5b h3b
  rw [h5b.2.2.1] at h5b
  rw [h3b.2.2.1] at h3b
  have hC : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 ∧ ABI.accLamportsOffset.toNat = 72 ∧
      ABI.accDataOffset.toNat = 88 ∧ (64 : UInt64).toNat = 64 ∧ (65 : UInt64).toNat = 65 ∧
      (8 : UInt64).toNat = 8 := by decide
  have hD5 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 88 :=
    u64_add_toNat_noWrap (by omega)
  have hD3 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 88 :=
    u64_add_toNat_noWrap (by omega)
  have hFr := (defaultCpiHandler_splTransferChecked_general_frame sMid₁₃.mem mem' inv
    i0 i1 i2 i3 [] hSpl (by rw [hDataLen]
                            decide) hOp12 hInfL hDef
    (by rw [hSD, u64_add_toNat_noWrap (by omega), hD5]
        omega)
    (by rw [hDD, u64_add_toNat_noWrap (by omega), hD3]
        omega)
    (by rw [hSL, u64_add_toNat_noWrap (by omega), hC.2.1]
        omega)
    (by rw [hDL, u64_add_toNat_noWrap (by omega), hC.2.1]
        omega)).2.2
  refine ⟨fun k hk hNdK x hx => ?_, ?_⟩
  · have hMemEq : mem' x = sMid₁₃.mem x := hFr x
      (hSD ▸ hdrSpan_not_in_data hv (by omega) hk (hNd ⟨5, by decide⟩) hNdK (off := 64) (sz := 65) (by omega) hx)
      (hDD ▸ hdrSpan_not_in_data hv (by omega) hk (hNd ⟨3, by decide⟩) hNdK (off := 64) (sz := 8) (by omega) hx)
      (hSL ▸ hdrSpan_not_in_lamports hv (by omega) hk (hNd ⟨5, by decide⟩) hNdK hx)
      (hDL ▸ hdrSpan_not_in_lamports hv (by omega) hk (hNd ⟨3, by decide⟩) hNdK hx)
    rw [hOk.writeback x]
    change (if _ then mem' x else sMid₁₃.mem x) = _
    rw [hMemEq, ite_self]
    exact hAbv x (hdrSpan_ge_accLo hv hk hNdK hx)
  · obtain ⟨hO1, hO2⟩ := hOk.frame.stack
    rw [hM13.2] at hO1 hO2
    exact ⟨by omega, by omega⟩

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
  have hW32 (u : SvmState) (p : Ptr) (v : UInt32) : (u.writeU32 p v).cpiHandler = u.cpiHandler := rfl
  have hCpiMid : s₁₅.cpiHandler = defaultCpiHandler := by
    rw [hs₁₅, writeU64_cpiHandler, hs₁₄, writeU64_cpiHandler, hs₁₃, writeU64_cpiHandler,
      hs₁₂, writeU64_cpiHandler, hs₁₁, writeU64_cpiHandler, hs₁₀, writeU64_cpiHandler,
      hs₉, writeU64_cpiHandler, hs₈, writeU64_cpiHandler, hs₇, writeU8_cpiHandler, hs₆, hW32,
      hs₅, writeU64_cpiHandler, hs₄, writeU64_cpiHandler, hs₃, writeU64_cpiHandler,
      hs₂, writeU64_cpiHandler, hs₁]
    exact hCpi
  obtain ⟨hHdr, hSt⟩ := mirrorTransfer_hdrs hv hLen hNd hCpiMid hTok (by svm_frame_close)
    ⟨by omega, by omega⟩ (by svm_frame_close) (by svm_frame_close) hRun
  exact ⟨hHdr, ⟨Nat.le_trans (by omega) hSt.1, Nat.le_trans hSt.2 hS2⟩⟩

#print axioms defaultCpi_transfer_preserves_hdrs

end Percolator.Verify.TypedVaultLpTakeoverLiqVm

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpTakeoverLiqVm."
