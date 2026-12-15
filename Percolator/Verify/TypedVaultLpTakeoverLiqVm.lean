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
    cases hRes : resolveDefaultCpiInfos mem inv with
    | none =>
      simp only [hRes] at hOk
      cases hOk
    | some resolved =>
      simp only [hRes, hSysF, hTokF, Bool.false_eq_true, ↓reduceIte] at hOk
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

private theorem hdr_outside_spl12 {cs : SvmState} {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    {i0 i1 i2 dst' auth' : CpiAccountInfo} {k : Nat} {x : Ptr}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen)
    (hLen : 7 ≤ specs.length) (hNd5 : (specs[5]'(by omega)).isDup = false)
    (hNd3 : (specs[3]'(by omega)).isDup = false) (hk : k < specs.length)
    (hNdK : (specs[k]'hk).isDup = false) (hx : hdrSpan specs k x)
    (hSpl : isSplTokenV1Inv mem inv) (hDataLen : inv.dataLen = 10)
    (hOp12 : mem inv.dataPtr = 12)
    (hRes : resolveDefaultCpiInfos mem inv = some [i0, i1, dst', auth'])
    (hDef : defaultCpiHandler mem inv = (0, mem'))
    (hDstOr : dst' = i0 ∨ dst' = i2)
    (hSD : i0.dataPtr = AccountView.dataPtr (accPtr ACC_MEM_LO specs 5))
    (hDD : i2.dataPtr = AccountView.dataPtr (accPtr ACC_MEM_LO specs 3))
    (hSL : i0.lamportsPtr = accPtr ACC_MEM_LO specs 5 + ABI.accLamportsOffset)
    (hDL : i2.lamportsPtr = accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset)
    (hSDB : (i0.dataPtr + 64).toNat + 65 ≤ 2 ^ 64)
    (hDDB : (dst'.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hSLB : i0.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hDLB : dst'.lamportsPtr.toNat + 8 ≤ 2 ^ 64) :
    mem' x = mem x := by
  have hFr := (defaultCpiHandler_splTransferChecked_general_frame mem mem' inv
    i0 i1 dst' auth' [] hSpl (by
      rw [hDataLen]
      decide) hOp12 hRes hDef hSDB hDDB hSLB hDLB).2.2
  have hM : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  have hDstData : ¬ inSpan (dst'.dataPtr + 64) 8 x := by
    rcases hDstOr with hDstEq | hDstEq
    · rw [hDstEq, hSD]
      exact hdrSpan_not_in_data hv (by omega) hk hNd5 hNdK (off := 64) (sz := 8) (by omega) hx
    · rw [hDstEq, hDD]
      exact hdrSpan_not_in_data hv (by omega) hk hNd3 hNdK (off := 64) (sz := 8) (by omega) hx
  have hDstLam : ¬ inSpan dst'.lamportsPtr 8 x := by
    rcases hDstOr with hDstEq | hDstEq
    · rw [hDstEq, hSL]
      exact hdrSpan_not_in_lamports hv (by omega) hk hNd5 hNdK hx
    · rw [hDstEq, hDL]
      exact hdrSpan_not_in_lamports hv (by omega) hk hNd3 hNdK hx
  have hSrcData : ¬ inSpan (i0.dataPtr + 64) 65 x := by
    rw [hSD]
    exact hdrSpan_not_in_data hv (by omega) hk hNd5 hNdK (off := 64) (sz := 65) (by omega) hx
  have hSrcLam : ¬ inSpan i0.lamportsPtr 8 x := by
    rw [hSL]
    exact hdrSpan_not_in_lamports hv (by omega) hk hNd5 hNdK hx
  exact hFr x hSrcData hDstData hSrcLam hDstLam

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
  have hW1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_1
  have hW2 := writeAccountInfo_ok_spec _ _ _ _ (by omega) (hE2 ▸ hwriteAccountInfo_2)
  have hW3 := writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_3
  have hS10 := hW1.2.2.2.2.2.2.2.2.2.2.2
  have hS11 := hW2.2.2.2.2.2.2.2.2.2.2.2
  have hS12 := hW3.2.2.2.2.2.2.2.2.2.2.2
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
  have hInvMPtr : inv.metasPtr = buf + 40 :=
    (memReadU64_eq_readU64 sMid₁₃ (buf + 8)).trans hwriteInstruction_1.metas
  have hInvMLen : inv.metasLen = 4 :=
    (memReadU64_eq_readU64 sMid₁₃ (buf + 16)).trans hwriteInstruction_1.count
  have hInvMPtrNz : inv.metasPtr ≠ 0 := by
    rw [hInvMPtr]
    intro h0
    have h40 : (buf + 40).toNat = buf.toNat + 40 := hNoW 40 (by decide)
    have h0n := congrArg UInt64.toNat h0
    have hz : (0 : UInt64).toNat = 0 := rfl
    omega
  have hRd0 (p : Ptr) (uMid : SvmState) (hp : p.toNat + 8 ≤ STACK_MEM_HI.toNat)
      (hAg : ∀ y, inSpanNat p 8 y → sMid₁₃.mem y = uMid.mem y) :
      memReadU64 sMid₁₃.mem p = uMid.readU64 p := by
    refine (memReadU64_eq_readU64 sMid₁₃ p).trans
      (readU64_eq_of_memEqRange (by omega) fun y hy => ?_)
    unfold inSpan at hy
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at hy
    exact hAg y ⟨by omega, by omega⟩
  have hS5 := writeMeta_ok_spec _ _ _ _ _ _ (by
    have h40n : (40 : UInt64).toNat = 40 := rfl
    rw [hNoW 40 (by decide), h40n]
    omega) (hE0 ▸ hwriteMeta)
  have hS6 := writeMeta_ok_spec _ _ _ _ _ _ (by
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have h16n : (16 : UInt64).toNat = 16 := rfl
    rw [hNoW2 40 16 (by decide), h40n, h16n]
    omega) hwriteMeta_1
  have hS7 := writeMeta_ok_spec _ _ _ _ _ _ (by
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have h32n : (32 : UInt64).toNat = 32 := rfl
    rw [hNoW2 40 32 (by decide), h40n, h32n]
    omega) (hE2 ▸ hwriteMeta_2)
  have hS8 := writeMeta_ok_spec _ _ _ _ _ _ (by
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have h48n : (48 : UInt64).toNat = 48 := rfl
    rw [hNoW2 40 48 (by decide), h40n, h48n]
    omega) hwriteMeta_3
  have hS9 := (writeAccountInfo_ok_spec _ _ _ _ (by omega) (hE0 ▸ hwriteAccountInfo)).2.2.2.2.2.2.2.2.2.2.2
  have hAgM : ∀ y, inSpanNat (buf + 40) 64 y → sMid₁₃.mem y = sMid₈.mem y := fun y hy =>
    (hS13 y (hD 40 0 64 40 _ _ (hNoW 40 (by decide)) (by omega) (Or.inr (by decide)) hy)).trans
    ((hS12 y (hD 40 272 64 51 _ _ (hNoW 40 (by decide)) hP3 (Or.inl (by decide)) hy)).trans
    ((hS11 y (hD 40 216 64 51 _ _ (hNoW 40 (by decide)) hP2 (Or.inl (by decide)) hy)).trans
    ((hS10 y (hD 40 160 64 51 _ _ (hNoW 40 (by decide)) hP1 (Or.inl (by decide)) hy)).trans
    (hS9 y (hD 40 104 64 51 _ _ (hNoW 40 (by decide)) hP0 (Or.inl (by decide)) hy)))))
  have hMSub (a : Nat) (p : Ptr) (hp : p.toNat = buf.toNat + a) (ha : 40 ≤ a) (hle : a + 8 ≤ 104)
      {y : Ptr} (hy : inSpanNat p 8 y) : inSpanNat (buf + 40) 64 y := by
    have h40 := hNoW 40 (by decide)
    have h40n : (40 : UInt64).toNat = 40 := rfl
    unfold inSpanNat at hy ⊢
    omega
  have hM0K : memReadU64 sMid₁₃.mem inv.metasPtr = i0.keyPtr := by
    have hK : i0.keyPtr = AccountView.keyPtr (accPtr ACC_MEM_LO specs 5) :=
      (hRd0 (buf + 104) sMid₉ (by omega) fun y hy =>
        hAg0 y ⟨hy.1, Nat.lt_of_lt_of_le hy.2 (Nat.add_le_add_left (by decide : 8 ≤ 40) _)⟩).trans
        hW0.2.2.2.2.1
    rw [hInvMPtr, hK, ← hS5.2.2.2.2.1]
    have h40n : (40 : UInt64).toNat = 40 := rfl
    exact hRd0 (buf + 40) sMid₅ (by
      rw [hNoW 40 (by decide), h40n]
      omega) fun y hy =>
      (hAgM y (hMSub 40 _ (hNoW 40 (by decide)) (by decide) (by decide) hy)).trans
      ((hS8.2.2.2.2.2.2.2 y (hD 40 88 8 10 _ _ (hNoW 40 (by decide)) (hNoW2 40 48 (by decide))
        (Or.inl (by decide)) hy)).trans
      ((hS7.2.2.2.2.2.2.2 y (hD 40 72 8 10 _ _ (hNoW 40 (by decide)) (hNoW2 40 32 (by decide))
        (Or.inl (by decide)) hy)).trans
      (hS6.2.2.2.2.2.2.2 y (hD 40 56 8 10 _ _ (hNoW 40 (by decide)) (hNoW2 40 16 (by decide))
        (Or.inl (by decide)) hy))))
  have hM1K : memReadU64 sMid₁₃.mem (inv.metasPtr + 16) = i1.keyPtr := by
    have hAg1 : ∀ y, inSpanNat (buf + 104 + 56) 8 y → sMid₁₃.mem y = sMid₁₀.mem y := fun y hyP =>
      (hS13 y (hD 160 0 8 40 _ _ hP1 (by omega) (Or.inr (by decide)) hyP)).trans
        ((hS12 y (hD 160 272 8 51 _ _ hP1 hP3 (Or.inl (by decide)) hyP)).trans
        (hS11 y (hD 160 216 8 51 _ _ hP1 hP2 (Or.inl (by decide)) hyP)))
    have hK : i1.keyPtr = AccountView.keyPtr (sMid.readU64 (accs4 + 8)) := by
      dsimp only [i1, mkInfo]
      exact (hRd0 (buf + 104 + 56) sMid₁₀ (by omega) hAg1).trans hW1.2.2.2.2.1
    rw [hInvMPtr, hK, ← hS6.2.2.2.2.1]
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have h16n : (16 : UInt64).toNat = 16 := rfl
    exact hRd0 (buf + 40 + 16) sMid₆ (by
      rw [hNoW2 40 16 (by decide), h40n, h16n]
      omega) fun y hy =>
      (hAgM y (hMSub 56 _ (hNoW2 40 16 (by decide)) (by decide) (by decide) hy)).trans
      ((hS8.2.2.2.2.2.2.2 y (hD 56 88 8 10 _ _ (hNoW2 40 16 (by decide)) (hNoW2 40 48 (by decide))
        (Or.inl (by decide)) hy)).trans
      (hS7.2.2.2.2.2.2.2 y (hD 56 72 8 10 _ _ (hNoW2 40 16 (by decide)) (hNoW2 40 32 (by decide))
        (Or.inl (by decide)) hy)))
  have hM2K : memReadU64 sMid₁₃.mem (inv.metasPtr + 16 + 16) = i2.keyPtr := by
    have hK : i2.keyPtr = AccountView.keyPtr (accPtr ACC_MEM_LO specs 3) := by
      dsimp only [i2, mkInfo]
      rw [hEq2]
      exact (hRd0 (buf + 104 + 112) sMid₁₁ (by omega) fun y hy =>
        hAg2 y ⟨hy.1, Nat.lt_of_lt_of_le hy.2 (Nat.add_le_add_left (by decide : 8 ≤ 40) _)⟩).trans
        hW2.2.2.2.2.1
    rw [hInvMPtr, show buf + 40 + 16 + 16 = buf + 40 + 32 from by
      rw [u64_add_assoc (buf + 40) 16 16]
      rfl, hK, ← hS7.2.2.2.2.1]
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have h32n : (32 : UInt64).toNat = 32 := rfl
    exact hRd0 (buf + 40 + 32) sMid₇ (by
      rw [hNoW2 40 32 (by decide), h40n, h32n]
      omega) fun y hy =>
      (hAgM y (hMSub 72 _ (hNoW2 40 32 (by decide)) (by decide) (by decide) hy)).trans
      (hS8.2.2.2.2.2.2.2 y (hD 72 88 8 10 _ _ (hNoW2 40 32 (by decide)) (hNoW2 40 48 (by decide))
        (Or.inl (by decide)) hy))
  have hM3K : memReadU64 sMid₁₃.mem (inv.metasPtr + 16 + 16 + 16) = i3.keyPtr := by
    have hEq3 : buf + 104 + 56 + 56 + 56 = buf + 104 + 168 := by
      rw [u64_add_assoc (buf + 104) 56 56, show (56 : UInt64) + 56 = 112 from rfl,
        u64_add_assoc (buf + 104) 112 56, show (112 : UInt64) + 56 = 168 from rfl]
    have hK : i3.keyPtr = AccountView.keyPtr (sMid.readU64 (accs4 + 24)) := by
      dsimp only [i3, mkInfo]
      rw [hEq3]
      exact (hRd0 (buf + 104 + 168) sMid₁₂ (by omega)
        (fun y hyP => hS13 y (hD 272 0 8 40 _ _ hP3 (by omega) (Or.inr (by decide)) hyP))).trans
        hW3.2.2.2.2.1
    rw [hInvMPtr, show buf + 40 + 16 + 16 + 16 = buf + 40 + 48 from by
      rw [u64_add_assoc (buf + 40) 16 16, show (16 : UInt64) + 16 = 32 from rfl,
        u64_add_assoc (buf + 40) 32 16, show (32 : UInt64) + 16 = 48 from rfl],
      hK, ← hS8.2.2.2.2.1]
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have h48n : (48 : UInt64).toNat = 48 := rfl
    exact hRd0 (buf + 40 + 48) sMid₈ (by
      rw [hNoW2 40 48 (by decide), h40n, h48n]
      omega) fun y hy =>
      hAgM y (hMSub 88 _ (hNoW2 40 48 (by decide)) (by decide) (by decide) hy)
  obtain ⟨dst', auth', hDstOr, _, _, _, _, hRes⟩ :=
    SplTokenSpecs.resolveDefaultCpiInfos_splTransferChecked_of_metas4 sMid₁₃.mem mem' inv
      i0 i1 i2 i3 hSpl (by
        rw [hDataLen]
        decide)
      hOp12 hInfL hInvMLen hInvMPtrNz hM0K hM1K hM2K hM3K hDef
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
  refine ⟨fun k hk hNdK x hx => ?_, ?_⟩
  · have hMemEq : mem' x = sMid₁₃.mem x := hdr_outside_spl12 hv hLen (hNd ⟨5, by decide⟩)
      (hNd ⟨3, by decide⟩) hk hNdK hx hSpl hDataLen hOp12 hRes hDef hDstOr hSD hDD hSL hDL
      (by
        rw [hSD, u64_add_toNat_noWrap (by omega), hD5]
        omega)
      (by
        rcases hDstOr with hDstEq | hDstEq
        · rw [hDstEq, hSD, u64_add_toNat_noWrap (by omega), hD5]
          omega
        · rw [hDstEq, hDD, u64_add_toNat_noWrap (by omega), hD3]
          omega)
      (by
        rw [hSL, u64_add_toNat_noWrap (by
          rw [hC.2.1]
          omega), hC.2.1]
        omega)
      (by
        rcases hDstOr with hDstEq | hDstEq
        · rw [hDstEq, hSL, u64_add_toNat_noWrap (by
            rw [hC.2.1]
            omega), hC.2.1]
          omega
        · rw [hDstEq, hDL, u64_add_toNat_noWrap (by
            rw [hC.2.1]
            omega), hC.2.1]
          omega)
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
