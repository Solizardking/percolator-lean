import Percolator.Verify.TypedIncClaimFrame
import Percolator.Verify.TypedIncClaimMintWire
import Percolator.Verify.TypedIncentivesSpecs

/-!
# Helpers for Backward CPI Framing and Config Frozen-Field Lifting

Provides `cfgFrozen_of_frozen`, `defaultCpiHandler_splMintTo_back`, `slot_dataSub_misses_body_or_hdr`,
and stack-staging elimination for `mintToBody` under `defaultCpiHandler`.
-/

namespace Percolator.Verify.TypedIncClaimCpiBackAux

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedIncClaimMintWire

theorem defaultCpiHandler_splMintTo_back
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (mint dst auth : CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen ≥ 9)
    (hOp : mem inv.dataPtr = 7)
    (hInfos : inv.infos = [mint, dst, auth])
    (hMLen : inv.metasLen = 3) (hMPtr : inv.metasPtr ≠ 0)
    (hM0 : memReadU64 mem inv.metasPtr = mint.keyPtr)
    (hM1 : memReadU64 mem (inv.metasPtr + 16) = dst.keyPtr)
    (hM2 : memReadU64 mem (inv.metasPtr + 16 + 16) = auth.keyPtr)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    memEq32 mem mint.ownerPtr inv.progKeyPtr = true ∧
    memEq32 mem dst.ownerPtr inv.progKeyPtr = true ∧
    mint.dataLen = 82 ∧ dst.dataLen = 165 ∧
    ((mint.dataPtr + 36).toNat + 8 ≤ 2 ^ 64 → (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 →
      ∀ x, ¬ inSpan (mint.dataPtr + 36) 8 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
        mem' x = mem x) := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]
    decide
  have hSpl : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]
    decide
  have hLen1 : ¬ (inv.dataLen < 1) := by
    intro hlt
    have h1 := UInt64.lt_iff_toNat_lt.mp hlt
    have h2 := UInt64.le_iff_toNat_le.mp hLen
    have : (1 : UInt64).toNat = 1 := rfl
    have : (9 : UInt64).toNat = 9 := rfl
    omega
  have hLen9 : ¬ (inv.dataLen < 9) := by
    intro hlt
    have h1 := UInt64.lt_iff_toNat_lt.mp hlt
    have h2 := UInt64.le_iff_toNat_le.mp hLen
    omega
  have hRes : ∃ d' a', (d' = mint ∨ d' = dst) ∧
      resolveDefaultCpiInfos mem inv = some [mint, d', a'] := by
    unfold resolveDefaultCpiInfos
    have hCond : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
      simp [hMLen, hMPtr]
    rw [hCond, hMLen, hInfos]
    simp only [Bool.false_eq_true, ↓reduceIte, show (3 : UInt64).toNat = 3 from rfl,
      decodeCpiMetas, hM0, hM1, hM2, resolveCpiMetaInfos, List.find?, memEq32_self]
    cases h1 : memEq32 mem mint.keyPtr dst.keyPtr
    all_goals cases h2 : memEq32 mem mint.keyPtr auth.keyPtr
    all_goals cases h3 : memEq32 mem dst.keyPtr auth.keyPtr
    all_goals simp
  obtain ⟨d', a', hd', hResolved⟩ := hRes
  unfold defaultCpiHandler at hOk
  simp only [hResolved, hNotSys, hSpl, hLen1, hLen9, hOp, Bool.false_eq_true, ↓reduceIte,
    show ((7 : UInt8) == 3) = false by decide,
    show ((7 : UInt8) == 12) = false by decide,
    show ((7 : UInt8) == 7) = true by decide] at hOk
  split at hOk
  · cases hOk
  · rename_i hPre
    split at hOk
    · cases hOk
    · cases hOk
      simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at hPre
      rcases hPre with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hOwnM⟩, hOwnD⟩, hLenM⟩, hLenD⟩, -⟩, -⟩, -⟩, -⟩, -⟩
      have hBoolT : ∀ b : Bool, ¬ b = false → b = true := fun b hb => by
        cases b
        · exact (hb rfl).elim
        · rfl
      have hM82 : mint.dataLen = 82 := beq_iff_eq.mp (hBoolT _ hLenM)
      have hD165 : d'.dataLen = 165 := beq_iff_eq.mp (hBoolT _ hLenD)
      rcases hd' with hEq | hEq
      · rw [hEq, hM82] at hD165
        cases hD165
      · rw [hEq] at hOwnD hD165
        refine ⟨hBoolT _ hOwnM, hBoolT _ hOwnD, hM82, hD165, fun hMW hDW x hxM hxD => ?_⟩
        rw [hEq, memWriteU64_outside _ (dst.dataPtr + 64) x _ hDW hxD,
          memWriteU64_outside mem (mint.dataPtr + 36) x _ hMW hxM]

theorem isSplTokenV1Inv_of_key {s : SvmState} {p : Ptr}
    (hKey : readPubkey s p = splTokenProgId) :
    memReadU64 s.mem p = 0x93a165d7e1f6dd06 ∧
    memReadU64 s.mem (p + 8) = 0xac79ebce46e1cbd9 ∧
    memReadU64 s.mem (p + 16) = 0x91375b5fed85b41c ∧
    memReadU64 s.mem (p + 24) = 0xa900ff7e85f58c3a := by
  have h0 : s.readU64 p = 0x93a165d7e1f6dd06 := congrArg Pubkey.w0 hKey
  have h1 : s.readU64 (p + 8) = 0xac79ebce46e1cbd9 := congrArg Pubkey.w1 hKey
  have h2 : s.readU64 (p + 16) = 0x91375b5fed85b41c := congrArg Pubkey.w2 hKey
  have h3 : s.readU64 (p + 24) = 0xa900ff7e85f58c3a := congrArg Pubkey.w3 hKey
  rw [memReadU64_eq_readU64, memReadU64_eq_readU64, memReadU64_eq_readU64, memReadU64_eq_readU64]
  exact ⟨h0, h1, h2, h3⟩

theorem pubkey_eq_of_memEq32 {s : SvmState} {p q : Ptr}
    (h : memEq32 s.mem p q = true) : readPubkey s p = readPubkey s q := by
  unfold memEq32 at h
  simp only [Bool.and_eq_true, beq_iff_eq, memReadU64_eq_readU64] at h
  unfold readPubkey
  rw [h.1.1.1, h.1.1.2, h.1.2, h.2]

theorem rdAccountInfo_after {sA sI sFin : SvmState} {base : Ptr} {acc : AccountView}
    (hBase : base.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hW : CPI.writeAccountInfo base acc sA = .ok () sI)
    (hEq : ∀ x, inSpanNat base 51 x → sFin.mem x = sI.mem x) :
    memReadU64 sFin.mem (base + 16) = sA.readU64 (acc + ABI.accDataLenOffset) ∧
    memReadU64 sFin.mem (base + 24) = AccountView.dataPtr acc ∧
    memReadU64 sFin.mem (base + 32) = AccountView.ownerPtr acc := by
  have hSt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSp := writeAccountInfo_ok_spec base acc sA sI (by omega) hW
  have hU : ∀ c : UInt64, c.toNat ≤ 32 → sFin.readU64 (base + c) = sI.readU64 (base + c) := by
    intro c hc
    have hAdd : (base + c).toNat = base.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x ⟨hx1, hx2⟩ => hEq x ⟨by omega, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [memReadU64_eq_readU64, hU 16 (by decide), hSp.2.2.2.2.2.2.1]
  · rw [memReadU64_eq_readU64, hU 24 (by decide), hSp.2.2.2.2.2.2.2.1]
  · rw [memReadU64_eq_readU64, hU 32 (by decide), hSp.2.2.2.2.2.2.2.2.1]

theorem mintPda3Buffer_back_elim {α : Type} {mint dst auth : AccountView} {tag : UInt32}
    {seed : Ptr} {bump : UInt8} {k : Ptr → Ptr → SolanaM α} {s s2 : SvmState} {r : α}
    (hSpLo : 96 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : mintPda3Buffer mint dst auth tag seed bump k s = .ok r s2) :
    ∃ st : SvmState,
      k (s.stackSp - 96) (s.stackSp - 96 + 80) st = .ok r s2 ∧
      st.stackSp = s.stackSp - 96 ∧ st.cpiHandler = s.cpiHandler ∧
      st.readU64 (s.stackSp - 96 + 0) = mint ∧ st.readU64 (s.stackSp - 96 + 8) = dst ∧
      (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → st.mem x = s.mem x) := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSpLt := s.stackSp.toNat_lt
  unfold mintPda3Buffer at hRun
  svm_symexec hRun
  have hSpEq : sbuf = s.stackSp - 96 := hsbuf
  have hSub96 : sbuf.toNat = s.stackSp.toNat - 96 := by
    have h96 : (96 : UInt64).toNat = 96 := rfl
    rw [hSpEq, u64_sub_toNat_noWrap (by omega), h96]
  have hWMiss : ∀ (p : Ptr) (n : Nat) (x : Ptr),
      p.toNat + n ≤ STACK_MEM_HI.toNat → ACC_MEM_LO.toNat ≤ x.toNat → ¬ SymExec.WSpan p n x := by
    intro p n x hpn hx hW
    unfold SymExec.WSpan at hW
    have hxlt := x.toNat_lt
    have h1 : x.toNat + (2 ^ 64 - p.toNat) = 2 ^ 64 + (x.toNat - p.toNat) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hW
    omega
  have hWOff : ∀ (c : UInt64) (n : Nat) (x : Ptr),
      c.toNat + n ≤ 96 → ACC_MEM_LO.toNat ≤ x.toNat → ¬ SymExec.WSpan (sbuf + c) n x := by
    intro c n x hcn hx hW
    have hAdd : (sbuf + c).toNat = sbuf.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    exact hWMiss (sbuf + c) n x (by omega) hx hW
  have hMem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → s₁₄.mem x = s.mem x := fun x hx => by
    refine hframe.mem x fun hBad => ?_
    simp only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] at hBad
    rcases hBad with low | ((((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w)
    · omega
    · exact hWMiss sbuf 8 x (by omega) hx w
    all_goals exact hWOff _ _ x (by decide) hx w
  refine ⟨s₁₄, hSpEq ▸ hRun, ?_, ?_, ?_, ?_, hMem⟩
  · rw [hs₁₄, hs₁₃, hs₁₂, hs₁₁, hs₁₀, hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁, hSpEq]
    rfl
  · rw [hs₁₄, hs₁₃, hs₁₂, hs₁₁, hs₁₀, hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  · rw [← hSpEq]
    svm_frame_close
  · rw [← hSpEq]
    svm_frame_close

theorem mintToBody_stage_elim {tokProg mint dst auth : AccountView} {s1 s2 : SvmState}
    {amt : UInt64} {tag : UInt32} {seed : Ptr} {bump : UInt8}
    (hHand : s1.cpiHandler = defaultCpiHandler)
    (hSpLo : 368 ≤ s1.stackSp.toNat) (hSpHi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : CPI.tokenMintToSigned tokProg mint dst auth amt tag seed bump s1 = .ok () s2) :
    ∃ (buf : Ptr) (sPrep : SvmState) (rc : UInt64),
      buf.toNat + 272 ≤ STACK_MEM_HI.toNat ∧ sPrep.cpiHandler = defaultCpiHandler ∧
      sysInvokeSignedC buf (buf + 88) 3 (s1.stackSp - 96 + 80) 1 sPrep = .ok rc s2 ∧
      (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s1.mem x) ∧
      memReadU64 sPrep.mem buf = AccountView.keyPtr tokProg ∧
      memReadU64 sPrep.mem (buf + 24) = buf + 256 ∧ memReadU64 sPrep.mem (buf + 32) = 9 ∧
      sPrep.mem (buf + 256) = 7 ∧
      memReadU64 sPrep.mem (buf + 88 + 24) = AccountView.dataPtr mint ∧
      memReadU64 sPrep.mem (buf + 88 + 32) = AccountView.ownerPtr mint ∧
      memReadU64 sPrep.mem (buf + 88 + 56 + 24) = AccountView.dataPtr dst ∧
      memReadU64 sPrep.mem (buf + 88 + 56 + 32) = AccountView.ownerPtr dst ∧
      memReadU64 sPrep.mem (buf + 8) = buf + 40 ∧
      memReadU64 sPrep.mem (buf + 16) = 3 ∧
      memReadU64 sPrep.mem (buf + 40) = memReadU64 sPrep.mem (buf + 88) ∧
      memReadU64 sPrep.mem (buf + 40 + 16) = memReadU64 sPrep.mem (buf + 88 + 56) ∧
      memReadU64 sPrep.mem (buf + 40 + 16 + 16) = memReadU64 sPrep.mem (buf + 88 + 56 + 56) := by
  rw [tokenMintToSigned_eq_body] at hRun
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨s, hBody, hSpSt, hHandSt, hM0, hD0, hStMem⟩ :=
    mintPda3Buffer_back_elim (by omega) hSpHi hRun
  have hSub96 : (s1.stackSp - 96).toNat = s1.stackSp.toNat - 96 := by
    have h96 : (96 : UInt64).toNat = 96 := rfl
    rw [u64_sub_toNat_noWrap (by omega), h96]
  have hSp272 : 272 ≤ s.stackSp.toNat := by
    rw [hSpSt]
    omega
  simp only [mintToBody, mintToBuffer, writeMetasList, writeInfosList, bind_assoc, pure_bind] at hBody
  svm_symexec hBody
  rw [hSpSt] at halloc
  have hBufHi : buf.toNat + 272 ≤ STACK_MEM_HI.toNat := by omega
  have hAddB : ∀ c : UInt64, c.toNat ≤ 272 → (buf + c).toNat = buf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have hB40 : (buf + 40).toNat = buf.toNat + 40 := hAddB 40 (by decide)
  have hB56 : (buf + 40 + 16).toNat = buf.toNat + 56 := by
    rw [u64_add_assoc]
    exact hAddB 56 (by decide)
  have hB72 : (buf + 40 + 16 + 16).toNat = buf.toNat + 72 := by
    rw [u64_add_assoc, u64_add_assoc]
    exact hAddB 72 (by decide)
  have hB88 : (buf + 88).toNat = buf.toNat + 88 := hAddB 88 (by decide)
  have hB144 : (buf + 88 + 56).toNat = buf.toNat + 144 := by
    rw [u64_add_assoc]
    exact hAddB 144 (by decide)
  have hB200 : (buf + 88 + 56 + 56).toNat = buf.toNat + 200 := by
    rw [u64_add_assoc, u64_add_assoc]
    exact hAddB 200 (by decide)
  have hB256 : (buf + 256).toNat = buf.toNat + 256 := hAddB 256 (by decide)
  have hB257 : (buf + 256 + 1).toNat = buf.toNat + 257 := by
    rw [u64_add_assoc]
    exact hAddB 257 (by decide)
  have hIx := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hwriteInstruction
  have hAi0 := writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo
  have hAi1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_1
  have hAi2 := writeAccountInfo_ok_spec _ _ _ _ (by omega) hwriteAccountInfo_2
  have hMt0 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hwriteMeta
  have hMt1 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hwriteMeta_1
  have hMt2 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hwriteMeta_2
  have hO : ∀ (p : Ptr) (n : Nat) (x : Ptr), p.toNat + n ≤ x.toNat → ¬ inSpanNat p n x :=
    fun p n x hpn hin => by
      unfold inSpanNat at hin
      omega
  have hChain : ∀ x : Ptr, buf.toNat + 256 ≤ x.toNat → s₁₀.mem x = s₃.mem x := fun x hx =>
    (hIx.2.2.2.2.2.2.2.2.2 x (hO _ 40 x (by omega))).trans
    ((hAi2.2.2.2.2.2.2.2.2.2.2.2 x (hO _ 51 x (by omega))).trans
    ((hAi1.2.2.2.2.2.2.2.2.2.2.2 x (hO _ 51 x (by omega))).trans
    ((hAi0.2.2.2.2.2.2.2.2.2.2.2 x (hO _ 51 x (by omega))).trans
    ((hMt2.2.2.2.2.2.2.2 x (hO _ 10 x (by omega))).trans
    ((hMt1.2.2.2.2.2.2.2 x (hO _ 10 x (by omega))).trans
     (hMt0.2.2.2.2.2.2.2 x (hO _ 10 x (by omega))))))))
  have hD : ∀ (p q : Ptr) (m n : Nat) (x : Ptr),
      (p.toNat + m ≤ q.toNat ∨ q.toNat + n ≤ p.toNat) → inSpanNat q n x → ¬ inSpanNat p m x :=
    fun _ _ _ _ _ h hq hp => by
      unfold inSpanNat at hq hp
      omega
  have hI0 := rdAccountInfo_after (sFin := s₁₀) (by omega) hwriteAccountInfo fun x hx =>
    (hIx.2.2.2.2.2.2.2.2.2 x (hD _ _ 40 51 x (Or.inl (by omega)) hx)).trans
    ((hAi2.2.2.2.2.2.2.2.2.2.2.2 x (hD _ _ 51 51 x (Or.inr (by omega)) hx)).trans
     (hAi1.2.2.2.2.2.2.2.2.2.2.2 x (hD _ _ 51 51 x (Or.inr (by omega)) hx)))
  have hI1 := rdAccountInfo_after (sFin := s₁₀) (by omega) hwriteAccountInfo_1 fun x hx =>
    (hIx.2.2.2.2.2.2.2.2.2 x (hD _ _ 40 51 x (Or.inl (by omega)) hx)).trans
     (hAi2.2.2.2.2.2.2.2.2.2.2.2 x (hD _ _ 51 51 x (Or.inr (by omega)) hx))
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hRdKey : ∀ (p : Ptr) (sW : SvmState), p.toNat + 8 ≤ STACK_MEM_HI.toNat →
      (∀ x, inSpanNat p 8 x → s₁₀.mem x = sW.mem x) →
      memReadU64 s₁₀.mem p = sW.readU64 p := fun p sW hp hEq =>
    (memReadU64_eq_readU64 ..).trans (readU64_eq_of_memEqRange (by omega) fun x ⟨h1, h2⟩ => hEq x ⟨h1, h2⟩)
  have hM0K : memReadU64 s₁₀.mem (buf + 40) = s₄.readU64 (buf + 40) :=
    hRdKey _ _ (by omega) fun x hx =>
      (hIx.2.2.2.2.2.2.2.2.2 x (hD _ _ 40 8 x (Or.inl (by omega)) hx)).trans
      ((hAi2.2.2.2.2.2.2.2.2.2.2.2 x (hD _ _ 51 8 x (Or.inr (by omega)) hx)).trans
      ((hAi1.2.2.2.2.2.2.2.2.2.2.2 x (hD _ _ 51 8 x (Or.inr (by omega)) hx)).trans
      ((hAi0.2.2.2.2.2.2.2.2.2.2.2 x (hD _ _ 51 8 x (Or.inr (by omega)) hx)).trans
      ((hMt2.2.2.2.2.2.2.2 x (hD _ _ 10 8 x (Or.inr (by omega)) hx)).trans
       (hMt1.2.2.2.2.2.2.2 x (hD _ _ 10 8 x (Or.inr (by omega)) hx))))))
  have hM1K : memReadU64 s₁₀.mem (buf + 40 + 16) = s₅.readU64 (buf + 40 + 16) :=
    hRdKey _ _ (by omega) fun x hx =>
      (hIx.2.2.2.2.2.2.2.2.2 x (hD _ _ 40 8 x (Or.inl (by omega)) hx)).trans
      ((hAi2.2.2.2.2.2.2.2.2.2.2.2 x (hD _ _ 51 8 x (Or.inr (by omega)) hx)).trans
      ((hAi1.2.2.2.2.2.2.2.2.2.2.2 x (hD _ _ 51 8 x (Or.inr (by omega)) hx)).trans
      ((hAi0.2.2.2.2.2.2.2.2.2.2.2 x (hD _ _ 51 8 x (Or.inr (by omega)) hx)).trans
       (hMt2.2.2.2.2.2.2.2 x (hD _ _ 10 8 x (Or.inr (by omega)) hx)))))
  have hM2K : memReadU64 s₁₀.mem (buf + 40 + 16 + 16) = s₆.readU64 (buf + 40 + 16 + 16) :=
    hRdKey _ _ (by omega) fun x hx =>
      (hIx.2.2.2.2.2.2.2.2.2 x (hD _ _ 40 8 x (Or.inl (by omega)) hx)).trans
      ((hAi2.2.2.2.2.2.2.2.2.2.2.2 x (hD _ _ 51 8 x (Or.inr (by omega)) hx)).trans
      ((hAi1.2.2.2.2.2.2.2.2.2.2.2 x (hD _ _ 51 8 x (Or.inr (by omega)) hx)).trans
       (hAi0.2.2.2.2.2.2.2.2.2.2.2 x (hD _ _ 51 8 x (Or.inr (by omega)) hx))))
  have hA0K : memReadU64 s₁₀.mem (buf + 88) = s₇.readU64 (buf + 88) :=
    hRdKey _ _ (by omega) fun x hx =>
      (hIx.2.2.2.2.2.2.2.2.2 x (hD _ _ 40 8 x (Or.inl (by omega)) hx)).trans
      ((hAi2.2.2.2.2.2.2.2.2.2.2.2 x (hD _ _ 51 8 x (Or.inr (by omega)) hx)).trans
       (hAi1.2.2.2.2.2.2.2.2.2.2.2 x (hD _ _ 51 8 x (Or.inr (by omega)) hx)))
  have hA1K : memReadU64 s₁₀.mem (buf + 88 + 56) = s₈.readU64 (buf + 88 + 56) :=
    hRdKey _ _ (by omega) fun x hx =>
      (hIx.2.2.2.2.2.2.2.2.2 x (hD _ _ 40 8 x (Or.inl (by omega)) hx)).trans
       (hAi2.2.2.2.2.2.2.2.2.2.2.2 x (hD _ _ 51 8 x (Or.inr (by omega)) hx))
  have hA2K : memReadU64 s₁₀.mem (buf + 88 + 56 + 56) = s₉.readU64 (buf + 88 + 56 + 56) :=
    hRdKey _ _ (by omega) fun x hx =>
      hIx.2.2.2.2.2.2.2.2.2 x (hD _ _ 40 8 x (Or.inl (by omega)) hx)
  refine ⟨buf, s₁₀, rc, hBufHi, ?_, hcpi, ?_,
    (memReadU64_eq_readU64 ..).trans hIx.2.2.2.2.1,
    (memReadU64_eq_readU64 ..).trans hIx.2.2.2.2.2.2.2.1,
    (memReadU64_eq_readU64 ..).trans hIx.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_,
    (memReadU64_eq_readU64 ..).trans hIx.2.2.2.2.2.1,
    (memReadU64_eq_readU64 ..).trans hIx.2.2.2.2.2.2.1,
    hM0K.trans (hMt0.2.2.2.2.1.trans (hAi0.2.2.2.2.1.symm.trans hA0K.symm)),
    hM1K.trans (hMt1.2.2.2.2.1.trans (hAi1.2.2.2.2.1.symm.trans hA1K.symm)),
    hM2K.trans (hMt2.2.2.2.2.1.trans (hAi2.2.2.2.2.1.symm.trans hA2K.symm))⟩
  · rw [hIx.2.1, hAi2.2.1, hAi1.2.1, hAi0.2.1, hMt2.2.1, hMt1.2.1, hMt0.2.1, hs₃, hs₂, hs₁]
    exact hHandSt.trans hHand
  · intro x hx
    refine (hChain x (by omega)).trans ?_
    rw [hs₃, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by
          unfold inSpan at hin
          omega),
      hs₂, mem_writeU8_outside _ _ _ _ (fun hin => by
          unfold inSpan at hin
          rw [u64_add_0] at hin
          omega), hs₁]
    exact hStMem x (by omega)
  · refine (hChain (buf + 256) (by omega)).trans ?_
    rw [hs₃, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by
          unfold inSpan at hin
          omega),
      hs₂, u64_add_0]
    simp [SvmState.writeU8]
  · rw [hI0.2.1, hM0]
  · rw [hI0.2.2, hM0]
  · rw [hI1.2.1, hD0]
  · rw [hI1.2.2, hD0]

end Percolator.Verify.TypedIncClaimCpiBackAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimCpiBackAux."
