import Percolator.Verify.TypedVaultQueueCpiLiqPost
import Percolator.Verify.TypedVaultQueueCpiTakeoverAuthHelpers
import LeanSVM.Verify.Hygiene

/-!
Data-length preservation across compiled `Core.dispatch` Op 12 (`handleLiquidate`) under
`cs.cpiHandler = defaultCpiHandler`: `sysInvokeSignedC_defaultSpl12_preserves` proves that
the internal SPL Token v1 `transferChecked` CPI (`dataLen = 10`, `op = 12`) preserves every
byte outside the transfer accounts' `lamportsPtr (8B)` and `dataPtr (dataLen B)`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiLiqLen

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedVaultQueueCpiLiqVm Percolator.Verify.TypedVaultQueueCpiLiqGeom
open Percolator.Verify.TypedVaultQueueCpiLiqPost
open Percolator.Verify.TypedVaultQueueCpiTakeoverAuthHelpers

private theorem resolveCpiMetaInfos_mem {mem : UInt64 → UInt8} {infos : List CpiAccountInfo}
    {metas : List CpiAccountMeta} {resolved : List CpiAccountInfo}
    (h : resolveCpiMetaInfos mem infos metas = some resolved) :
    ∀ info ∈ resolved, info ∈ infos := by
  induction metas generalizing resolved with
  | nil =>
    cases h
    intro _ hmem
    cases hmem
  | cons m ms ih =>
    unfold resolveCpiMetaInfos at h
    cases hFind : infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) with
    | none => simp [hFind] at h
    | some info =>
      simp only [hFind] at h
      cases hTail : resolveCpiMetaInfos mem infos ms with
      | none => simp [hTail] at h
      | some tl =>
        simp only [hTail] at h
        cases h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact List.mem_of_find?_eq_some hFind
        · exact ih hTail x hxtl

private theorem resolveDefaultCpiInfos_mem {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (h : resolveDefaultCpiInfos mem inv = some resolved) :
    ∀ info ∈ resolved, info ∈ inv.infos := by
  unfold resolveDefaultCpiInfos at h
  split at h
  · cases h
  · exact resolveCpiMetaInfos_mem h

private theorem defaultCpiHandler_spl12_preserves {mem mem' : UInt64 → UInt8}
    {inv : CpiInvocation} {x : Ptr}
    (hOk : defaultCpiHandler mem inv = (0, mem'))
    (hDl : inv.dataLen = 10) (hOp : mem inv.dataPtr = 12)
    (hOut : ∀ info ∈ inv.infos,
      (info.lamportsPtr.toNat + 8 ≤ 2 ^ 64 ∧ ¬ inSpan info.lamportsPtr 8 x) ∧
      (info.dataPtr.toNat + info.dataLen.toNat ≤ 2 ^ 64 ∧ ¬ inSpanNat info.dataPtr info.dataLen.toNat x)) :
    mem' x = mem x := by
  unfold defaultCpiHandler at hOk
  cases hRes : resolveDefaultCpiInfos mem inv with
  | none =>
    simp only [hRes] at hOk
    cases hOk
  | some resolved =>
    simp only [hRes] at hOk
    by_cases hSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
        memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true
    · simp only [hSys, hDl, ↓reduceIte, show ¬ ((10 : UInt64) < 4) from by decide,
        show (10 : UInt64) < 12 from by decide, show (10 : UInt64) < 36 from by decide] at hOk
      by_cases h2 : (memReadU32 mem inv.dataPtr == 2) = true
      · simp [h2] at hOk
      · by_cases h8 : (memReadU32 mem inv.dataPtr == 8) = true
        · simp [h2, h8] at hOk
        · by_cases h1 : (memReadU32 mem inv.dataPtr == 1) = true
          · simp [h2, h8, h1] at hOk
          · simp [h2, h8, h1] at hOk
    · by_cases hTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
          memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
          memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
          memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true
      · simp only [hSys, hTok, hDl, hOp, ↓reduceIte, show ¬ ((10 : UInt64) < 1) from by decide,
          show ((12 : UInt8) == 3) = false from by decide,
          show ((12 : UInt8) == 12) = true from rfl,
          show ¬ ((10 : UInt64) < 10) from by decide, Bool.false_eq_true] at hOk
        cases hInfos : resolved with
        | nil => simp [hInfos] at hOk
        | cons src r1 =>
          cases r1 with
          | nil => simp [hInfos] at hOk
          | cons mint r2 =>
            cases r2 with
            | nil => simp [hInfos] at hOk
            | cons dst r3 =>
              cases r3 with
              | nil => simp [hInfos] at hOk
              | cons auth r4 =>
                simp only [hInfos] at hOk
                by_cases hMint : (!memEq32 mem mint.ownerPtr inv.progKeyPtr ||
                    !(mint.dataLen == 82) || mem (mint.dataPtr + 45) != 1 ||
                    mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
                    !memEq32 mem src.dataPtr mint.keyPtr) = true
                · simp only [hMint, ↓reduceIte] at hOk
                  cases hOk
                · simp only [hMint] at hOk
                  by_cases hVa : (!(cpiCalleeIsWritable mem inv 0 src &&
                      cpiCalleeIsWritable mem inv 2 dst && cpiCalleeIsSigner mem inv 3 auth &&
                      memEq32 mem src.ownerPtr inv.progKeyPtr &&
                      memEq32 mem dst.ownerPtr inv.progKeyPtr &&
                      (src.dataLen == 165) && (dst.dataLen == 165) &&
                      (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
                      memEq32 mem src.dataPtr dst.dataPtr)) = true
                  · simp only [hVa, ↓reduceIte] at hOk
                    cases hOk
                  · simp only [hVa] at hOk
                    have hVA : (cpiCalleeIsWritable mem inv 0 src &&
                        cpiCalleeIsWritable mem inv 2 dst && cpiCalleeIsSigner mem inv 3 auth &&
                        memEq32 mem src.ownerPtr inv.progKeyPtr &&
                        memEq32 mem dst.ownerPtr inv.progKeyPtr &&
                        (src.dataLen == 165) && (dst.dataLen == 165) &&
                        (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
                        memEq32 mem src.dataPtr dst.dataPtr) = true := by
                      cases hB : (cpiCalleeIsWritable mem inv 0 src &&
                          cpiCalleeIsWritable mem inv 2 dst && cpiCalleeIsSigner mem inv 3 auth &&
                          memEq32 mem src.ownerPtr inv.progKeyPtr &&
                          memEq32 mem dst.ownerPtr inv.progKeyPtr &&
                          (src.dataLen == 165) && (dst.dataLen == 165) &&
                          (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
                          memEq32 mem src.dataPtr dst.dataPtr)
                      · exfalso
                        simp [hB] at hVa
                      · rfl
                    simp only [Bool.and_eq_true, beq_iff_eq] at hVA
                    have hSrc165 : src.dataLen = 165 := hVA.1.1.1.1.2
                    have hDst165 : dst.dataLen = 165 := hVA.1.1.1.2
                    by_cases hNat : ((memReadU32 mem (src.dataPtr + 109) != 0) !=
                        (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
                    · simp only [hNat, ↓reduceIte] at hOk
                      cases hOk
                    · simp only [hNat] at hOk
                      have hMemInfos := resolveDefaultCpiInfos_mem hRes
                      obtain ⟨⟨hSLNW, hSL⟩, ⟨hSDNW, hSD⟩⟩ :=
                        hOut src (hMemInfos src (by simp [hInfos]))
                      obtain ⟨⟨hDLNW, hDL⟩, ⟨hDDNW, hDD⟩⟩ :=
                        hOut dst (hMemInfos dst (by simp [hInfos]))
                      rw [hSrc165] at hSDNW hSD
                      rw [hDst165] at hDDNW hDD
                      have hSD165 : src.dataPtr.toNat + 165 ≤ 2 ^ 64 := hSDNW
                      have hDD165 : dst.dataPtr.toNat + 165 ≤ 2 ^ 64 := hDDNW
                      have hNotSpan (p : Ptr) (off len : Nat) (hLen : p.toNat + 165 ≤ 2 ^ 64)
                          (hPos : 0 < len) (hOff : off + len ≤ 165) (hNot : ¬ inSpanNat p 165 x) :
                          ¬ inSpan (p + UInt64.ofNat off) (UInt64.ofNat len) x := fun hIn => by
                        unfold inSpan at hIn
                        have hLt : len < 2 ^ 64 :=
                          Nat.lt_of_le_of_lt (by omega : len ≤ 165) (by decide)
                        rw [u64_add_ofNat_toNat_noWrap (by omega),
                          UInt64.toNat_ofNat_of_lt' hLt] at hIn
                        exact hNot ⟨by omega, by omega⟩
                      have hNW121 : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by
                        rw [u64_add_toNat_noWrap (by
                          have : (121 : UInt64).toNat = 121 := rfl
                          omega)]
                        have : (121 : UInt64).toNat = 121 := rfl
                        omega
                      have hNW72 : (src.dataPtr + 72).toNat + 4 ≤ 2 ^ 64 := by
                        rw [u64_add_toNat_noWrap (by
                          have : (72 : UInt64).toNat = 72 := rfl
                          omega)]
                        have : (72 : UInt64).toNat = 72 := rfl
                        omega
                      have hNW64s : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by
                        rw [u64_add_toNat_noWrap (by
                          have : (64 : UInt64).toNat = 64 := rfl
                          omega)]
                        have : (64 : UInt64).toNat = 64 := rfl
                        omega
                      have hNW64d : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by
                        rw [u64_add_toNat_noWrap (by
                          have : (64 : UInt64).toNat = 64 := rfl
                          omega)]
                        have : (64 : UInt64).toNat = 64 := rfl
                        omega
                      have hM0 : (if (memReadU32 mem (src.dataPtr + 72) == 1 &&
                          memEq32 mem (src.dataPtr + 76) auth.keyPtr &&
                          decide (memReadU64 mem (src.dataPtr + 121) ≥
                            memReadU64 mem (inv.dataPtr + 1))) = true then
                          let md := memWriteU64 mem (src.dataPtr + 121)
                            (memReadU64 mem (src.dataPtr + 121) - memReadU64 mem (inv.dataPtr + 1))
                          if (memReadU64 mem (src.dataPtr + 121) -
                              memReadU64 mem (inv.dataPtr + 1) == 0) = true then
                            memWriteU32 md (src.dataPtr + 72) 0 else md else mem) x = mem x := by
                        split
                        · split
                          · dsimp only
                            rw [memWriteU32_outside _ _ x _ hNW72
                                (hNotSpan _ 72 4 hSD165 (by decide) (by decide) hSD),
                              memWriteU64_outside _ _ x _ hNW121
                                (hNotSpan _ 121 8 hSD165 (by decide) (by decide) hSD)]
                          · dsimp only
                            rw [memWriteU64_outside _ _ x _ hNW121
                              (hNotSpan _ 121 8 hSD165 (by decide) (by decide) hSD)]
                        · rfl
                      by_cases hAuth : (!(if memReadU32 mem (src.dataPtr + 72) == 1 &&
                          memEq32 mem (src.dataPtr + 76) auth.keyPtr then
                          decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
                          else memEq32 mem (src.dataPtr + 32) auth.keyPtr)) = true
                      · simp only [hAuth, ↓reduceIte] at hOk
                        cases hOk
                      · simp only [hAuth] at hOk
                        by_cases hBal : memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)
                        · simp only [hBal, ↓reduceIte] at hOk
                          cases hOk
                        · simp only [hBal] at hOk
                          by_cases hSelf : memEq32 mem src.keyPtr dst.keyPtr = true
                          · simp only [hSelf, ↓reduceIte] at hOk
                            cases hOk
                            rfl
                          · simp only [hSelf, ↓reduceIte] at hOk
                            generalize hm0 : (if (memReadU32 mem (src.dataPtr + 72) == 1 &&
                                memEq32 mem (src.dataPtr + 76) auth.keyPtr &&
                                decide (memReadU64 mem (src.dataPtr + 121) ≥
                                  memReadU64 mem (inv.dataPtr + 1))) = true then
                                let md := memWriteU64 mem (src.dataPtr + 121)
                                  (memReadU64 mem (src.dataPtr + 121) - memReadU64 mem (inv.dataPtr + 1))
                                if (memReadU64 mem (src.dataPtr + 121) -
                                    memReadU64 mem (inv.dataPtr + 1) == 0) = true then
                                  memWriteU32 md (src.dataPtr + 72) 0 else md else mem) = m0 at hOk hM0
                            split at hOk
                            · cases hOk
                            · split at hOk
                              · cases hOk
                              · split at hOk
                                · split at hOk
                                  · cases hOk
                                  · cases hOk
                                    rw [memWriteU64_outside _ _ x _ hDLNW hDL,
                                      memWriteU64_outside _ _ x _ hSLNW hSL,
                                      memWriteU64_outside _ _ x _ hNW64d
                                        (hNotSpan _ 64 8 hDD165 (by decide) (by decide) hDD),
                                      memWriteU64_outside _ _ x _ hNW64s
                                        (hNotSpan _ 64 8 hSD165 (by decide) (by decide) hSD)]
                                    exact hM0
                                · cases hOk
                                  rw [memWriteU64_outside _ _ x _ hNW64d
                                      (hNotSpan _ 64 8 hDD165 (by decide) (by decide) hDD),
                                    memWriteU64_outside _ _ x _ hNW64s
                                      (hNotSpan _ 64 8 hSD165 (by decide) (by decide) hSD)]
                                  exact hM0
      · simp [hSys, hTok] at hOk

/-- Under `cs.cpiHandler = defaultCpiHandler`, `sysInvokeSignedC` with `dataLen = 10` and `op = 12`
preserves any byte `x` outside every `info`'s `lamportsPtr (8B)` and `dataPtr (dataLen B)`. -/
theorem sysInvokeSignedC_defaultSpl12_preserves {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {s t : SvmState} {x : Ptr}
    (hDef : s.cpiHandler = defaultCpiHandler)
    (hCall : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t)
    (hDl : (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).dataLen = 10)
    (hOp : s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).dataPtr = 12)
    (hOut : ∀ info ∈ (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).infos,
      (info.lamportsPtr.toNat + 8 ≤ 2 ^ 64 ∧ ¬ inSpan info.lamportsPtr 8 x) ∧
      (info.dataPtr.toNat + info.dataLen.toNat ≤ 2 ^ 64 ∧ ¬ inSpanNat info.dataPtr info.dataLen.toNat x)) :
    t.mem x = s.mem x := by
  obtain ⟨_, hRc0, _, hWb⟩ := sysInvokeSignedC_ok0 hCall
  let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
  have hPair : defaultCpiHandler s.mem inv = (0, (s.cpiHandler s.mem inv).2) := by
    rw [← hDef]
    exact Prod.ext hRc0 rfl
  have hEq := defaultCpiHandler_spl12_preserves hPair hDl hOp hOut
  rw [hWb x]
  change (if cpiAddrWritable s.mem (s.cpiHandler s.mem inv).2 inv x (cpiModeOf s inv) then
    (s.cpiHandler s.mem inv).2 x else s.mem x) = s.mem x
  rw [hEq]
  split
  · rfl
  · rfl

#print axioms sysInvokeSignedC_defaultSpl12_preserves

end Percolator.Verify.TypedVaultQueueCpiLiqLen

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiLiqLen."
