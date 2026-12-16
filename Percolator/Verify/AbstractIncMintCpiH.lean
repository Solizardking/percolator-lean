import Percolator.Verify.AbstractIncMintCpiA
/-! # Compiled SPL Token `MintTo` (Op 7) Core Handler Elimination & Header Helpers -/
namespace Percolator.Verify.AbstractIncMintCpiH
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs
/-- Exact 16-byte write footprint of SPL Token v1 `MintTo` (`mint.supply` + `dest.amount`). -/
def SplMintToFootprint (mint dest : AccountView) (x : UInt64) : Prop :=
  inSpan (AccountView.dataPtr mint + 36) 8 x ∨ inSpan (AccountView.dataPtr dest + 64) 8 x
theorem defaultCpi_mintTo_elim {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {iMint iDst iAuth : CpiAccountInfo} {amt : UInt64} {proposedMem : UInt64 → UInt8}
    (hSpl : isSplTokenV1Inv mem inv) (hLen : inv.dataLen = 9) (hOp : mem inv.dataPtr = 7)
    (hAmt : memReadU64 mem (inv.dataPtr + 1) = amt)
    (hResolved : resolveDefaultCpiInfos mem inv = some [iMint, iDst, iAuth])
    (hOk : defaultCpiHandler mem inv = (0, proposedMem)) :
    cpiCalleeIsWritable mem inv 0 iMint = true ∧ cpiCalleeIsWritable mem inv 1 iDst = true ∧
    cpiCalleeIsSigner mem inv 2 iAuth = true ∧ memEq32 mem iMint.ownerPtr inv.progKeyPtr = true ∧
    memEq32 mem iDst.ownerPtr inv.progKeyPtr = true ∧ iMint.dataLen = 82 ∧ iDst.dataLen = 165 ∧
    mem (iMint.dataPtr + 45) = 1 ∧ memReadU32 mem iMint.dataPtr = 1 ∧
    memEq32 mem (iMint.dataPtr + 4) iAuth.keyPtr = true ∧
    mem (iDst.dataPtr + 108) = 1 ∧ memEq32 mem iDst.dataPtr iMint.keyPtr = true ∧
    (memReadU64 mem (iMint.dataPtr + 36)).toNat + amt.toNat < 2 ^ 64 ∧
    (memReadU64 mem (iDst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    proposedMem = memWriteU64
      (memWriteU64 mem (iMint.dataPtr + 36) (memReadU64 mem (iMint.dataPtr + 36) + amt))
      (iDst.dataPtr + 64) (memReadU64 mem (iDst.dataPtr + 64) + amt) := by
  rcases hSpl with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]
    decide
  have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]
    decide
  unfold defaultCpiHandler at hOk
  simp only [hResolved, hNotSys, hIsTok, Bool.false_eq_true, ↓reduceIte, hLen,
    show ¬ ((9 : UInt64) < 1) by decide, hOp,
    show ((7 : UInt8) == 3) = false by decide, show ((7 : UInt8) == 12) = false by decide,
    show ((7 : UInt8) == 7) = true by decide, show ¬ ((9 : UInt64) < 9) by decide, hAmt] at hOk
  split at hOk
  · cases hOk
  · rename_i hChk
    split at hOk
    · cases hOk
    · rename_i hOv
      cases hOk
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false, bne_iff_ne, ne_eq,
        not_or, Decidable.not_not, decide_eq_true_eq, beq_iff_eq] at hChk hOv
      rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hW0, hW1⟩, hS2⟩, hOm⟩, hOd⟩, hSm⟩, hSd⟩, hMi⟩, hMa⟩, hAu⟩, hDi⟩, hDm⟩
      have hNoOv : ∀ a b : UInt64, ¬ a + b < a → a.toNat + b.toNat < 2 ^ 64 := fun a b h => by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at h
        have ha := a.toNat_lt
        have hb := b.toNat_lt
        omega
      exact ⟨hW0, hW1, hS2, hOm, hOd, hSm, hSd, hMi, hMa, hAu, hDi, hDm,
        hNoOv _ _ hOv.1, hNoOv _ _ hOv.2, rfl⟩
theorem cpiSignedBySeeds_congr_keyPtr (mem : UInt64 → UInt8) (progId : List UInt8)
    (k1 k2 seedsPtr seedsLen : UInt64) (hEq : memEq32 mem k1 k2 = true) :
    cpiSignedBySeeds mem progId k1 seedsPtr seedsLen =
      cpiSignedBySeeds mem progId k2 seedsPtr seedsLen := by
  have hBytes : memReadBytes mem k1 32 = memReadBytes mem k2 32 := by
    have hPub : readPubkey { SvmState.empty with mem := mem } k1 =
        readPubkey { SvmState.empty with mem := mem } k2 :=
      (memEq32_iff_readPubkey { SvmState.empty with mem := mem } k1 k2).mp hEq
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem]
    exact congrArg pubkeyToBytes hPub
  unfold cpiSignedBySeeds
  split
  · rfl
  · generalize seedsLen.toNat = n
    generalize seedsPtr = p
    induction n generalizing p with
    | zero => rfl
    | succ k ih =>
      unfold cpiSignedBySeedsLoop
      simp only [hBytes, ih]
theorem resolveDefaultCpiInfos_metas3_any (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (a b c : CpiAccountInfo)
    (hInfos : inv.infos = [a, b, c]) (hMLen : inv.metasLen = 3) (hMPtr : inv.metasPtr ≠ 0)
    (hM0 : memEq32 mem a.keyPtr (memReadU64 mem inv.metasPtr) = true)
    (hM1 : memEq32 mem b.keyPtr (memReadU64 mem (inv.metasPtr + 16)) = true)
    (hM2 : memEq32 mem c.keyPtr (memReadU64 mem (inv.metasPtr + 16 + 16)) = true) :
    ∃ b' c', (b' = a ∨ b' = b) ∧ (c' = a ∨ c' = b ∨ c' = c) ∧
      memEq32 mem b'.keyPtr b.keyPtr = true ∧
      memEq32 mem c'.keyPtr c.keyPtr = true ∧
      resolveDefaultCpiInfos mem inv = some [a, b', c'] := by
  unfold resolveDefaultCpiInfos
  have hCond : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
    simp [hMLen, hMPtr]
  have h3 : (3 : UInt64).toNat = 3 := rfl
  rw [hCond, hMLen, h3, hInfos]
  simp only [Bool.false_eq_true, ↓reduceIte, decodeCpiMetas, resolveCpiMetaInfos, List.find?_cons, hM0]
  have hS := memEq32_self mem
  have hT := fun p q r h1 h2 => memEq32_trans mem p q r h1 (memEq32_symm mem r q h2)
  generalize memEq32 mem = E at *
  generalize memReadU64 mem (inv.metasPtr + 16) = m1 at *
  generalize memReadU64 mem (inv.metasPtr + 16 + 16) = m2 at *
  refine ⟨bif E a.keyPtr m1 then a else b, bif E a.keyPtr m2 then a else bif E b.keyPtr m2 then b else c,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals cases ha1 : E a.keyPtr m1
  all_goals cases ha2 : E a.keyPtr m2
  all_goals cases hb2 : E b.keyPtr m2
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact hS _
    | exact hT _ _ _ ha1 hM1
    | exact hT _ _ _ ha2 hM2
    | exact hT _ _ _ hb2 hM2
    | simp [hM1, hM2]
theorem readPk_eq_of_mem_agree {s1 s2 : SvmState} {p : Ptr} (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (hAg : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → s1.mem x = s2.mem x) :
    readPubkey s1 p = readPubkey s2 p :=
  readPubkey_eq_of_memEqRange hNW fun x hx => hAg x hx.1 hx.2
end Percolator.Verify.AbstractIncMintCpiH
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncMintCpiH."
