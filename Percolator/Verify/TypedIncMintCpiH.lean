import Percolator.Verify.TypedIncMintCpiA

/-! # Compiled SPL Token `MintTo` (Op 7) Core Handler Elimination & Header Helpers -/

namespace Percolator.Verify.TypedIncMintCpiH

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs
open Percolator.Verify.TypedIncMintCpiA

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
        have hGe := UInt64.le_iff_toNat_le.mp (Nat.le_of_not_lt fun hl => h (UInt64.lt_iff_toNat_lt.mpr hl))
        rw [UInt64.toNat_add] at hGe
        have ha := a.toNat_lt
        have hb := b.toNat_lt
        exact Nat.lt_of_not_ge fun hBig => by
          have hMod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by omega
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
  cases ha1 : memEq32 mem a.keyPtr (memReadU64 mem (inv.metasPtr + 16)) with
  | true =>
    have hbEq : memEq32 mem a.keyPtr b.keyPtr = true :=
      memEq32_trans mem a.keyPtr _ b.keyPtr ha1 (memEq32_symm mem b.keyPtr _ hM1)
    cases ha2 : memEq32 mem a.keyPtr (memReadU64 mem (inv.metasPtr + 16 + 16)) with
    | true =>
      refine ⟨a, a, Or.inl rfl, Or.inl rfl, hbEq,
        memEq32_trans mem a.keyPtr _ c.keyPtr ha2 (memEq32_symm mem c.keyPtr _ hM2), ?_⟩
      simp
    | false =>
      cases hb2 : memEq32 mem b.keyPtr (memReadU64 mem (inv.metasPtr + 16 + 16)) with
      | true =>
        refine ⟨a, b, Or.inl rfl, Or.inr (Or.inl rfl), hbEq,
          memEq32_trans mem b.keyPtr _ c.keyPtr hb2 (memEq32_symm mem c.keyPtr _ hM2), ?_⟩
        simp
      | false =>
        refine ⟨a, c, Or.inl rfl, Or.inr (Or.inr rfl), hbEq, memEq32_self mem c.keyPtr, ?_⟩
        simp [hM2]
  | false =>
    cases ha2 : memEq32 mem a.keyPtr (memReadU64 mem (inv.metasPtr + 16 + 16)) with
    | true =>
      refine ⟨b, a, Or.inr rfl, Or.inl rfl, memEq32_self mem b.keyPtr,
        memEq32_trans mem a.keyPtr _ c.keyPtr ha2 (memEq32_symm mem c.keyPtr _ hM2), ?_⟩
      simp [hM1]
    | false =>
      cases hb2 : memEq32 mem b.keyPtr (memReadU64 mem (inv.metasPtr + 16 + 16)) with
      | true =>
        refine ⟨b, b, Or.inr rfl, Or.inr (Or.inl rfl), memEq32_self mem b.keyPtr,
          memEq32_trans mem b.keyPtr _ c.keyPtr hb2 (memEq32_symm mem c.keyPtr _ hM2), ?_⟩
        simp [hM1]
      | false =>
        refine ⟨b, c, Or.inr rfl, Or.inr (Or.inr rfl), memEq32_self mem b.keyPtr, memEq32_self mem c.keyPtr, ?_⟩
        simp [hM1, hM2]

theorem acc_hdr_ptrs {a : AccountView} (hNW : a.toNat + 88 < 2 ^ 64) :
    (AccountView.keyPtr a).toNat = a.toNat + 8 ∧
    (AccountView.ownerPtr a).toNat = a.toNat + 40 ∧
    (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := by
  have h8 : ABI.accKeyOffset.toNat = 8 := rfl
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  exact ⟨by rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), h8],
    by rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), h40],
    by rw [u64_add_toNat_noWrap (by omega), h80]⟩

theorem readPk_eq_of_mem_agree {s1 s2 : SvmState} {p : Ptr} (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (hAg : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → s1.mem x = s2.mem x) :
    readPubkey s1 p = readPubkey s2 p := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have a8 : (p + 8).toNat = p.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have a16 : (p + 16).toNat = p.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have a24 : (p + 24).toNat = p.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have hR : ∀ (q : Ptr), p.toNat ≤ q.toNat → q.toNat + 8 ≤ p.toNat + 32 →
      s1.readU64 q = s2.readU64 q := fun q hq1 hq2 =>
    readU64_eq_of_memEqRange (by omega) fun x hx => hAg x (by
      unfold inSpan at hx
      omega) (by
      unfold inSpan at hx
      omega)
  unfold readPubkey
  rw [hR p (Nat.le_refl _) (by omega), hR (p + 8) (by omega) (by omega),
    hR (p + 16) (by omega) (by omega), hR (p + 24) (by omega) (by omega)]

end Percolator.Verify.TypedIncMintCpiH

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncMintCpiH."
