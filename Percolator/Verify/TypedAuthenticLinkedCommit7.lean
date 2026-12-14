import Percolator.Verify.TypedAuthenticLinkedCommitPrims

/-!
7-account `.committed`-mode `commitCpiCalleeWritable` readback preservation and
`cpiAccountWritable` window disjointness lemmas.
-/
namespace Percolator.Verify.TypedAuthenticLinkedCommit7

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticLinkedMarshal Percolator.Verify.TypedAuthenticLinkedCommitPrims

theorem commitOneCpiAccount_ro {origMem curMem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' : SvmState} {slotPtr : Ptr} {info : CpiAccountInfo}
    (hRO : cpiMetaAllowsWrite origMem inv info = false) :
    commitOneCpiAccount origMem inv cs' slotPtr info curMem = curMem := by
  unfold commitOneCpiAccount
  simp [hRO]

theorem commitOne_outside_of_bounds {origMem curMem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' : SvmState} {slotPtr pI accV : Ptr} {origLen : UInt64} {bS bW : Bool} {x : UInt64}
    (hStack : pI.toNat + 56 ≤ STACK_MEM_HI.toNat) (hLo : STACK_MEM_HI.toNat < accV.toNat)
    (hHi : accV.toNat + 88 + origLen.toNat < 2 ^ 64)
    (hXInf : x.toNat < pI.toNat + 16 ∨ pI.toNat + 24 ≤ x.toNat)
    (hXAcc : x.toNat < accV.toNat + 40 ∨ accV.toNat + 88 + origLen.toNat ≤ x.toNat) :
    let info : CpiAccountInfo :=
      { infoPtr := pI, keyPtr := accV + ABI.accKeyOffset, lamportsPtr := accV + ABI.accLamportsOffset,
        dataLen := origLen, dataPtr := AccountView.dataPtr accV, ownerPtr := AccountView.ownerPtr accV,
        isSigner := bS, isWritable := bW }
    commitOneCpiAccount origMem inv cs' slotPtr info curMem x = curMem x := by
  intro info
  have hO40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hL72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hD88 : ABI.accDataOffset.toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hOwnA : info.ownerPtr.toNat = accV.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have hLamA : info.lamportsPtr.toNat = accV.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hLenA : (info.lamportsPtr + 8).toNat = accV.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), hLamA, h8]
  have hDatA : info.dataPtr.toNat = accV.toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hInfA : (info.infoPtr + 16).toNat = pI.toNat + 16 := by
    have : info.infoPtr.toNat = pI.toNat := rfl
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hO : ¬ inSpanNat info.ownerPtr 32 x := by
    unfold inSpanNat
    omega
  have hI : ¬ inSpanNat (info.infoPtr + 16) 8 x := by
    unfold inSpanNat
    omega
  have hL2 : ¬ inSpanNat (info.lamportsPtr + 8) 8 x := by
    unfold inSpanNat
    omega
  have hD : ¬ inSpanNat info.dataPtr info.dataLen.toNat x := by
    unfold inSpanNat
    change ¬ (info.dataPtr.toNat ≤ x.toNat ∧ x.toNat < info.dataPtr.toNat + origLen.toNat)
    omega
  have hL : ¬ inSpan info.lamportsPtr 8 x := by
    unfold inSpan
    rw [hLamA, h8]
    omega
  unfold commitOneCpiAccount
  cases hW : cpiMetaAllowsWrite origMem inv info with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hNW
      rw [memWriteU64_outside _ _ _ _ (of_decide_eq_true hNW) hL,
        memPatchRange_outside _ _ _ _ _ _ hD, memPatchRange_outside _ _ _ _ _ _ hL2,
        memPatchRange_outside _ _ _ _ _ _ hI, memPatchRange_outside _ _ _ _ _ _ hO]
    · rw [memPatchRange_outside _ _ _ _ _ _ hD, memPatchRange_outside _ _ _ _ _ _ hL2,
        memPatchRange_outside _ _ _ _ _ _ hI, memPatchRange_outside _ _ _ _ _ _ hO]

theorem cpiAccWritable_ro {origMem propMem : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} (hRO : cpiMetaAllowsWrite origMem inv info = false) (a : UInt64) :
    cpiAccountWritable origMem propMem inv info a .committed = false := by
  unfold cpiAccountWritable cpiWriteWindowOf
  simp [hRO]

theorem cpiAccWritable_eq {origMem propMem : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} (hW : cpiMetaAllowsWrite origMem inv info = true)
    (hLen : memReadU64 propMem (info.infoPtr + 16) = info.dataLen)
    (hMax : info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) (a : UInt64) :
    cpiAccountWritable origMem propMem inv info a .committed =
      ((a - info.lamportsPtr < 8) || (a - info.ownerPtr < 32) || (a - (info.infoPtr + 16) < 8) ||
       (a - (info.lamportsPtr + 8) < 8) || (a - info.dataPtr < info.dataLen)) := by
  have hCm : (CpiWritebackMode.committed == CpiWritebackMode.committed) = true := rfl
  unfold cpiAccountWritable cpiWriteWindowOf CpiWriteWindow.contains
  simp only [hW, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCm,
    Bool.true_or, Bool.or_true, Bool.true_and, hLen, cpiWritebackDataLen_self hMax, Bool.or_assoc]

theorem sub_lt_of_add {p : Ptr} {len d : Nat} (hNW : p.toNat + len < 2 ^ 64) (hd : d < len) :
    decide ((p + UInt64.ofNat d) - p < UInt64.ofNat len) = true := by
  have hAdd : (p + UInt64.ofNat d).toNat = p.toNat + d := u64_add_ofNat_toNat_noWrap (by omega)
  have hSub : ((p + UInt64.ofNat d) - p).toNat = d := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hAdd]
    omega
  have hL : (UInt64.ofNat len).toNat = len := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by omega))

theorem sub_not_lt_of_disj {p x : Ptr} {len : Nat}
    (hNW : p.toNat + len < 2 ^ 64) (hDisj : x.toNat < p.toNat ∨ p.toNat + len ≤ x.toNat) :
    decide (x - p < UInt64.ofNat len) = false := by
  have hL : (UInt64.ofNat len).toNat = len := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  apply decide_eq_false
  intro hLt
  have hLtN := UInt64.lt_iff_toNat_lt.mp hLt
  rw [hL] at hLtN
  rcases hDisj with hBelow | hAbove
  · have hSub : (x - p).toNat = 2 ^ 64 - p.toNat + x.toNat := by
      rw [UInt64.toNat_sub]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  · have hSub : (x - p).toNat = x.toNat - p.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    omega

theorem cpiAccWritable_outside_of_bounds {origMem propMem : UInt64 → UInt8} {inv : CpiInvocation}
    {pI accV : Ptr} {origLen : UInt64} {bS bW : Bool} {a : UInt64}
    (hW : cpiMetaAllowsWrite origMem inv
      { infoPtr := pI, keyPtr := accV + ABI.accKeyOffset, lamportsPtr := accV + ABI.accLamportsOffset,
        dataLen := origLen, dataPtr := AccountView.dataPtr accV, ownerPtr := AccountView.ownerPtr accV,
        isSigner := bS, isWritable := bW } = true)
    (hLen : memReadU64 propMem (pI + 16) = origLen) (hMax : origLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hStack : pI.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hHi : accV.toNat + 88 + origLen.toNat < 2 ^ 64)
    (hALo : STACK_MEM_HI.toNat ≤ a.toNat)
    (hADisj : a.toNat < accV.toNat + 40 ∨ accV.toNat + 88 + origLen.toNat ≤ a.toNat) :
    cpiAccountWritable origMem propMem inv
      { infoPtr := pI, keyPtr := accV + ABI.accKeyOffset, lamportsPtr := accV + ABI.accLamportsOffset,
        dataLen := origLen, dataPtr := AccountView.dataPtr accV, ownerPtr := AccountView.ownerPtr accV,
        isSigner := bS, isWritable := bW } a .committed = false := by
  have hO40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hL72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hD88 : ABI.accDataOffset.toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hOwnA : (AccountView.ownerPtr accV).toNat = accV.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have hLamA : (accV + ABI.accLamportsOffset).toNat = accV.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hLenA : (accV + ABI.accLamportsOffset + 8).toNat = accV.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), hLamA, h8]
  have hDatA : (AccountView.dataPtr accV).toNat = accV.toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hInfA : (pI + 16).toNat = pI.toNat + 16 := u64_add_toNat_noWrap (by omega)
  rw [cpiAccWritable_eq hW hLen hMax a]
  dsimp only
  have h1 : decide (a - (accV + ABI.accLamportsOffset) < 8) = false :=
    sub_not_lt_of_disj (len := 8) (by omega) (by omega)
  have h2 : decide (a - AccountView.ownerPtr accV < 32) = false :=
    sub_not_lt_of_disj (len := 32) (by omega) (by omega)
  have h3 : decide (a - (pI + 16) < 8) = false :=
    sub_not_lt_of_disj (len := 8) (by omega) (by omega)
  have h4 : decide (a - (accV + ABI.accLamportsOffset + 8) < 8) = false :=
    sub_not_lt_of_disj (len := 8) (by omega) (by omega)
  have h5 : decide (a - AccountView.dataPtr accV < origLen) = false := by
    have hO : origLen = UInt64.ofNat origLen.toNat := (UInt64.ofNat_toNat).symm
    rw [hO]
    exact sub_not_lt_of_disj (len := origLen.toNat) (by omega) (by omega)
  simp [h1, h2, h3, h4, h5]

theorem readChainAcct_eq_of_fields {s1 s2 : SvmState} {k : Pubkey} {p1 p2 : Ptr} {ex : Bool}
    (hOwn : readPubkey s1 (AccountView.ownerPtr p1) = readPubkey s2 (AccountView.ownerPtr p2))
    (hLam : s1.readU64 (p1 + ABI.accLamportsOffset) = s2.readU64 (p2 + ABI.accLamportsOffset))
    (hLen : s1.readU64 (p1 + ABI.accDataLenOffset) = s2.readU64 (p2 + ABI.accDataLenOffset))
    (hDat : ∀ d, d < (s1.readU64 (p1 + ABI.accDataLenOffset)).toNat →
      s1.mem (AccountView.dataPtr p1 + UInt64.ofNat d) = s2.mem (AccountView.dataPtr p2 + UInt64.ofNat d)) :
    readChainAcctFromSlot s1 k p1 ex = readChainAcctFromSlot s2 k p2 ex := by
  refine chainAcct_ext rfl hOwn hLam ?_ rfl
  apply ByteArray.ext
  apply Array.ext
  · simp [readChainAcctFromSlot, readByteArray, hLen]
  · intro i h1 _
    have hSz1 : i < (s1.readU64 (p1 + ABI.accDataLenOffset)).toNat := by
      simpa [readChainAcctFromSlot, readByteArray] using h1
    simpa [readChainAcctFromSlot, readByteArray, hLen] using hDat i hSz1

/-- Lifts `commitOneCpiAccount_read` across a later disjoint `commitOneCpiAccount` step. -/
theorem commitOne_read_preserve {origMem curMem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' : SvmState} {slot1 slot2 p1 p2 a1 a2 : Ptr} {l1 l2 : UInt64} {bs2 bw2 : Bool}
    (hPrev :
      (∀ d, d < 32 → curMem (AccountView.ownerPtr a1 + UInt64.ofNat d) =
        cs'.mem (slot1 + ABI.accOwnerOffset + UInt64.ofNat d)) ∧
      memReadU64 curMem (a1 + ABI.accLamportsOffset) = cs'.readU64 (slot1 + ABI.accLamportsOffset) ∧
      (∀ d, d < 8 → curMem (a1 + ABI.accLamportsOffset + 8 + UInt64.ofNat d) =
        cs'.mem (slot1 + ABI.accDataLenOffset + UInt64.ofNat d)) ∧
      (∀ d, d < 8 → curMem (p1 + 16 + UInt64.ofNat d) =
        cs'.mem (slot1 + ABI.accDataLenOffset + UInt64.ofNat d)) ∧
      (∀ d, d < l1.toNat → curMem (AccountView.dataPtr a1 + UInt64.ofNat d) =
        cs'.mem (AccountView.dataPtr slot1 + UInt64.ofNat d)))
    (hS1 : p1.toNat + 56 ≤ STACK_MEM_HI.toNat) (hS2 : p2.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hInfDisj : p1.toNat + 56 ≤ p2.toNat ∨ p2.toNat + 56 ≤ p1.toNat)
    (hLo1 : STACK_MEM_HI.toNat < a1.toNat) (hHi1 : a1.toNat + 88 + l1.toNat < 2 ^ 64)
    (hLo2 : STACK_MEM_HI.toNat < a2.toNat) (hHi2 : a2.toNat + 88 + l2.toNat < 2 ^ 64)
    (hAccDisj : a1.toNat + 88 + l1.toNat ≤ a2.toNat ∨ a2.toNat + 88 + l2.toNat ≤ a1.toNat) :
    let info2 : CpiAccountInfo :=
      { infoPtr := p2, keyPtr := a2 + ABI.accKeyOffset, lamportsPtr := a2 + ABI.accLamportsOffset,
        dataLen := l2, dataPtr := AccountView.dataPtr a2, ownerPtr := AccountView.ownerPtr a2,
        isSigner := bs2, isWritable := bw2 }
    let m := commitOneCpiAccount origMem inv cs' slot2 info2 curMem
    (∀ d, d < 32 → m (AccountView.ownerPtr a1 + UInt64.ofNat d) =
      cs'.mem (slot1 + ABI.accOwnerOffset + UInt64.ofNat d)) ∧
    memReadU64 m (a1 + ABI.accLamportsOffset) = cs'.readU64 (slot1 + ABI.accLamportsOffset) ∧
    (∀ d, d < 8 → m (a1 + ABI.accLamportsOffset + 8 + UInt64.ofNat d) =
      cs'.mem (slot1 + ABI.accDataLenOffset + UInt64.ofNat d)) ∧
    (∀ d, d < 8 → m (p1 + 16 + UInt64.ofNat d) =
      cs'.mem (slot1 + ABI.accDataLenOffset + UInt64.ofNat d)) ∧
    (∀ d, d < l1.toNat → m (AccountView.dataPtr a1 + UInt64.ofNat d) =
      cs'.mem (AccountView.dataPtr slot1 + UInt64.ofNat d)) := by
  intro info2 m
  have hO40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hL72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hD88 : ABI.accDataOffset.toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hOwn1 : (AccountView.ownerPtr a1).toNat = a1.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have hLam1 : (a1 + ABI.accLamportsOffset).toNat = a1.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hLen1 : (a1 + ABI.accLamportsOffset + 8).toNat = a1.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), hLam1, h8]
  have hDat1 : (AccountView.dataPtr a1).toNat = a1.toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hInf1 : (p1 + 16).toNat = p1.toNat + 16 := u64_add_toNat_noWrap (by omega)
  obtain ⟨hPO, hPL, hPLn, hPI, hPD⟩ := hPrev
  refine ⟨fun d hd => ?_, ?_, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_⟩
  · have hx : (AccountView.ownerPtr a1 + UInt64.ofNat d).toNat = a1.toNat + 40 + d := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hOwn1]
    exact (commitOne_outside_of_bounds hS2 hLo2 hHi2 (by omega) (by omega)).trans (hPO d hd)
  · exact (readU64_eq_of_memEqRange (s1 := { cs' with mem := m }) (s2 := { cs' with mem := curMem })
      (by omega) fun x hx => by
        unfold inSpan at hx
        exact commitOne_outside_of_bounds hS2 hLo2 hHi2 (by omega) (by omega)).trans hPL
  · have hx : (a1 + ABI.accLamportsOffset + 8 + UInt64.ofNat d).toNat = a1.toNat + 80 + d := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hLen1]
    exact (commitOne_outside_of_bounds hS2 hLo2 hHi2 (by omega) (by omega)).trans (hPLn d hd)
  · have hx : (p1 + 16 + UInt64.ofNat d).toNat = p1.toNat + 16 + d := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hInf1]
    exact (commitOne_outside_of_bounds hS2 hLo2 hHi2 (by omega) (by omega)).trans (hPI d hd)
  · have hx : (AccountView.dataPtr a1 + UInt64.ofNat d).toNat = a1.toNat + 88 + d := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hDat1]
    exact (commitOne_outside_of_bounds hS2 hLo2 hHi2 (by omega) (by omega)).trans (hPD d hd)

#print axioms commitOne_read_preserve
#print axioms cpiAccWritable_outside_of_bounds
end Percolator.Verify.TypedAuthenticLinkedCommit7
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticLinkedCommit7."
