import Percolator.Verify.AbstractAuthenticLinkedCommit7

/-!
Lifts 5-field `.committed` writeback readback (`commitCpiCalleeWritable`) to exact
`readChainAcctFromSlot` equality between `cpiEnd` and the replayed Core state `cs2'`.
-/
namespace Percolator.Verify.AbstractAuthenticLinkedCommitSlot

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator.Verify.AbstractAuthenticLinkedCommitPrims Percolator.Verify.AbstractAuthenticLinkedCommit7

theorem readU64_eq_of_bytes_ptrs {m1 m2 : UInt64 → UInt8} {p1 p2 : Ptr}
    (h1 : p1.toNat + 8 ≤ 2 ^ 64) (h2 : p2.toNat + 8 ≤ 2 ^ 64)
    (hB : ∀ d, d < 8 → m1 (p1 + UInt64.ofNat d) = m2 (p2 + UInt64.ofNat d)) :
    memReadU64 m1 p1 = memReadU64 m2 p2 := by
  have hAdd (k : Nat) (hk : k < 4) :
      m1 (p1 + 4 + UInt64.ofNat k) = m2 (p2 + 4 + UInt64.ofNat k) := by
    have e (p : Ptr) (hp : p.toNat + 8 ≤ 2 ^ 64) : p + 4 + UInt64.ofNat k = p + UInt64.ofNat (4 + k) :=
      UInt64.toNat_inj.mp (by
        have h4n : (4 : UInt64).toNat = 4 := rfl
        have h4 : (p + 4).toNat = p.toNat + 4 := u64_add_toNat_noWrap (by omega)
        rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega), h4]
        omega)
    rw [e p1 h1, e p2 h2]
    exact hB (4 + k) (by omega)
  unfold memReadU64 memReadU32
  have h0 : m1 p1 = m2 p2 := by simpa [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hB 0 (by decide)
  have h40 : m1 (p1 + 4) = m2 (p2 + 4) := by
    simpa [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hAdd 0 (by decide)
  have h1e := hB 1 (by decide)
  have h2e := hB 2 (by decide)
  have h3e := hB 3 (by decide)
  have h5e := hAdd 1 (by decide)
  have h6e := hAdd 2 (by decide)
  have h7e := hAdd 3 (by decide)
  simp only [show UInt64.ofNat 1 = 1 from rfl, show UInt64.ofNat 2 = 2 from rfl,
    show UInt64.ofNat 3 = 3 from rfl] at h1e h2e h3e h5e h6e h7e
  rw [h0, h1e, h2e, h3e, h40, h5e, h6e, h7e]

theorem readPubkey_eq_of_bytes_ptrs {s1 s2 : SvmState} {p1 p2 : Ptr}
    (h1 : p1.toNat + 32 ≤ 2 ^ 64) (h2 : p2.toNat + 32 ≤ 2 ^ 64)
    (hB : ∀ d, d < 32 → s1.mem (p1 + UInt64.ofNat d) = s2.mem (p2 + UInt64.ofNat d)) :
    readPubkey s1 p1 = readPubkey s2 p2 := by
  have hW (k : Nat) (hk : k + 8 ≤ 32) :
      memReadU64 s1.mem (p1 + UInt64.ofNat k) = memReadU64 s2.mem (p2 + UInt64.ofNat k) := by
    have hA1 : (p1 + UInt64.ofNat k).toNat = p1.toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
    have hA2 : (p2 + UInt64.ofNat k).toNat = p2.toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
    apply readU64_eq_of_bytes_ptrs (by omega) (by omega)
    intro d hd
    have e (p : Ptr) (hp : p.toNat + 32 ≤ 2 ^ 64) (hA : (p + UInt64.ofNat k).toNat = p.toNat + k) :
        p + UInt64.ofNat k + UInt64.ofNat d = p + UInt64.ofNat (k + d) :=
      UInt64.toNat_inj.mp (by
        rw [u64_add_ofNat_toNat_noWrap (by omega), hA, u64_add_ofNat_toNat_noWrap (by omega)]
        omega)
    rw [e p1 h1 hA1, e p2 h2 hA2]
    exact hB (k + d) (by omega)
  have h0 : memReadU64 s1.mem p1 = memReadU64 s2.mem p2 := by
    simpa [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hW 0 (by decide)
  change Pubkey.mk (memReadU64 s1.mem p1) (memReadU64 s1.mem (p1 + 8))
      (memReadU64 s1.mem (p1 + 16)) (memReadU64 s1.mem (p1 + 24)) =
    Pubkey.mk (memReadU64 s2.mem p2) (memReadU64 s2.mem (p2 + 8))
      (memReadU64 s2.mem (p2 + 16)) (memReadU64 s2.mem (p2 + 24))
  have h8e := hW 8 (by decide)
  have h16e := hW 16 (by decide)
  have h24e := hW 24 (by decide)
  simp only [show UInt64.ofNat 8 = 8 from rfl, show UInt64.ofNat 16 = 16 from rfl,
    show UInt64.ofNat 24 = 24 from rfl] at h8e h16e h24e
  rw [h0, h8e, h16e, h24e]

/-- Lifts 5-field `propMem` readback on a writable CPI slot to exact `readChainAcctFromSlot`
equality between `cpiEnd` and `cs2'` (when `cpiEnd.mem` commits `propMem` under `.committed`). -/
theorem readChainAcct_committed_slot {origMem propMem : UInt64 → UInt8} {inv : CpiInvocation}
    {cpiEnd cs' cs2' : SvmState} {k : Pubkey} {pI accV slotC : Ptr} {origLen : UInt64}
    {bS bW ex : Bool}
    (hMem2 : cs2'.mem = cs'.mem) (hLenEq : cs2'.readU64 (slotC + ABI.accDataLenOffset) = origLen)
    (hMax : origLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hInInfos : CpiAccountInfo.mk pI (accV + ABI.accKeyOffset) (accV + ABI.accLamportsOffset)
        origLen (AccountView.dataPtr accV) (AccountView.ownerPtr accV) bS bW ∈ inv.infos)
    (hW : cpiMetaAllowsWrite origMem inv
      (CpiAccountInfo.mk pI (accV + ABI.accKeyOffset) (accV + ABI.accLamportsOffset)
        origLen (AccountView.dataPtr accV) (AccountView.ownerPtr accV) bS bW) = true)
    (hEndMem : ∀ a : UInt64, cpiEnd.mem a =
      if cpiAddrWritable origMem propMem inv a .committed then propMem a else origMem a)
    (hProp :
      (∀ d, d < 32 → propMem (AccountView.ownerPtr accV + UInt64.ofNat d) =
        cs'.mem (slotC + ABI.accOwnerOffset + UInt64.ofNat d)) ∧
      memReadU64 propMem (accV + ABI.accLamportsOffset) = cs'.readU64 (slotC + ABI.accLamportsOffset) ∧
      (∀ d, d < 8 → propMem (accV + ABI.accLamportsOffset + 8 + UInt64.ofNat d) =
        cs'.mem (slotC + ABI.accDataLenOffset + UInt64.ofNat d)) ∧
      (∀ d, d < 8 → propMem (pI + 16 + UInt64.ofNat d) =
        cs'.mem (slotC + ABI.accDataLenOffset + UInt64.ofNat d)) ∧
      (∀ d, d < origLen.toNat → propMem (AccountView.dataPtr accV + UInt64.ofNat d) =
        cs'.mem (AccountView.dataPtr slotC + UInt64.ofNat d)))
    (hStack : pI.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hHi : accV.toNat + 88 + origLen.toNat < 2 ^ 64)
    (hHiC : slotC.toNat + 88 + origLen.toNat < 2 ^ 64) :
    readChainAcctFromSlot cpiEnd k accV ex = readChainAcctFromSlot cs2' k slotC ex := by
  let info : CpiAccountInfo :=
    { infoPtr := pI, keyPtr := accV + ABI.accKeyOffset, lamportsPtr := accV + ABI.accLamportsOffset,
      dataLen := origLen, dataPtr := AccountView.dataPtr accV, ownerPtr := AccountView.ownerPtr accV,
      isSigner := bS, isWritable := bW }
  have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hOwnA : (AccountView.ownerPtr accV).toNat = accV.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have hLamA : (accV + ABI.accLamportsOffset).toNat = accV.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hLenA : (accV + ABI.accLamportsOffset + 8).toNat = accV.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), hLamA]
    rfl
  have hDatA : (AccountView.dataPtr accV).toNat = accV.toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hInfA : (pI + 16).toNat = pI.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have hLenEqC : accV + ABI.accLamportsOffset + 8 = accV + ABI.accDataLenOffset :=
    UInt64.toNat_inj.mp (by
      rw [hLenA, u64_add_toNat_noWrap (by omega)]
      rfl)
  obtain ⟨hPO, hPL, hPLn, hPI, hPD⟩ := hProp
  have hInfLen : memReadU64 propMem (info.infoPtr + 16) = origLen := by
    have hE := readU64_eq_of_bytes_ptrs (m1 := propMem) (m2 := cs'.mem)
      (p1 := pI + 16) (p2 := slotC + ABI.accDataLenOffset) (by omega) (by
        have : (slotC + ABI.accDataLenOffset).toNat = slotC.toNat + 80 := u64_add_toNat_noWrap (by omega)
        omega) hPI
    change memReadU64 propMem (pI + 16) = origLen
    rw [hE]
    have hEq2 : memReadU64 cs'.mem (slotC + ABI.accDataLenOffset) = cs2'.readU64 (slotC + ABI.accDataLenOffset) := by
      unfold SvmState.readU64 SvmState.readU32 memReadU64 memReadU32
      rw [hMem2]
    exact hEq2.trans hLenEq
  have hOnWin (a : UInt64) (hA : cpiAccountWritable origMem propMem inv info a .committed = true) :
      cpiEnd.mem a = propMem a := by
    rw [hEndMem a, show cpiAddrWritable origMem propMem inv a .committed = true from
      List.any_eq_true.mpr ⟨info, hInInfos, hA⟩]
    rfl
  have hWinSub (a : UInt64) (hOr :
      ((a - info.lamportsPtr < 8) || (a - info.ownerPtr < 32) || (a - (info.infoPtr + 16) < 8) ||
       (a - (info.lamportsPtr + 8) < 8) || (a - info.dataPtr < info.dataLen)) = true) :
      cpiEnd.mem a = propMem a := hOnWin a (by
        rw [cpiAccWritable_eq hW hInfLen hMax]
        exact hOr)
  have hEndLen : cpiEnd.readU64 (accV + ABI.accDataLenOffset) = cs2'.readU64 (slotC + ABI.accDataLenOffset) :=
    readU64_eq_of_bytes_ptrs
      (by
        have : (accV + ABI.accDataLenOffset).toNat = accV.toNat + 80 := u64_add_toNat_noWrap (by omega)
        omega)
      (by
        have : (slotC + ABI.accDataLenOffset).toNat = slotC.toNat + 80 := u64_add_toNat_noWrap (by omega)
        omega)
      fun d hd => by
        rw [← hLenEqC]
        have hSub := sub_lt_of_add (p := accV + ABI.accLamportsOffset + 8) (len := 8) (by omega) hd
        simp only [show UInt64.ofNat 8 = 8 from rfl] at hSub
        exact (hWinSub _ (by
          dsimp only [info]
          rw [hSub]
          simp)).trans ((hPLn d hd).trans (by rw [hMem2]))
  apply readChainAcct_eq_of_fields
  · exact readPubkey_eq_of_bytes_ptrs (by omega)
      (by
        have : (AccountView.ownerPtr slotC).toNat = slotC.toNat + 40 := u64_add_toNat_noWrap (by omega)
        omega)
      fun d hd => by
        have hSub := sub_lt_of_add (p := AccountView.ownerPtr accV) (len := 32) (by omega) hd
        simp only [show UInt64.ofNat 32 = 32 from rfl] at hSub
        exact (hWinSub _ (by
          dsimp only [info]
          rw [hSub]
          simp)).trans ((hPO d hd).trans (by
            rw [hMem2]
            rfl))
  · exact (readU64_eq_of_bytes_ptrs (m1 := cpiEnd.mem) (m2 := propMem) (by omega) (by omega) fun d hd => by
        have hSub := sub_lt_of_add (p := accV + ABI.accLamportsOffset) (len := 8) (by omega) hd
        simp only [show UInt64.ofNat 8 = 8 from rfl] at hSub
        exact (hWinSub _ (by
          dsimp only [info]
          rw [hSub]
          simp))).trans
      (hPL.trans (by
        unfold SvmState.readU64 SvmState.readU32
        rw [hMem2]))
  · exact hEndLen
  · intro d hd
    rw [hEndLen, hLenEq] at hd
    have hSub : decide (AccountView.dataPtr accV + UInt64.ofNat d - AccountView.dataPtr accV < origLen) = true := by
      rw [(UInt64.ofNat_toNat (x := origLen)).symm]
      exact sub_lt_of_add (len := origLen.toNat) (by omega) hd
    exact (hWinSub _ (by
      dsimp only [info]
      rw [hSub]
      simp)).trans ((hPD d hd).trans (by rw [hMem2]))

/-- Untouched-slot readback: if `s1.mem = s2.mem` on all bytes `[p + 40 .. p + 88 + dl)` where
`dl = s2.readU64 (p + ABI.accDataLenOffset)`, then `readChainAcctFromSlot` agrees on `s1` and `s2`. -/
theorem readChainAcct_eq_of_mem_slot {s1 s2 : SvmState} {k : Pubkey} {p : Ptr} {ex : Bool}
    (hHi : p.toNat + 88 + (s2.readU64 (p + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hMem : ∀ x : Ptr, p.toNat + 40 ≤ x.toNat →
      x.toNat < p.toNat + 88 + (s2.readU64 (p + ABI.accDataLenOffset)).toNat → s1.mem x = s2.mem x) :
    readChainAcctFromSlot s1 k p ex = readChainAcctFromSlot s2 k p ex := by
  have hStep (off : UInt64) (d : Nat) (h1 : 40 ≤ off.toNat)
      (h2 : off.toNat + d < 88 + (s2.readU64 (p + ABI.accDataLenOffset)).toNat) :
      s1.mem (p + off + UInt64.ofNat d) = s2.mem (p + off + UInt64.ofNat d) := by
    have hA : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have hx : (p + off + UInt64.ofNat d).toNat = p.toNat + off.toNat + d := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hA]
    exact hMem _ (by omega) (by omega)
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hOff (off : UInt64) (h : off.toNat ≤ 88) : (p + off).toNat = p.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hLenNW : (p + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64 := by
    have := hOff ABI.accDataLenOffset (by decide)
    omega
  have hOwnNW : (AccountView.ownerPtr p).toNat + 32 ≤ 2 ^ 64 := by
    have := hOff ABI.accOwnerOffset (by decide)
    unfold AccountView.ownerPtr
    omega
  have hLamNW : (p + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
    have := hOff ABI.accLamportsOffset (by decide)
    omega
  have hLenEq : s1.readU64 (p + ABI.accDataLenOffset) = s2.readU64 (p + ABI.accDataLenOffset) :=
    readU64_eq_of_bytes_ptrs hLenNW hLenNW fun d hd => hStep _ d (by decide) (by omega)
  refine readChainAcct_eq_of_fields
    (readPubkey_eq_of_bytes_ptrs hOwnNW hOwnNW fun d hd => hStep _ d (by decide) (by omega))
    (readU64_eq_of_bytes_ptrs hLamNW hLamNW fun d hd => hStep _ d (by decide) (by omega))
    hLenEq (fun d hd => hStep ABI.accDataOffset d (by decide) (by
      rw [hLenEq] at hd
      omega))

theorem list_eq_of_len7 {α : Type} {xs : List α} (hL : xs.length = 7) :
    xs = [xs[0]'(by omega), xs[1]'(by omega), xs[2]'(by omega), xs[3]'(by omega),
      xs[4]'(by omega), xs[5]'(by omega), xs[6]'(by omega)] := by
  match xs, hL with
  | [_, _, _, _, _, _, _], _ => rfl

end Percolator.Verify.AbstractAuthenticLinkedCommitSlot
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticLinkedCommitSlot."
