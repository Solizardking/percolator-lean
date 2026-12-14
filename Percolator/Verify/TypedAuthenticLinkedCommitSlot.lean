import Percolator.Verify.TypedAuthenticLinkedCommit7

/-!
Lifts 5-field `.committed` writeback readback (`commitCpiCalleeWritable`) to exact
`readChainAcctFromSlot` equality between `cpiEnd` and the replayed Core state `cs2'`.
-/
namespace Percolator.Verify.TypedAuthenticLinkedCommitSlot

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator.Verify.TypedAuthenticLinkedCommitPrims Percolator.Verify.TypedAuthenticLinkedCommit7

theorem readU64_eq_of_bytes_ptrs {m1 m2 : UInt64 → UInt8} {p1 p2 : Ptr}
    (h1 : p1.toNat + 8 ≤ 2 ^ 64) (h2 : p2.toNat + 8 ≤ 2 ^ 64)
    (hB : ∀ d, d < 8 → m1 (p1 + UInt64.ofNat d) = m2 (p2 + UInt64.ofNat d)) :
    memReadU64 m1 p1 = memReadU64 m2 p2 := by
  have hStep (j : Nat) (hj : j < 8) : m1 (p1 + UInt64.ofNat j) = m2 (p2 + UInt64.ofNat j) := hB j hj
  unfold memReadU64 memReadU32
  have hEq (n : Nat) (hn : n < 8) :
      m1 (p1 + UInt64.ofNat n) = m2 (p2 + UInt64.ofNat n) := hStep n hn
  have h0 : m1 p1 = m2 p2 := by simpa [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hEq 0 (by decide)
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hA41 : (p1 + 4).toNat = p1.toNat + 4 := u64_add_toNat_noWrap (by omega)
  have hA42 : (p2 + 4).toNat = p2.toNat + 4 := u64_add_toNat_noWrap (by omega)
  have hAdd (k : Nat) (hk : k < 4) :
      m1 (p1 + 4 + UInt64.ofNat k) = m2 (p2 + 4 + UInt64.ofNat k) := by
    have e1 : p1 + 4 + UInt64.ofNat k = p1 + UInt64.ofNat (4 + k) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega), hA41]
      omega
    have e2 : p2 + 4 + UInt64.ofNat k = p2 + UInt64.ofNat (4 + k) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega), hA42]
      omega
    rw [e1, e2]
    exact hEq (4 + k) (by omega)
  have h40 : m1 (p1 + 4) = m2 (p2 + 4) := by
    simpa [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hAdd 0 (by decide)
  have h1' : m1 (p1 + 1) = m2 (p2 + 1) := hEq 1 (by decide)
  have h2' : m1 (p1 + 2) = m2 (p2 + 2) := hEq 2 (by decide)
  have h3' : m1 (p1 + 3) = m2 (p2 + 3) := hEq 3 (by decide)
  have h5' : m1 (p1 + 4 + 1) = m2 (p2 + 4 + 1) := hAdd 1 (by decide)
  have h6' : m1 (p1 + 4 + 2) = m2 (p2 + 4 + 2) := hAdd 2 (by decide)
  have h7' : m1 (p1 + 4 + 3) = m2 (p2 + 4 + 3) := hAdd 3 (by decide)
  rw [h0, h1', h2', h3', h40, h5', h6', h7']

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
    have e1 : p1 + UInt64.ofNat k + UInt64.ofNat d = p1 + UInt64.ofNat (k + d) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega), hA1, u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    have e2 : p2 + UInt64.ofNat k + UInt64.ofNat d = p2 + UInt64.ofNat (k + d) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega), hA2, u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [e1, e2]
    exact hB (k + d) (by omega)
  unfold readPubkey SvmState.readU64 SvmState.readU32
  have h0 : memReadU64 s1.mem p1 = memReadU64 s2.mem p2 := by
    simpa [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hW 0 (by decide)
  have h8' : memReadU64 s1.mem (p1 + 8) = memReadU64 s2.mem (p2 + 8) := hW 8 (by decide)
  have h16' : memReadU64 s1.mem (p1 + 16) = memReadU64 s2.mem (p2 + 16) := hW 16 (by decide)
  have h24' : memReadU64 s1.mem (p1 + 24) = memReadU64 s2.mem (p2 + 24) := hW 24 (by decide)
  exact congrArg Pubkey.mk h0 |> fun _ => by
    change Pubkey.mk (memReadU64 s1.mem p1) (memReadU64 s1.mem (p1 + 8))
        (memReadU64 s1.mem (p1 + 16)) (memReadU64 s1.mem (p1 + 24)) =
      Pubkey.mk (memReadU64 s2.mem p2) (memReadU64 s2.mem (p2 + 8))
        (memReadU64 s2.mem (p2 + 16)) (memReadU64 s2.mem (p2 + 24))
    rw [h0, h8', h16', h24']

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
  have hO40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hL72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hD80 : ABI.accDataLenOffset.toNat = 80 := rfl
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
  have hLenEqC : accV + ABI.accLamportsOffset + 8 = accV + ABI.accDataLenOffset := by
    apply UInt64.toNat_inj.mp
    rw [hLenA, u64_add_toNat_noWrap (by omega), hD80]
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
    rw [hEndMem a]
    have hWrt : cpiAddrWritable origMem propMem inv a .committed = true := by
      unfold cpiAddrWritable
      exact List.any_eq_true.mpr ⟨info, hInInfos, hA⟩
    simp [hWrt]
  have hOwnB (d : Nat) (hd : d < 32) :
      cpiEnd.mem (AccountView.ownerPtr accV + UInt64.ofNat d) =
        cs2'.mem (AccountView.ownerPtr slotC + UInt64.ofNat d) := by
    have hW' : cpiAccountWritable origMem propMem inv info
        (AccountView.ownerPtr accV + UInt64.ofNat d) .committed = true := by
      rw [cpiAccWritable_eq hW hInfLen hMax]
      have hSub : decide (AccountView.ownerPtr accV + UInt64.ofNat d - AccountView.ownerPtr accV < 32) = true :=
        sub_lt_of_add (p := AccountView.ownerPtr accV) (len := 32) (by omega) hd
      dsimp only [info]
      rw [hSub]
      simp
    exact (hOnWin _ hW').trans ((hPO d hd).trans (by
      rw [hMem2]
      rfl))
  have hLamB (d : Nat) (hd : d < 8) :
      cpiEnd.mem (accV + ABI.accLamportsOffset + UInt64.ofNat d) =
        propMem (accV + ABI.accLamportsOffset + UInt64.ofNat d) := by
    have hW' : cpiAccountWritable origMem propMem inv info
        (accV + ABI.accLamportsOffset + UInt64.ofNat d) .committed = true := by
      rw [cpiAccWritable_eq hW hInfLen hMax]
      have hSub : decide (accV + ABI.accLamportsOffset + UInt64.ofNat d - (accV + ABI.accLamportsOffset) < 8) = true :=
        sub_lt_of_add (p := accV + ABI.accLamportsOffset) (len := 8) (by omega) hd
      dsimp only [info]
      rw [hSub]
      simp
    exact hOnWin _ hW'
  have hLenB (d : Nat) (hd : d < 8) :
      cpiEnd.mem (accV + ABI.accDataLenOffset + UInt64.ofNat d) =
        cs2'.mem (slotC + ABI.accDataLenOffset + UInt64.ofNat d) := by
    rw [← hLenEqC]
    have hW' : cpiAccountWritable origMem propMem inv info
        (accV + ABI.accLamportsOffset + 8 + UInt64.ofNat d) .committed = true := by
      rw [cpiAccWritable_eq hW hInfLen hMax]
      have hSub : decide (accV + ABI.accLamportsOffset + 8 + UInt64.ofNat d - (accV + ABI.accLamportsOffset + 8) < 8) =
          true :=
        sub_lt_of_add (p := accV + ABI.accLamportsOffset + 8) (len := 8) (by omega) hd
      dsimp only [info]
      rw [hSub]
      simp
    exact (hOnWin _ hW').trans ((hPLn d hd).trans (by rw [hMem2]))
  have hEndLen : cpiEnd.readU64 (accV + ABI.accDataLenOffset) = cs2'.readU64 (slotC + ABI.accDataLenOffset) :=
    readU64_eq_of_bytes_ptrs (by
      have : (accV + ABI.accDataLenOffset).toNat = accV.toNat + 80 := u64_add_toNat_noWrap (by omega)
      omega) (by
      have : (slotC + ABI.accDataLenOffset).toNat = slotC.toNat + 80 := u64_add_toNat_noWrap (by omega)
      omega) hLenB
  apply readChainAcct_eq_of_fields
  · exact readPubkey_eq_of_bytes_ptrs (by omega) (by
      have : (AccountView.ownerPtr slotC).toNat = slotC.toNat + 40 := u64_add_toNat_noWrap (by omega)
      omega) hOwnB
  · exact (readU64_eq_of_bytes_ptrs (m1 := cpiEnd.mem) (m2 := propMem) (by omega) (by omega) hLamB).trans
      (hPL.trans (by
        unfold SvmState.readU64 SvmState.readU32
        rw [hMem2]))
  · exact hEndLen
  · intro d hd
    rw [hEndLen, hLenEq] at hd
    have hW' : cpiAccountWritable origMem propMem inv info
        (AccountView.dataPtr accV + UInt64.ofNat d) .committed = true := by
      rw [cpiAccWritable_eq hW hInfLen hMax]
      have hO : origLen = UInt64.ofNat origLen.toNat := (UInt64.ofNat_toNat).symm
      have hSub : decide (AccountView.dataPtr accV + UInt64.ofNat d - AccountView.dataPtr accV < origLen) = true := by
        rw [hO]
        exact sub_lt_of_add (len := origLen.toNat) (by omega) hd
      dsimp only [info]
      rw [hSub]
      simp
    exact (hOnWin _ hW').trans ((hPD d hd).trans (by rw [hMem2]))

/-- Untouched-slot readback: if `s1.mem = s2.mem` on all bytes `[p + 40 .. p + 88 + dl)` where
`dl = s2.readU64 (p + ABI.accDataLenOffset)`, then `readChainAcctFromSlot` agrees on `s1` and `s2`. -/
theorem readChainAcct_eq_of_mem_slot {s1 s2 : SvmState} {k : Pubkey} {p : Ptr} {ex : Bool}
    (hHi : p.toNat + 88 + (s2.readU64 (p + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hMem : ∀ x : Ptr, p.toNat + 40 ≤ x.toNat →
      x.toNat < p.toNat + 88 + (s2.readU64 (p + ABI.accDataLenOffset)).toNat → s1.mem x = s2.mem x) :
    readChainAcctFromSlot s1 k p ex = readChainAcctFromSlot s2 k p ex := by
  have hO40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hL72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hD80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hD88 : ABI.accDataOffset.toNat = 88 := rfl
  have hOwnA : (AccountView.ownerPtr p).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have hLamA : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hLenA : (p + ABI.accDataLenOffset).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by omega)
  have hDatA : (AccountView.dataPtr p).toNat = p.toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hLenEq : s1.readU64 (p + ABI.accDataLenOffset) = s2.readU64 (p + ABI.accDataLenOffset) :=
    readU64_eq_of_bytes_ptrs (by omega) (by omega) fun d hd => by
      have hx : (p + ABI.accDataLenOffset + UInt64.ofNat d).toNat = p.toNat + 80 + d := by
        rw [u64_add_ofNat_toNat_noWrap (by omega), hLenA]
      exact hMem _ (by omega) (by omega)
  apply readChainAcct_eq_of_fields
  · exact readPubkey_eq_of_bytes_ptrs (by omega) (by omega) fun d hd => by
      have hx : (AccountView.ownerPtr p + UInt64.ofNat d).toNat = p.toNat + 40 + d := by
        rw [u64_add_ofNat_toNat_noWrap (by omega), hOwnA]
      exact hMem _ (by omega) (by omega)
  · exact readU64_eq_of_bytes_ptrs (by omega) (by omega) fun d hd => by
      have hx : (p + ABI.accLamportsOffset + UInt64.ofNat d).toNat = p.toNat + 72 + d := by
        rw [u64_add_ofNat_toNat_noWrap (by omega), hLamA]
      exact hMem _ (by omega) (by omega)
  · exact hLenEq
  · intro d hd
    rw [hLenEq] at hd
    have hx : (AccountView.dataPtr p + UInt64.ofNat d).toNat = p.toNat + 88 + d := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hDatA]
    exact hMem _ (by omega) (by omega)

theorem list_eq_of_len7 {α : Type} {xs : List α} (hL : xs.length = 7) :
    xs = [xs[0]'(by omega), xs[1]'(by omega), xs[2]'(by omega), xs[3]'(by omega),
      xs[4]'(by omega), xs[5]'(by omega), xs[6]'(by omega)] := by
  match xs, hL with
  | [_, _, _, _, _, _, _], _ => rfl

#print axioms readChainAcct_committed_slot
#print axioms readChainAcct_eq_of_mem_slot
end Percolator.Verify.TypedAuthenticLinkedCommitSlot
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticLinkedCommitSlot."
