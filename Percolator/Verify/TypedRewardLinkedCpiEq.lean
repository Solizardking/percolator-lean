import Percolator.Verify.TypedRewardLinkedStripCpi

/-!
Bidirectional handler-stripping equivalence (part 1): stack-frame preservation helpers (`AbvEq`),
`step_link`, `mirrorExecTransferChecked_link_eq`, and `tokenTransferChecked_link_eq`.
-/
namespace Percolator.Verify.TypedRewardLinkedCpiEq

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.CPI
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardLinkedStrip
open Percolator.Verify.TypedRewardLinkedStripCpi

def AbvEq (s s' : SvmState) : Prop :=
  s'.stackSp.toNat ≤ s.stackSp.toNat ∧
  s'.cpiHandler = s.cpiHandler ∧
  s'.linkedCalleeProgs = s.linkedCalleeProgs ∧
  ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x

theorem abv_trans {s1 s2 s3 : SvmState} (h1 : AbvEq s1 s2) (h2 : AbvEq s2 s3) :
    AbvEq s1 s3 :=
  ⟨Nat.le_trans h2.1 h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    fun x hx => (h2.2.2.2 x hx).trans (h1.2.2.2 x hx)⟩

theorem stack_hi_le_acc_lo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide

theorem stack_hi_lt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide

theorem step_link {coreProgId : Pubkey} {s : SvmState} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Agnostic m)
    (hf : ∀ a s', m s = .ok a s' → f a (addLink coreProgId s') =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] (f a s')) :
    (m >>= f) (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] ((m >>= f) s) :=
  bind_link_eq (hm s _ _) hf

theorem stackAlloc_ok_auto {n : UInt64} {s s' : SvmState} {p : Ptr}
    (hAlign : (n + 7 &&& 18446744073709551608) = n) (hGe : n.toNat ≤ s.stackSp.toNat)
    (hOk : stackAlloc n s = .ok p s') :
    p = s.stackSp - n ∧ p.toNat + n.toNat = s.stackSp.toNat ∧ AbvEq s s' := by
  obtain ⟨hP, hAdd, hs'⟩ := stackAlloc_ok hAlign hGe hOk
  refine ⟨hP, hAdd, ?_, ?_, ?_, fun _ _ => ?_⟩
  · rw [hs']
    change p.toNat ≤ s.stackSp.toNat
    omega
  · rw [hs']
  · rw [hs']
  · rw [hs']

theorem abv_storeU8 {s s' : SvmState} {p o : Ptr} {v : UInt8} (k : Nat)
    (hHi : p.toNat + k < STACK_MEM_HI.toNat) (h : storeU8 p o v s = .ok () s')
    (ho : o.toNat = k := by rfl) :
    AbvEq s s' := by
  have hs := storeU8_ok_elim h
  have hS := stack_hi_le_acc_lo
  have h64 := stack_hi_lt64
  have hP : (p + o).toNat = p.toNat + k := by
    rw [u64_add_toNat_noWrap (by omega), ho]
  refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
  · rw [hs]
    exact Nat.le_refl _
  · rw [hs]
    rfl
  · rw [hs]
    rfl
  · rw [hs]
    exact mem_writeU8_ne s (p + o) x v fun heq => by
      subst heq
      omega

theorem abv_storeU32 {s s' : SvmState} {p o : Ptr} {v : UInt32} (k : Nat)
    (hHi : p.toNat + k + 4 ≤ STACK_MEM_HI.toNat) (h : storeU32 p o v s = .ok () s')
    (ho : o.toNat = k := by rfl) :
    AbvEq s s' := by
  have hs := storeU32_ok_elim h
  have hS := stack_hi_le_acc_lo
  have h64 := stack_hi_lt64
  have hP : (p + o).toNat = p.toNat + k := by
    rw [u64_add_toNat_noWrap (by omega), ho]
  refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
  · rw [hs]
    exact Nat.le_refl _
  · rw [hs]
    rfl
  · rw [hs]
    rfl
  · rw [hs]
    exact mem_writeU32_outside s (p + o) x v (by omega) fun hin => by
      unfold inSpan at hin
      have : (4 : UInt64).toNat = 4 := rfl
      omega

theorem abv_storeU64 {s s' : SvmState} {p o v : UInt64} (k : Nat)
    (hHi : p.toNat + k + 8 ≤ STACK_MEM_HI.toNat) (h : storeU64 p o v s = .ok () s')
    (ho : o.toNat = k := by rfl) :
    AbvEq s s' := by
  have hs := storeU64_ok_elim h
  have hS := stack_hi_le_acc_lo
  have h64 := stack_hi_lt64
  have hP : (p + o).toNat = p.toNat + k := by
    rw [u64_add_toNat_noWrap (by omega), ho]
  refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
  · rw [hs]
    exact Nat.le_refl _
  · rw [hs]
    rfl
  · rw [hs]
    rfl
  · rw [hs]
    exact mem_writeU64_outside_span s (p + o) x v (by omega) fun hin => by
      unfold inSpan at hin
      have : (8 : UInt64).toNat = 8 := rfl
      omega

theorem abv_writeMeta {s s' : SvmState} {p : Ptr} {a : AccountView} {w sg : UInt8}
    (hHi : p.toNat + 16 ≤ STACK_MEM_HI.toNat) (h : CPI.writeMeta p a w sg s = .ok () s') :
    AbvEq s s' := by
  have hS := stack_hi_le_acc_lo
  have h64 := stack_hi_lt64
  have hSp := writeMeta_ok_spec p a w sg s s' (by omega) h
  obtain ⟨hD, hN⟩ := agnostic_preserves_link (agnostic_writeMeta p a w sg) h
  refine ⟨?_, hD, hN, fun x hx => hSp.2.2.2.2.2.2.2 x fun hin => by
    have := hin.2
    omega⟩
  rw [hSp.1]
  exact Nat.le_refl _

theorem abv_writeInfo {s s' : SvmState} {p : Ptr} {a : AccountView}
    (hHi : p.toNat + 56 ≤ STACK_MEM_HI.toNat) (h : CPI.writeAccountInfo p a s = .ok () s') :
    AbvEq s s' := by
  have hS := stack_hi_le_acc_lo
  have h64 := stack_hi_lt64
  have hSp := writeAccountInfo_ok_spec p a s s' (by omega) h
  obtain ⟨hD, hN⟩ := agnostic_preserves_link (agnostic_writeAccountInfo p a) h
  refine ⟨?_, hD, hN, fun x hx => hSp.2.2.2.2.2.2.2.2.2.2.2 x fun hin => by
    have := hin.2
    omega⟩
  rw [hSp.1]
  exact Nat.le_refl _

theorem abv_writeIx {s s' : SvmState} {p pk mp nm dp dl : UInt64}
    (hHi : p.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (h : CPI.writeInstruction p pk mp nm dp dl s = .ok () s') :
    s'.readU64 p = pk ∧ AbvEq s s' := by
  have hS := stack_hi_le_acc_lo
  have h64 := stack_hi_lt64
  have hSp := writeInstruction_ok_spec p pk mp nm dp dl s s' (by omega) h
  obtain ⟨hD, hN⟩ := agnostic_preserves_link (agnostic_writeInstruction p pk mp nm dp dl) h
  refine ⟨hSp.2.2.2.2.1, ?_, hD, hN, fun x hx => hSp.2.2.2.2.2.2.2.2.2 x fun hin => by
    have := hin.2
    omega⟩
  rw [hSp.1]
  exact Nat.le_refl _

theorem add_nat_of {b c : UInt64} (n : Nat) (hNW : b.toNat + n < 2 ^ 64)
    (hc : c.toNat = n := by rfl) : (b + c).toNat = b.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

theorem mirrorExecTransferChecked_link_eq {coreProgId : Pubkey}
    {tokProg : AccountView} {accs4Ptr signersPtr : Ptr} {amount : UInt64} {decimals : UInt8}
    {s : SvmState}
    (hDef : s.cpiHandler = defaultCpiHandler) (hNil : s.linkedCalleeProgs = [])
    (hSpLo : 344 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hNe : accKey s tokProg ≠ coreProgId) :
    mirrorExecTransferChecked tokProg accs4Ptr amount decimals signersPtr (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (mirrorExecTransferChecked tokProg accs4Ptr amount decimals signersPtr s) := by
  unfold mirrorExecTransferChecked
  refine step_link (agnostic_loadU64 _ _) fun _ _ hL0 => ?_
  rw [(loadU64_ok_elim hL0).2]
  refine step_link (agnostic_loadU64 _ _) fun _ _ hL1 => ?_
  rw [(loadU64_ok_elim hL1).2]
  refine step_link (agnostic_loadU64 _ _) fun _ _ hL2 => ?_
  rw [(loadU64_ok_elim hL2).2]
  refine step_link (agnostic_loadU64 _ _) fun _ _ hL3 => ?_
  rw [(loadU64_ok_elim hL3).2]
  refine step_link (agnostic_stackAlloc _) fun b s1 hAl => ?_
  have h344 : (344 : UInt64).toNat = 344 := rfl
  obtain ⟨_, hbHi, e0⟩ := stackAlloc_ok_auto (n := 344) (by decide) (by omega) hAl
  have h64 := stack_hi_lt64
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have hD328 := add_nat_of (b := b) (c := 328) 328 (by omega)
  have hM40 := add_nat_of (b := b) (c := 40) 40 (by omega)
  have hM56 := add_nat_of (b := b + 40) (c := 16) 16 (by omega)
  have hM72 := add_nat_of (b := b + 40) (c := 32) 32 (by omega)
  have hM88 := add_nat_of (b := b + 40) (c := 48) 48 (by omega)
  have hI104 := add_nat_of (b := b) (c := 104) 104 (by omega)
  have hI160 := add_nat_of (b := b + 104) (c := 56) 56 (by omega)
  have hI216 := add_nat_of (b := b + 104) (c := 112) 112 (by omega)
  have hI272 := add_nat_of (b := b + 104) (c := 168) 168 (by omega)
  refine step_link (agnostic_storeU8 _ _ _) fun _ _ h0 => ?_
  have e1 := abv_trans e0 (abv_storeU8 0 (by omega) h0)
  refine step_link (agnostic_storeU64 _ _ _) fun _ _ h1 => ?_
  have e2 := abv_trans e1 (abv_storeU64 1 (by omega) h1)
  refine step_link (agnostic_storeU8 _ _ _) fun _ _ h2 => ?_
  have e3 := abv_trans e2 (abv_storeU8 9 (by omega) h2)
  refine step_link (agnostic_writeMeta _ _ _ _) fun _ _ h3 => ?_
  have e4 := abv_trans e3 (abv_writeMeta (by omega) h3)
  refine step_link (agnostic_writeMeta _ _ _ _) fun _ _ h4 => ?_
  have e5 := abv_trans e4 (abv_writeMeta (by omega) h4)
  refine step_link (agnostic_writeMeta _ _ _ _) fun _ _ h5 => ?_
  have e6 := abv_trans e5 (abv_writeMeta (by omega) h5)
  refine step_link (agnostic_writeMeta _ _ _ _) fun _ _ h6 => ?_
  have e7 := abv_trans e6 (abv_writeMeta (by omega) h6)
  refine step_link (agnostic_writeAccountInfo _ _) fun _ _ h7 => ?_
  have e8 := abv_trans e7 (abv_writeInfo (by omega) h7)
  refine step_link (agnostic_writeAccountInfo _ _) fun _ _ h8 => ?_
  have e9 := abv_trans e8 (abv_writeInfo (by omega) h8)
  refine step_link (agnostic_writeAccountInfo _ _) fun _ _ h9 => ?_
  have e10 := abv_trans e9 (abv_writeInfo (by omega) h9)
  refine step_link (agnostic_writeAccountInfo _ _) fun _ _ h10 => ?_
  have e11 := abv_trans e10 (abv_writeInfo (by omega) h10)
  refine step_link (agnostic_writeInstruction _ _ _ _ _ _) fun _ sPre hIx => ?_
  obtain ⟨hRd, eIx⟩ := abv_writeIx (by omega) hIx
  have eAll := abv_trans e11 eIx
  have hKeyNe : readPubkey sPre (sPre.readU64 b) ≠ coreProgId := by
    rw [hRd]
    change accKey sPre tokProg ≠ coreProgId
    rw [key_eq_abv tokProg hTokLo hTokNW eAll.2.2.2]
    exact hNe
  exact bind_link_eq
    (sysInvokeSignedC_link_eq (eAll.2.1.trans hDef) (eAll.2.2.1.trans hNil) hKeyNe)
    fun rc t _ => agnostic_require (rc == 0) rc t _ _

theorem tokenTransferChecked_link_eq {coreProgId : Pubkey}
    {tokProg source mint dest authority : AccountView} {amount : UInt64} {decimals : UInt8}
    {s : SvmState}
    (hDef : s.cpiHandler = defaultCpiHandler) (hNil : s.linkedCalleeProgs = [])
    (hSpLo : 376 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hNe : accKey s tokProg ≠ coreProgId) :
    CPI.tokenTransferChecked tokProg source mint dest authority amount decimals
        (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s) := by
  change (do
      let accs4 ← stackAlloc 32
      storeU64 accs4 0 source
      storeU64 accs4 8 mint
      storeU64 accs4 16 dest
      storeU64 accs4 24 authority
      mirrorExecTransferChecked tokProg accs4 amount decimals 0) (addLink coreProgId s) =
    mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
      ((do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 source
        storeU64 accs4 8 mint
        storeU64 accs4 16 dest
        storeU64 accs4 24 authority
        mirrorExecTransferChecked tokProg accs4 amount decimals 0) s)
  refine step_link (agnostic_stackAlloc _) fun a s1 hAl => ?_
  have h32 : (32 : UInt64).toNat = 32 := rfl
  obtain ⟨hAEq, haHi, e0⟩ := stackAlloc_ok_auto (n := 32) (by decide) (by omega) hAl
  have hs1Sp : s1.stackSp = a := by
    obtain ⟨_, _, hs1⟩ := stackAlloc_ok (n := 32) (by decide) (by omega) hAl
    rw [hs1, hAEq]
  refine step_link (agnostic_storeU64 _ _ _) fun _ s2 h0 => ?_
  have e1 := abv_trans e0 (abv_storeU64 0 (by omega) h0)
  refine step_link (agnostic_storeU64 _ _ _) fun _ s3 h1 => ?_
  have e2 := abv_trans e1 (abv_storeU64 8 (by omega) h1)
  refine step_link (agnostic_storeU64 _ _ _) fun _ s4 h2 => ?_
  have e3 := abv_trans e2 (abv_storeU64 16 (by omega) h2)
  refine step_link (agnostic_storeU64 _ _ _) fun _ sA h3 => ?_
  have e4 := abv_trans e3 (abv_storeU64 24 (by omega) h3)
  have hSpA : sA.stackSp = a := by
    rw [storeU64_ok_elim h3, storeU64_ok_elim h2, storeU64_ok_elim h1, storeU64_ok_elim h0]
    exact hs1Sp
  have hKey : accKey sA tokProg ≠ coreProgId := by
    rw [key_eq_abv tokProg hTokLo hTokNW e4.2.2.2]
    exact hNe
  have hSpLoA : 344 ≤ sA.stackSp.toNat := by
    rw [hSpA]
    omega
  exact mirrorExecTransferChecked_link_eq (e4.2.1.trans hDef) (e4.2.2.1.trans hNil)
    hSpLoA (Nat.le_trans e4.1 hSpHi) hTokLo hTokNW hKey

end Percolator.Verify.TypedRewardLinkedCpiEq

#print axioms Percolator.Verify.TypedRewardLinkedCpiEq.tokenTransferChecked_link_eq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedCpiEq."
