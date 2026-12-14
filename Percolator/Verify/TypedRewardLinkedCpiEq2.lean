import Percolator.Verify.TypedRewardLinkedCpiEq

/-!
Bidirectional handler-stripping equivalence (part 2): `tokenTransferCheckedSigned_link_eq` and
`tokenBurnSigned_link_eq`.
-/
namespace Percolator.Verify.TypedRewardLinkedCpiEq2

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.CPI
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardLinkedStrip
open Percolator.Verify.TypedRewardLinkedStripCpi
open Percolator.Verify.TypedRewardLinkedCpiEq

private theorem writePdaSigner3_outside {sbuf : Ptr} {t : UInt32} {kp : Ptr} {b : UInt8}
    {s s' : SvmState} {r : Ptr} (hHi : sbuf.toNat + 72 ≤ STACK_MEM_HI.toNat)
    (hOk : CPI.writePdaSigner3 sbuf t kp b s = .ok r s') :
    (∀ x : UInt64, ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x) ∧ AbvEq s s' := by
  have hS := stack_hi_le_acc_lo
  have h64 := stack_hi_lt64
  unfold CPI.writePdaSigner3 storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64 at hOk
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hOk
  cases hOk
  have hOut : ∀ x : UInt64, ¬ inSpanNat sbuf 72 x →
      ((((((((((s.writeU32 (sbuf + 0) t).writeU8 (sbuf + 4) b).writeU64 (sbuf + 8 + 0)
        sbuf).writeU64 (sbuf + 8 + 8) 4).writeU64 (sbuf + 8 + 16) kp).writeU64 (sbuf + 8 + 24)
        32).writeU64 (sbuf + 8 + 32) (sbuf + 4)).writeU64 (sbuf + 8 + 40) 1).writeU64
        (sbuf + 56 + 0) (sbuf + 8)).writeU64 (sbuf + 56 + 8) 3).mem x = s.mem x := by
    intro x hx
    have hP : ∀ c : UInt64, c.toNat ≤ 64 → (sbuf + c).toNat = sbuf.toNat + c.toNat :=
      fun c hc => u64_add_toNat_noWrap (by omega)
    have hW : ∀ (st : SvmState) (c v : UInt64), c.toNat ≤ 64 →
        (st.writeU64 (sbuf + c) v).mem x = st.mem x := by
      intro st c v hc
      have hA := hP c hc
      exact mem_writeU64_outside_span st (sbuf + c) x v (by omega) fun hin => by
        unfold inSpan at hin
        have : (8 : UInt64).toNat = 8 := rfl
        exact hx ⟨by omega, by omega⟩
    have hA : ∀ (off c : UInt64), off.toNat + c.toNat ≤ 64 →
        sbuf + off + c = sbuf + UInt64.ofNat (off.toNat + c.toNat) := by
      intro off c hoc
      apply UInt64.toNat_inj.mp
      have h1 := hP off (by omega)
      have h2 := u64_add_toNat_noWrap (a := sbuf + off) (b := c) (by omega)
      have h3 : (UInt64.ofNat (off.toNat + c.toNat)).toNat = off.toNat + c.toNat :=
        Nat.mod_eq_of_lt (by omega)
      have h4 := hP (UInt64.ofNat (off.toNat + c.toNat)) (by omega)
      omega
    rw [hA 56 8 (by decide), hW _ _ _ (by decide), hA 56 0 (by decide), hW _ _ _ (by decide)]
    rw [hA 8 40 (by decide), hW _ _ _ (by decide), hA 8 32 (by decide), hW _ _ _ (by decide)]
    rw [hA 8 24 (by decide), hW _ _ _ (by decide), hA 8 16 (by decide), hW _ _ _ (by decide)]
    rw [hA 8 8 (by decide), hW _ _ _ (by decide), hA 8 0 (by decide), hW _ _ _ (by decide)]
    have hP4 := hP 4 (by decide)
    have h4 : (4 : UInt64).toNat = 4 := rfl
    rw [mem_writeU8_ne _ _ _ _ fun h => hx ⟨by
      rw [h, hP4]
      omega, by
      rw [h, hP4]
      omega⟩]
    rw [u64_add_0]
    exact mem_writeU32_outside _ _ _ _ (by omega) fun hin => by
      unfold inSpan at hin
      have : (4 : UInt64).toNat = 4 := rfl
      exact hx ⟨hin.1, by omega⟩
  exact ⟨hOut, ⟨Nat.le_refl _, rfl, rfl, fun x hx => hOut x fun hin => by
    have := hin.2
    omega⟩⟩

theorem tokenTransferCheckedSigned_link_eq {coreProgId : Pubkey}
    {tokProg source mint dest pdaAuthority : AccountView} {amount : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s : SvmState}
    (hDef : s.cpiHandler = defaultCpiHandler) (hNil : s.linkedCalleeProgs = [])
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hNe : accKey s tokProg ≠ coreProgId) :
    CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals
        tagU32 keySeedPtr bump (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals
          tagU32 keySeedPtr bump s) := by
  change (do
      let sbuf ← stackAlloc 104
      storeU64 sbuf 0 source
      storeU64 sbuf 8 mint
      storeU64 sbuf 16 dest
      storeU64 sbuf 24 pdaAuthority
      let seedBuf := sbuf + 32
      let seedsArr := sbuf + 40
      let signersArr := sbuf + 88
      storeU32 seedBuf 0 tagU32
      storeU8 seedBuf 4 bump
      storeU64 seedsArr 0 seedBuf
      storeU64 seedsArr 8 4
      storeU64 seedsArr 16 keySeedPtr
      storeU64 seedsArr 24 32
      storeU64 seedsArr 32 (seedBuf + 4)
      storeU64 seedsArr 40 1
      storeU64 signersArr 0 seedsArr
      storeU64 signersArr 8 3
      mirrorExecTransferChecked tokProg sbuf amount decimals signersArr) (addLink coreProgId s) =
    mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
      ((do
        let sbuf ← stackAlloc 104
        storeU64 sbuf 0 source
        storeU64 sbuf 8 mint
        storeU64 sbuf 16 dest
        storeU64 sbuf 24 pdaAuthority
        let seedBuf := sbuf + 32
        let seedsArr := sbuf + 40
        let signersArr := sbuf + 88
        storeU32 seedBuf 0 tagU32
        storeU8 seedBuf 4 bump
        storeU64 seedsArr 0 seedBuf
        storeU64 seedsArr 8 4
        storeU64 seedsArr 16 keySeedPtr
        storeU64 seedsArr 24 32
        storeU64 seedsArr 32 (seedBuf + 4)
        storeU64 seedsArr 40 1
        storeU64 signersArr 0 seedsArr
        storeU64 signersArr 8 3
        mirrorExecTransferChecked tokProg sbuf amount decimals signersArr) s)
  refine step_link (agnostic_stackAlloc _) fun a s1 hAl => ?_
  have h104 : (104 : UInt64).toNat = 104 := rfl
  obtain ⟨hAEq, haHi, e0⟩ := stackAlloc_ok_auto (n := 104) (by decide) (by omega) hAl
  have hs1Sp : s1.stackSp = a := by
    obtain ⟨_, _, hs1⟩ := stackAlloc_ok (n := 104) (by decide) (by omega) hAl
    rw [hs1, hAEq]
  have h64 := stack_hi_lt64
  have h32 := add_nat_of (b := a) (c := 32) 32 (by omega)
  have h40 := add_nat_of (b := a) (c := 40) 40 (by omega)
  have h88 := add_nat_of (b := a) (c := 88) 88 (by omega)
  refine step_link (agnostic_storeU64 _ _ _) fun _ _ h0 => ?_
  have e1 := abv_trans e0 (abv_storeU64 0 (by omega) h0)
  refine step_link (agnostic_storeU64 _ _ _) fun _ _ h1 => ?_
  have e2 := abv_trans e1 (abv_storeU64 8 (by omega) h1)
  refine step_link (agnostic_storeU64 _ _ _) fun _ _ h2 => ?_
  have e3 := abv_trans e2 (abv_storeU64 16 (by omega) h2)
  refine step_link (agnostic_storeU64 _ _ _) fun _ _ h3 => ?_
  have e4 := abv_trans e3 (abv_storeU64 24 (by omega) h3)
  refine step_link (agnostic_storeU32 _ _ _) fun _ _ h4 => ?_
  have e5 := abv_trans e4 (abv_storeU32 0 (by omega) h4)
  refine step_link (agnostic_storeU8 _ _ _) fun _ _ h5 => ?_
  have e6 := abv_trans e5 (abv_storeU8 4 (by omega) h5)
  refine step_link (agnostic_storeU64 _ _ _) fun _ _ h6 => ?_
  have e7 := abv_trans e6 (abv_storeU64 0 (by omega) h6)
  refine step_link (agnostic_storeU64 _ _ _) fun _ _ h7 => ?_
  have e8 := abv_trans e7 (abv_storeU64 8 (by omega) h7)
  refine step_link (agnostic_storeU64 _ _ _) fun _ _ h8 => ?_
  have e9 := abv_trans e8 (abv_storeU64 16 (by omega) h8)
  refine step_link (agnostic_storeU64 _ _ _) fun _ _ h9 => ?_
  have e10 := abv_trans e9 (abv_storeU64 24 (by omega) h9)
  refine step_link (agnostic_storeU64 _ _ _) fun _ _ h10 => ?_
  have e11 := abv_trans e10 (abv_storeU64 32 (by omega) h10)
  refine step_link (agnostic_storeU64 _ _ _) fun _ _ h11 => ?_
  have e12 := abv_trans e11 (abv_storeU64 40 (by omega) h11)
  refine step_link (agnostic_storeU64 _ _ _) fun _ _ h12 => ?_
  have e13 := abv_trans e12 (abv_storeU64 0 (by omega) h12)
  refine step_link (agnostic_storeU64 _ _ _) fun _ sA h13 => ?_
  have e14 := abv_trans e13 (abv_storeU64 8 (by omega) h13)
  have hSpA : sA.stackSp = a := by
    rw [storeU64_ok_elim h13, storeU64_ok_elim h12, storeU64_ok_elim h11, storeU64_ok_elim h10,
      storeU64_ok_elim h9, storeU64_ok_elim h8, storeU64_ok_elim h7, storeU64_ok_elim h6,
      storeU8_ok_elim h5, storeU32_ok_elim h4, storeU64_ok_elim h3, storeU64_ok_elim h2,
      storeU64_ok_elim h1, storeU64_ok_elim h0]
    exact hs1Sp
  have hSpLoA : 344 ≤ sA.stackSp.toNat := by
    rw [hSpA]
    omega
  have hKey : accKey sA tokProg ≠ coreProgId := by
    rw [key_eq_abv tokProg hTokLo hTokNW e14.2.2.2]
    exact hNe
  exact mirrorExecTransferChecked_link_eq (e14.2.1.trans hDef) (e14.2.2.1.trans hNil)
    hSpLoA (Nat.le_trans e14.1 hSpHi) hTokLo hTokNW hKey

theorem tokenBurnSigned_link_eq {coreProgId : Pubkey}
    {tokProg account mint authority : AccountView} {amount : UInt64} {cfgKeyPtr : Ptr}
    {bump : UInt8} {s : SvmState}
    (hDef : s.cpiHandler = defaultCpiHandler) (hNil : s.linkedCalleeProgs = [])
    (hSpLo : 344 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hNe : accKey s tokProg ≠ coreProgId) :
    RewardModule.tokenBurnSigned tokProg account mint authority amount cfgKeyPtr bump
        (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (RewardModule.tokenBurnSigned tokProg account mint authority amount cfgKeyPtr bump s) := by
  unfold RewardModule.tokenBurnSigned
  refine step_link (agnostic_stackAlloc _) fun b _ hAl => ?_
  have h344 : (344 : UInt64).toNat = 344 := rfl
  obtain ⟨_, hbHi, e0⟩ := stackAlloc_ok_auto (n := 344) (by decide) (by omega) hAl
  have h64 := stack_hi_lt64
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have hD256 := add_nat_of (b := b) (c := 256) 256 (by omega)
  have hM40 := add_nat_of (b := b) (c := 40) 40 (by omega)
  have hM56 := add_nat_of (b := b + 40) (c := 16) 16 (by omega)
  have hM72 := add_nat_of (b := b + 40) (c := 32) 32 (by omega)
  have hI88 := add_nat_of (b := b) (c := 88) 88 (by omega)
  have hI144 := add_nat_of (b := b + 88) (c := 56) 56 (by omega)
  have hI200 := add_nat_of (b := b + 88) (c := 112) 112 (by omega)
  have hS272 := add_nat_of (b := b) (c := 272) 272 (by omega)
  refine step_link (agnostic_storeU8 _ _ _) fun _ _ h0 => ?_
  have e1 := abv_trans e0 (abv_storeU8 0 (by omega) h0)
  refine step_link (agnostic_storeU64 _ _ _) fun _ _ h1 => ?_
  have e2 := abv_trans e1 (abv_storeU64 1 (by omega) h1)
  refine step_link (agnostic_writeMeta _ _ _ _) fun _ _ h2 => ?_
  have e3 := abv_trans e2 (abv_writeMeta (by omega) h2)
  refine step_link (agnostic_writeMeta _ _ _ _) fun _ _ h3 => ?_
  have e4 := abv_trans e3 (abv_writeMeta (by omega) h3)
  refine step_link (agnostic_writeMeta _ _ _ _) fun _ _ h4 => ?_
  have e5 := abv_trans e4 (abv_writeMeta (by omega) h4)
  refine step_link (agnostic_writeAccountInfo _ _) fun _ _ h5 => ?_
  have e6 := abv_trans e5 (abv_writeInfo (by omega) h5)
  refine step_link (agnostic_writeAccountInfo _ _) fun _ _ h6 => ?_
  have e7 := abv_trans e6 (abv_writeInfo (by omega) h6)
  refine step_link (agnostic_writeAccountInfo _ _) fun _ _ h7 => ?_
  have e8 := abv_trans e7 (abv_writeInfo (by omega) h7)
  refine step_link (agnostic_writeInstruction _ _ _ _ _ _) fun _ sIx hIx => ?_
  obtain ⟨hRdIx, eIx⟩ := abv_writeIx (by omega) hIx
  have e9 := abv_trans e8 eIx
  refine step_link (agnostic_writePdaSigner3 _ _ _ _) fun signersArr sPre hPda => ?_
  obtain ⟨hOutPda, ePda⟩ := writePdaSigner3_outside (by omega) hPda
  have e10 := abv_trans e9 ePda
  have hRd : sPre.readU64 b = AccountView.keyPtr tokProg := by
    have hEq := readU64_eq_of_memEqRange (s1 := sPre) (s2 := sIx) (a := b) (by omega) fun x hx =>
      hOutPda x fun hin => by
        unfold inSpan at hx
        have : (8 : UInt64).toNat = 8 := rfl
        have := hin.1
        omega
    rw [hEq, hRdIx]
  have hKeyNe : readPubkey sPre (sPre.readU64 b) ≠ coreProgId := by
    rw [hRd]
    change accKey sPre tokProg ≠ coreProgId
    rw [key_eq_abv tokProg hTokLo hTokNW e10.2.2.2]
    exact hNe
  exact bind_link_eq
    (sysInvokeSignedC_link_eq (e10.2.1.trans hDef) (e10.2.2.1.trans hNil) hKeyNe)
    fun rc t _ => agnostic_require (rc == 0) rc t _ _

end Percolator.Verify.TypedRewardLinkedCpiEq2

#print axioms Percolator.Verify.TypedRewardLinkedCpiEq2.tokenTransferCheckedSigned_link_eq
#print axioms Percolator.Verify.TypedRewardLinkedCpiEq2.tokenBurnSigned_link_eq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedCpiEq2."
