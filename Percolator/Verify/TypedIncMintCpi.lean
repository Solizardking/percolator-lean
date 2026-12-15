import Percolator.Verify.TypedIncMintCpiB

/-!
# Compiled `CPI.tokenMintToSigned` Full State-Level Spec Over Authentic `defaultCpiHandler`

Wraps `TypedIncMintCpiB.mirrorExecMintTo_ok` with the 96-byte PDA signer stack frame of
`CPI.tokenMintToSigned` (`LeanSVM/CPI.lean:142`), giving `tokenMintToSigned_ok`.
-/

namespace Percolator.Verify.TypedIncMintCpi

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs
open Percolator.Verify.TypedIncMintCpiA Percolator.Verify.TypedIncMintCpiB

/-- **Compiled `CPI.tokenMintToSigned` Full State-Level Spec Over Authentic `defaultCpiHandler`**. -/
theorem tokenMintToSigned_ok {tokProg mint dest pdaAuth : AccountView}
    {amount : UInt64} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = defaultCpiHandler)
    (hSpLo : 368 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ pdaAuth.toNat) (hAuthNW : pdaAuth.toNat + 88 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hDisjMD : spansDisjoint mint 170 dest 253)
    (hOk : CPI.tokenMintToSigned tokProg mint dest pdaAuth amount tagU32 keySeedPtr bump s0 = .ok () sPost) :
    accOwner s0 mint = splTokenProgId ∧ accOwner s0 dest = splTokenProgId ∧
    s0.readU64 (mint + ABI.accDataLenOffset) = 82 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    sPost.readU64 (mint + ABI.accDataLenOffset) = 82 ∧ sPost.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    accOwner sPost mint = splTokenProgId ∧ accOwner sPost dest = splTokenProgId ∧
    accCallerWritable s0 mint = true ∧ accCallerWritable s0 dest = true ∧
    s0.readU32 (AccountView.dataPtr mint) = 1 ∧
    readPubkey s0 (AccountView.dataPtr mint + 4) = accKey s0 pdaAuth ∧
    s0.mem (AccountView.dataPtr mint + 45) = 1 ∧
    readPubkey s0 (AccountView.dataPtr dest) = accKey s0 mint ∧
    s0.mem (AccountView.dataPtr dest + 108) = 1 ∧
    (s0.readU64 (AccountView.dataPtr mint + 36)).toNat + amount.toNat < 2 ^ 64 ∧
    (s0.readU64 (AccountView.dataPtr dest + 64)).toNat + amount.toNat < 2 ^ 64 ∧
    sPost.readU64 (AccountView.dataPtr mint + 36) = s0.readU64 (AccountView.dataPtr mint + 36) + amount ∧
    sPost.readU64 (AccountView.dataPtr dest + 64) = s0.readU64 (AccountView.dataPtr dest + 64) + amount ∧
    ((∀ a ∈ [mint, dest, pdaAuth], accKey s0 a = accKey s0 pdaAuth → accCallerSigner s0 a = false) →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId =
        pubkeyToBytes (accKey s0 pdaAuth) ∧
      ConcreteIsOffCurvePda (accKey s0 pdaAuth)) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplMintToFootprint mint dest x → sPost.mem x = s0.mem x) := by
  have hDef : CPI.tokenMintToSigned tokProg mint dest pdaAuth amount tagU32 keySeedPtr bump =
      (do
        let sbuf ← stackAlloc 96
        storeU64 sbuf 0 mint
        storeU64 sbuf 8 dest
        storeU64 sbuf 16 pdaAuth
        storeU32 (sbuf + 24) 0 tagU32
        storeU8 (sbuf + 24) 4 bump
        storeU64 (sbuf + 32) 0 (sbuf + 24)
        storeU64 (sbuf + 32) 8 4
        storeU64 (sbuf + 32) 16 keySeedPtr
        storeU64 (sbuf + 32) 24 32
        storeU64 (sbuf + 32) 32 (sbuf + 24 + 4)
        storeU64 (sbuf + 32) 40 1
        storeU64 (sbuf + 80) 0 (sbuf + 32)
        storeU64 (sbuf + 80) 8 3
        mirrorExecMintTo tokProg sbuf amount (sbuf + 80)) := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, s1, hAlloc, hOk⟩
  have h96 : (96 : UInt64).toNat = 96 := rfl
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have ⟨hSb, hSbHi, hs1⟩ := stackAlloc_ok (n := 96) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, hW0, hOk⟩
  have hs2 := storeU64_ok_elim hW0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, hW1, hOk⟩
  have hs3 := storeU64_ok_elim hW1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sA0, hW2, hOk⟩
  have hsA0 := storeU64_ok_elim hW2
  have ha24 := ptr_add (b := a) 24 24 (by omega)
  rw [show a + 32 = a + 24 + 8 by
    rw [u64_add_assoc]
    rfl, show a + 80 = a + 24 + 56 by
    rw [u64_add_assoc]
    rfl] at hOk
  obtain ⟨sA, hASp, hAH, hAC, _, _, hAPriv, hPdaBuf, hPdaOut, hExec⟩ := pda3_stores_bind_ok (by omega) hOk
  have ha8 := ptr_add (b := a) 8 8 (by omega)
  have ha16 := ptr_add (b := a) 16 16 (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hS3 : sA0.readU64 a = mint ∧ sA0.readU64 (a + 8) = dest ∧ sA0.readU64 (a + 16) = pdaAuth ∧
      ∀ x, ¬ inSpanNat a 24 x → sA0.mem x = s1.mem x := by
    refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
    · rw [hsA0, hs3, hs2, u64_add_0,
        readU64_eq_of_memEqRange (s2 := s1.writeU64 a mint) (by omega) fun x hx => by
          rw [mem_writeU64_outside_span _ _ x _ (by omega) (fun h => by
              unfold inSpan at hx h
              omega),
            mem_writeU64_outside_span _ _ x _ (by omega) (fun h => by
              unfold inSpan at hx h
              omega)], SvmState.readU64_writeU64_same]
    · rw [hsA0, hs3, readU64_eq_of_memEqRange (s2 := s2.writeU64 (a + 8) dest) (by omega) fun x hx =>
        mem_writeU64_outside_span _ _ x _ (by omega) (fun h => by
          unfold inSpan at hx h
          omega), SvmState.readU64_writeU64_same]
    · rw [hsA0, SvmState.readU64_writeU64_same]
    · rw [hsA0, hs3, hs2, u64_add_0,
        mem_writeU64_outside_span _ _ x _ (by omega) (fun h => hx ⟨by
          unfold inSpan at h
          omega, by
          unfold inSpan at h
          omega⟩),
        mem_writeU64_outside_span _ _ x _ (by omega) (fun h => hx ⟨by
          unfold inSpan at h
          omega, by
          unfold inSpan at h
          omega⟩),
        mem_writeU64_outside_span _ _ x _ (by omega) (fun h => hx ⟨by
          unfold inSpan at h
          omega, by
          unfold inSpan at h
          omega⟩)]
  have hAOut : ∀ x, ¬ inSpanNat a 96 x → sA.mem x = s0.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => hx ⟨by
        unfold inSpanNat at hin
        omega, by
        unfold inSpanNat at hin
        omega⟩),
      hS3.2.2.2 x (fun hin => hx ⟨hin.1, by
        unfold inSpanNat at hin
        omega⟩), hs1]
  have hAbvA := stack_preserves_above_accLo (by omega) hAOut
  have hEq0 : ∀ p, p.toNat + 8 ≤ a.toNat + 24 → sA.readU64 p = sA0.readU64 p := fun p hp =>
    readU64_eq_of_memEqRange (by omega) fun x hx => hPdaOut x (fun hin => by
      unfold inSpan at hx
      unfold inSpanNat at hin
      omega)
  have hAEq : sA.cpiHandler = defaultCpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a := by
    rw [hAH, hAC, hAPriv, hASp, hsA0, hs3, hs2, hs1]
    exact ⟨hHand, rfl, rfl, rfl⟩
  have hASpLo : 272 ≤ sA.stackSp.toNat := by
    rw [hAEq.2.2.2]
    omega
  have hASpHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hAEq.2.2.2]
    omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, hAuth, hFr⟩ :=
    mirrorExecMintTo_ok hAEq.1 hAEq.2.1 hAEq.2.2.1 hASpLo hASpHi hAbvA
      ((hEq0 a (by omega)).trans hS3.1) ((hEq0 (a + 8) (by omega)).trans hS3.2.1)
      ((hEq0 (a + 16) (by omega)).trans hS3.2.2.1) hTokLo hTokNW hTokId hMintLo hMintNW
      hDstLo hDstNW hAuthLo hAuthNW hDisjMD hExec
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, ?_, hFr⟩
  intro hNS
  obtain ⟨sPrep, hPrepOut, hPrepAbv, hSigned⟩ := hAuth hNS
  have hBufHi : (a - 272).toNat + 272 = a.toNat := by
    have : (272 : UInt64).toNat = 272 := rfl
    rw [u64_sub_toNat_noWrap (by omega)]
    omega
  have hGeA : ∀ x, a.toNat ≤ x.toNat → sPrep.mem x = sA.mem x := fun x hx =>
    hPrepOut x (fun hin => by
      unfold inSpanNat at hin
      rw [hAEq.2.2.2] at hin
      omega)
  have h8k : ABI.accKeyOffset.toNat = 8 := rfl
  have hKAuth : (AccountView.keyPtr pdaAuth).toNat = pdaAuth.toNat + 8 := by
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), h8k]
  exact pda3_derive_from_buf (s := sPrep) (s0 := s0) (sbuf := a + 24) (by omega) (by omega)
    hSeedLo hSeedNW (by omega) (by omega) hPrepAbv
    (pda3Buf_transfer (by omega) (fun x hx => hGeA x (by
      unfold inSpanNat at hx
      omega)) hPdaBuf) hSigned

end Percolator.Verify.TypedIncMintCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncMintCpi."
