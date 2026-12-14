import Percolator.Verify.TypedIncMintExec

/-! # Constructive SPL Token `MintTo` (Op 7) CPI Data-Length & Allocation-Budget Proof -/

namespace Percolator.Verify.TypedIncMintLens

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs
open Percolator.Verify.TypedIncMintCpiA Percolator.Verify.TypedIncMintCpiH
open Percolator.Verify.TypedIncPdaSign Percolator.Verify.TypedIncMintPrep
open Percolator.Verify.TypedIncMintExec

theorem defaultCpi_mintTo_lens_and_inc {sPrep s0 : SvmState} {b mint dest auth amount : UInt64}
    (hBNW : b.toNat + 272 ≤ STACK_MEM_HI.toNat)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 < 2 ^ 64)
    (hDisjMD : spansDisjoint mint 170 dest 253)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x)
    (hSm : s0.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hSd : s0.readU64 (dest + ABI.accDataLenOffset) = 165)
    (inv : CpiInvocation)
    (hInvInfos : inv.infos = [tcInfo s0 (b + 88) mint, tcInfo s0 (b + 144) dest, tcInfo s0 (b + 200) auth])
    (hInfoLenM : memReadU64 sPrep.mem (b + 88 + 16) = 82)
    (hInfoLenD : memReadU64 sPrep.mem (b + 144 + 16) = 165)
    (hMAW2 : cpiMetaAllowsWrite sPrep.mem inv (tcInfo s0 (b + 200) auth) = false) :
    let propMem := memWriteU64
      (memWriteU64 sPrep.mem (AccountView.dataPtr mint + 36)
        (memReadU64 sPrep.mem (AccountView.dataPtr mint + 36) + amount))
      (AccountView.dataPtr dest + 64)
      (memReadU64 sPrep.mem (AccountView.dataPtr dest + 64) + amount)
    cpiDataLensValid sPrep.mem propMem inv inv.infos = true ∧
    cpiTotalDataIncrease sPrep.mem propMem inv inv.infos = 0 := by
  intro propMem
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hPDm := dataPtr_toNat_of_lt (a := mint) (by omega)
  have hPDd := dataPtr_toNat_of_lt (a := dest) (by omega)
  have hM36 : (AccountView.dataPtr mint + 36).toNat = mint.toNat + 124 := by
    have : (36 : UInt64).toNat = 36 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPDm, this]
  have hD64 : (AccountView.dataPtr dest + 64).toNat = dest.toNat + 152 := by
    have : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPDd, this]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h170 : (170 : UInt64).toNat = 170 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have hPropKeep : ∀ p : UInt64, p.toNat + 8 ≤ 2 ^ 64 →
      spansDisjoint p 8 (AccountView.dataPtr mint + 36) 8 →
      spansDisjoint p 8 (AccountView.dataPtr dest + 64) 8 →
      memReadU64 propMem p = memReadU64 sPrep.mem p := fun p hP8 hD1 hD2 => by
    have hEq : ∀ x, inSpan p 8 x → propMem x = sPrep.mem x := fun x hx => by
      show (memWriteU64 _ _ _ x) = _
      rw [memWriteU64_outside _ _ _ _ (by omega) fun hin => by
          unfold inSpan at hx hin
          rcases hD2 with h | h
          · omega
          · omega,
        memWriteU64_outside _ _ _ _ (by omega) fun hin => by
          unfold inSpan at hx hin
          rcases hD1 with h | h
          · omega
          · omega]
    exact readU64_eq_of_memEqRange (s1 := { sPrep with mem := propMem }) (s2 := sPrep) hP8 hEq
  have hStackDisj : ∀ p : UInt64, p.toNat + 8 ≤ STACK_MEM_HI.toNat →
      spansDisjoint p 8 (AccountView.dataPtr mint + 36) 8 ∧
      spansDisjoint p 8 (AccountView.dataPtr dest + 64) 8 := fun p hp =>
    ⟨Or.inl (by omega), Or.inl (by omega)⟩
  have oL : ABI.accLamportsOffset.toNat = 72 := rfl
  have hLenDisjM : spansDisjoint (mint + ABI.accLamportsOffset + 8) 8 (AccountView.dataPtr mint + 36) 8 ∧
      spansDisjoint (mint + ABI.accLamportsOffset + 8) 8 (AccountView.dataPtr dest + 64) 8 := by
    have h72 : (mint + ABI.accLamportsOffset).toNat = mint.toNat + 72 := u64_add_toNat_noWrap (by omega)
    have h80 : (mint + ABI.accLamportsOffset + 8).toNat = mint.toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h72, h8]
    exact ⟨Or.inl (by omega), by
      rcases hDisjMD with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)⟩
  have hLenDisjD : spansDisjoint (dest + ABI.accLamportsOffset + 8) 8 (AccountView.dataPtr mint + 36) 8 ∧
      spansDisjoint (dest + ABI.accLamportsOffset + 8) 8 (AccountView.dataPtr dest + 64) 8 := by
    have h72 : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 := u64_add_toNat_noWrap (by omega)
    have h80 : (dest + ABI.accLamportsOffset + 8).toNat = dest.toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h72, h8]
    exact ⟨by
      rcases hDisjMD with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega), Or.inl (by omega)⟩
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h144 : (144 : UInt64).toNat = 144 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hB88Lo : (b + 88 + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    have h1 : (b + 88).toNat = b.toNat + 88 := u64_add_toNat_noWrap (by omega)
    have h2 : (b + 88 + 16).toNat = b.toNat + 88 + 16 := by
      rw [u64_add_toNat_noWrap (by omega), h1, h16]
    omega
  have hB144Lo : (b + 144 + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    have h1 : (b + 144).toNat = b.toNat + 144 := u64_add_toNat_noWrap (by omega)
    have h2 : (b + 144 + 16).toNat = b.toNat + 144 + 16 := by
      rw [u64_add_toNat_noWrap (by omega), h1, h16]
    omega
  have hB88 := hStackDisj (b + 88 + 16) hB88Lo
  have hB144 := hStackDisj (b + 144 + 16) hB144Lo
  have hSlotLenM : memReadU64 sPrep.mem (mint + ABI.accLamportsOffset + 8) = 82 := by
    rw [u64_add_assoc, show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl]
    have hO : ABI.accDataLenOffset.toNat = 80 := rfl
    have hP : (mint + ABI.accDataLenOffset).toNat = mint.toNat + 80 := u64_add_toNat_noWrap (by omega)
    exact (u64_eq_abv _ (by omega) (by omega) hAbv).trans hSm
  have hSlotLenD : memReadU64 sPrep.mem (dest + ABI.accLamportsOffset + 8) = 165 := by
    rw [u64_add_assoc, show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl]
    have hO : ABI.accDataLenOffset.toNat = 80 := rfl
    have hP : (dest + ABI.accDataLenOffset).toNat = dest.toNat + 80 := u64_add_toNat_noWrap (by omega)
    exact (u64_eq_abv _ (by omega) (by omega) hAbv).trans hSd
  have hPM1 : memReadU64 propMem (b + 88 + 16) = 82 :=
    (hPropKeep _ (by omega) hB88.1 hB88.2).trans hInfoLenM
  have hPM2 : memReadU64 propMem (b + 144 + 16) = 165 :=
    (hPropKeep _ (by omega) hB144.1 hB144.2).trans hInfoLenD
  have hPS1 : memReadU64 propMem (mint + ABI.accLamportsOffset + 8) = 82 := by
    have h72 : (mint + ABI.accLamportsOffset).toNat = mint.toNat + 72 := u64_add_toNat_noWrap (by omega)
    have h80 : (mint + ABI.accLamportsOffset + 8).toNat = mint.toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h72, h8]
    exact (hPropKeep _ (by omega) hLenDisjM.1 hLenDisjM.2).trans hSlotLenM
  have hPS2 : memReadU64 propMem (dest + ABI.accLamportsOffset + 8) = 165 := by
    have h72 : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 := u64_add_toNat_noWrap (by omega)
    have h80 : (dest + ABI.accLamportsOffset + 8).toNat = dest.toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h72, h8]
    exact (hPropKeep _ (by omega) hLenDisjD.1 hLenDisjD.2).trans hSlotLenD
  refine ⟨?_, ?_⟩
  · unfold cpiDataLensValid
    simp only [hInvInfos, List.all_cons, List.all_nil, hMAW2, Bool.not_false, Bool.true_or, ↓reduceIte,
      tcInfo, hSm, hSd, hSlotLenM, hSlotLenD, hPM1, hPM2, hPS1, hPS2,
      show ((82 : UInt64) == 82) = true by decide, show ((165 : UInt64) == 165) = true by decide,
      show decide ((82 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN) = true by decide,
      show decide ((165 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN) = true by decide,
      show decide ((82 : UInt64).toNat ≤ (82 : UInt64).toNat + MAX_PERMITTED_DATA_INCREASE.toNat) = true by decide,
      show decide ((165 : UInt64).toNat ≤ (165 : UInt64).toNat + MAX_PERMITTED_DATA_INCREASE.toNat) = true by decide,
      Bool.and_true, ite_self]
  · rw [hInvInfos]
    simp only [cpiTotalDataIncrease, hMAW2, Bool.not_false, Bool.true_or, ↓reduceIte, tcInfo,
      hSm, hSd, hPM1, hPM2, show ¬ ((82 : UInt64) > 82) by decide,
      show ¬ ((165 : UInt64) > 165) by decide, ite_self]
    rfl

theorem mirrorWritePdaSigner3_total (sbuf : Ptr) (tagU32 : UInt32) (keySeedPtr : Ptr)
    (bump : UInt8) (s : SvmState) :
    ∃ s', mirrorWritePdaSigner3 sbuf tagU32 keySeedPtr bump s = .ok (sbuf + 56) s' ∧
      s'.cpiBaselineMem = s.cpiBaselineMem ∧ s'.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold mirrorWritePdaSigner3 storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64
  exact ⟨_, rfl, rfl, rfl⟩

theorem pda3_step_cont {k : SolanaM Unit} {a keySeedPtr : Ptr} {tagU32 : UInt32} {bump : UInt8}
    {sA0 sA sPost : SvmState}
    (hPdaOk : mirrorWritePdaSigner3 (a + 24) tagU32 keySeedPtr bump sA0 = .ok (a + 24 + 56) sA)
    (hK : k sA = .ok () sPost) :
    (do
      storeU32 (a + 24) 0 tagU32
      storeU8 (a + 24) 4 bump
      storeU64 (a + 32) 0 (a + 24)
      storeU64 (a + 32) 8 4
      storeU64 (a + 32) 16 keySeedPtr
      storeU64 (a + 32) 24 32
      storeU64 (a + 32) 32 (a + 24 + 4)
      storeU64 (a + 32) 40 1
      storeU64 (a + 80) 0 (a + 32)
      storeU64 (a + 80) 8 3
      k) sA0 = .ok () sPost := by
  unfold mirrorWritePdaSigner3 at hPdaOk
  rw [show a + 24 + 8 = a + 32 by
    rw [u64_add_assoc]
    rfl, show a + 24 + 56 = a + 80 by
    rw [u64_add_assoc]
    rfl] at hPdaOk
  unfold storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64 at hPdaOk ⊢
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hPdaOk ⊢
  cases hPdaOk
  exact hK

theorem tokenMintToSigned_unfold (tokProg mint dest pdaAuth : AccountView)
    (amount : UInt64) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s0 : SvmState) :
    CPI.tokenMintToSigned tokProg mint dest pdaAuth amount tagU32 keySeedPtr bump s0 =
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
        mirrorExecMintTo tokProg sbuf amount (sbuf + 80)) s0 := rfl

theorem pda3_sA0_mem (s0 : SvmState) (a mint dest pdaAuth : UInt64)
    (hNW : a.toNat + 24 ≤ 2 ^ 64) :
    let s1 := { s0 with stackSp := a }
    let sA0 := ((s1.writeU64 a mint).writeU64 (a + 8) dest).writeU64 (a + 16) pdaAuth
    sA0.readU64 a = mint ∧ sA0.readU64 (a + 8) = dest ∧ sA0.readU64 (a + 16) = pdaAuth ∧
      ∀ x, ¬ inSpanNat a 24 x → sA0.mem x = s0.mem x := by
  intro s1 sA0
  have ha8 := ptr_add (b := a) 8 8 (by omega)
  have ha16 := ptr_add (b := a) 16 16 (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
  · rw [readU64_eq_of_memEqRange (s1 := sA0) (s2 := s1.writeU64 a mint) (by omega) fun x hx => by
        rw [mem_writeU64_outside_span _ _ x _ (by omega) (fun h => by
            unfold inSpan at hx h
            omega),
          mem_writeU64_outside_span _ _ x _ (by omega) (fun h => by
            unfold inSpan at hx h
            omega)],
      SvmState.readU64_writeU64_same]
  · rw [readU64_eq_of_memEqRange (s1 := sA0) (s2 := (s1.writeU64 a mint).writeU64 (a + 8) dest) (by omega)
        fun x hx => mem_writeU64_outside_span _ _ x _ (by omega) (fun h => by
          unfold inSpan at hx h
          omega),
      SvmState.readU64_writeU64_same]
  · exact SvmState.readU64_writeU64_same _ _ _
  · show sA0.mem x = s0.mem x
    rw [mem_writeU64_outside_span _ _ x _ (by omega) (fun h => hx ⟨by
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

end Percolator.Verify.TypedIncMintLens

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncMintLens."
