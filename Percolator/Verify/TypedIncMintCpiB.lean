import Percolator.Verify.TypedIncMintCpiH

/-! # Compiled SPL Token `MintTo` (Op 7) Core Post-State & Footprint Spec -/

namespace Percolator.Verify.TypedIncMintCpiB

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs
open Percolator.Verify.TypedIncMintCpiA Percolator.Verify.TypedIncMintCpiH

export Percolator.Verify.TypedIncMintCpiH (SplMintToFootprint)

theorem mirrorExecMintTo_ok {tokProg accs3Ptr mint dest auth amount signersPtr : UInt64}
    {sA s0 sPost : SvmState}
    (hHand : sA.cpiHandler = defaultCpiHandler)
    (hCid : sA.callerProgramId = s0.callerProgramId)
    (hPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hSpLo : 272 ≤ sA.stackSp.toNat) (hSpHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hAcc0 : sA.readU64 accs3Ptr = mint) (hAcc1 : sA.readU64 (accs3Ptr + 8) = dest)
    (hAcc2 : sA.readU64 (accs3Ptr + 16) = auth)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthNW : auth.toNat + 88 < 2 ^ 64)
    (hDisjMD : spansDisjoint mint 170 dest 253)
    (hOk : mirrorExecMintTo tokProg accs3Ptr amount signersPtr sA = .ok () sPost) :
    accOwner s0 mint = splTokenProgId ∧ accOwner s0 dest = splTokenProgId ∧
    s0.readU64 (mint + ABI.accDataLenOffset) = 82 ∧ s0.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    sPost.readU64 (mint + ABI.accDataLenOffset) = 82 ∧ sPost.readU64 (dest + ABI.accDataLenOffset) = 165 ∧
    accOwner sPost mint = splTokenProgId ∧ accOwner sPost dest = splTokenProgId ∧
    accCallerWritable s0 mint = true ∧ accCallerWritable s0 dest = true ∧
    s0.readU32 (AccountView.dataPtr mint) = 1 ∧
    readPubkey s0 (AccountView.dataPtr mint + 4) = accKey s0 auth ∧
    s0.mem (AccountView.dataPtr mint + 45) = 1 ∧
    readPubkey s0 (AccountView.dataPtr dest) = accKey s0 mint ∧
    s0.mem (AccountView.dataPtr dest + 108) = 1 ∧
    (s0.readU64 (AccountView.dataPtr mint + 36)).toNat + amount.toNat < 2 ^ 64 ∧
    (s0.readU64 (AccountView.dataPtr dest + 64)).toNat + amount.toNat < 2 ^ 64 ∧
    sPost.readU64 (AccountView.dataPtr mint + 36) = s0.readU64 (AccountView.dataPtr mint + 36) + amount ∧
    sPost.readU64 (AccountView.dataPtr dest + 64) = s0.readU64 (AccountView.dataPtr dest + 64) + amount ∧
    ((∀ a ∈ [mint, dest, auth], accKey s0 a = accKey s0 auth → accCallerSigner s0 a = false) →
      ∃ sPrep : SvmState,
        (∀ x, ¬ inSpanNat (sA.stackSp - 272) 272 x → sPrep.mem x = sA.mem x) ∧
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x) ∧
        cpiSignedBySeeds sPrep.mem s0.callerProgramId (AccountView.keyPtr auth) signersPtr 1 = true) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplMintToFootprint mint dest x → sPost.mem x = s0.mem x) := by
  obtain ⟨hKTok, -, -⟩ := acc_hdr_ptrs hTokNW
  obtain ⟨hKM, hOM, hLM⟩ := acc_hdr_ptrs (a := mint) (by omega)
  obtain ⟨-, hOD, hLD⟩ := acc_hdr_ptrs (a := dest) (by omega)
  obtain ⟨hKA, -, -⟩ := acc_hdr_ptrs hAuthNW
  have hTokKeyA : accKey sA tokProg = splTokenProgId :=
    (pk_eq_abv (AccountView.keyPtr tokProg) (by omega) (by omega) hAbvA).trans hTokId
  obtain ⟨sPrep, proposedMem, hPrepOut, hPrepAbvA, _, _, hPrepCid, _, hPrepPriv, _, _, _, _,
    hInvProg, hInvDP, hInvDL, hOp7, hAmt, hInvInfos,
    ⟨_, hInvMLen, hMPtrNe0, hMetaRead0, hMetaRead1, hMetaRead2⟩, hProgSpl, hDefCall, hMemPost⟩ :=
    mirrorExecMintTo_prelude hHand hSpLo hSpHi hAcc0 hAcc1 hAcc2 hTokLo hTokNW hTokKeyA
      hMintLo (by omega) hDstLo (by omega) hAuthLo hAuthNW hOk
  have hPrepAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x :=
    fun x hx => (hPrepAbvA x hx).trans (hAbvA x hx)
  obtain ⟨iDst', iAuth', hDstOr, hAuthOr, _, hAuthKey, hResolved⟩ :=
    resolveDefaultCpiInfos_metas3_any sPrep.mem _ _ _ _ hInvInfos hInvMLen hMPtrNe0
      (by
        rw [hMetaRead0]
        exact memEq32_self sPrep.mem _)
      (by
        rw [hMetaRead1]
        exact memEq32_self sPrep.mem _)
      (by
        rw [hMetaRead2]
        exact memEq32_self sPrep.mem _)
  obtain ⟨hW0, hW1, hS2, hOm, hOd, hSm, hSd, hMi, hMa, hAu', hDi, hDm, hSupNo, hDstNo, hPropEq⟩ :=
    defaultCpi_mintTo_elim hProgSpl hInvDL (hInvDP ▸ hOp7) (hInvDP ▸ hAmt) hResolved hDefCall
  have hDstEqInfo : iDst' = tcInfo sA (sA.stackSp - 272 + 144) dest := by
    rcases hDstOr with hEq | hEq
    · rw [hEq] at hSd
      rw [hSm] at hSd
      cases hSd
    · exact hEq
  subst hDstEqInfo
  have hAu : memEq32 sPrep.mem (AccountView.dataPtr mint + 4) (AccountView.keyPtr auth) = true :=
    memEq32_trans sPrep.mem _ iAuth'.keyPtr _ hAu' hAuthKey
  have hPDm := dataPtr_toNat_of_lt (a := mint) (by omega)
  have hPDd := dataPtr_toNat_of_lt (a := dest) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hM36 : (AccountView.dataPtr mint + 36).toNat = mint.toNat + 124 := by
    have : (36 : UInt64).toNat = 36 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPDm, this]
  have hD64 : (AccountView.dataPtr dest + 64).toNat = dest.toNat + 152 := by
    have : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPDd, this]
  have hSupEq : memReadU64 sPrep.mem (AccountView.dataPtr mint + 36) = s0.readU64 (AccountView.dataPtr mint + 36) := by
    rw [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hPrepAbv x (by
      unfold inSpan at hx
      omega)
  have hDstEq : memReadU64 sPrep.mem (AccountView.dataPtr dest + 64) = s0.readU64 (AccountView.dataPtr dest + 64) := by
    rw [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hPrepAbv x (by
      unfold inSpan at hx
      omega)
  have hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplMintToFootprint mint dest x → sPost.mem x = s0.mem x := by
    intro x hx hNot
    have hPropX : proposedMem x = sPrep.mem x := by
      rw [hPropEq, memWriteU64_outside _ _ _ _ (by omega) (fun h => hNot (Or.inr h)),
        memWriteU64_outside _ _ _ _ (by omega) (fun h => hNot (Or.inl h))]
    rw [hMemPost x, hPropX]
    split
    · exact hPrepAbv x hx
    · exact hPrepAbv x hx
  have hLenMint : s0.readU64 (mint + ABI.accDataLenOffset) = 82 :=
    (readU64_eq_of_memEqRange (by omega) fun x hx => (hAbvA x (by
      unfold inSpan at hx
      omega)).symm).trans hSm
  have hLenDest : s0.readU64 (dest + ABI.accDataLenOffset) = 165 :=
    (readU64_eq_of_memEqRange (by omega) fun x hx => (hAbvA x (by
      unfold inSpan at hx
      omega)).symm).trans hSd
  have hOwnMint : accOwner s0 mint = splTokenProgId := by
    have hEq := (memEq32_iff_readPubkey sPrep _ _).mp hOm
    rw [hInvProg] at hEq
    exact (pk_eq_abv _ (by omega) (by omega) hPrepAbv).symm.trans
      (hEq.trans ((pk_eq_abv _ (by omega) (by omega) hPrepAbv).trans hTokId))
  have hOwnDest : accOwner s0 dest = splTokenProgId := by
    have hEq := (memEq32_iff_readPubkey sPrep _ _).mp hOd
    rw [hInvProg] at hEq
    exact (pk_eq_abv _ (by omega) (by omega) hPrepAbv).symm.trans
      (hEq.trans ((pk_eq_abv _ (by omega) (by omega) hPrepAbv).trans hTokId))
  have hWM : accCallerWritable s0 mint = true := by
    have hW := writable_nz_of_cpi hW0
    change (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem
      (tcInfo sA (sA.stackSp - 272 + 88) mint)).2 = true at hW
    rw [hPrepPriv, hPriv, cpiCallerPrivileges_eq_accCaller (s0 := s0) (sPrep := sPrep) (acc := mint)
      (info := tcInfo sA (sA.stackSp - 272 + 88) mint) rfl rfl hMintLo (by omega) hPrepAbv] at hW
    exact hW
  have hWD : accCallerWritable s0 dest = true := by
    have hW := writable_nz_of_cpi hW1
    change (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem
      (tcInfo sA (sA.stackSp - 272 + 144) dest)).2 = true at hW
    rw [hPrepPriv, hPriv, cpiCallerPrivileges_eq_accCaller (s0 := s0) (sPrep := sPrep) (acc := dest)
      (info := tcInfo sA (sA.stackSp - 272 + 144) dest) rfl rfl hDstLo (by omega) hPrepAbv] at hW
    exact hW
  have h170 : (170 : UInt64).toNat = 170 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have hDisjPts : spansDisjoint (AccountView.dataPtr mint + 36) 8 (AccountView.dataPtr dest + 64) 8 := by
    unfold spansDisjoint at hDisjMD ⊢
    rcases hDisjMD with h | h
    · left
      omega
    · right
      omega
  have hPostSup : sPost.readU64 (AccountView.dataPtr mint + 36) =
      s0.readU64 (AccountView.dataPtr mint + 36) + amount := by
    have hWr : ∀ x, inSpan (AccountView.dataPtr mint + 36) 8 x → sPost.mem x = proposedMem x := fun x hx => by
      have hWm := cpiMetaAllowsWrite_of_calleeWritable sPrep.mem _ 0 _ hW0
      have hSub : x - AccountView.dataPtr mint < 82 := UInt64.lt_iff_toNat_lt.mpr (by
        unfold inSpan at hx
        rw [u64_sub_toNat_noWrap (by omega)]
        have : (82 : UInt64).toNat = 82 := rfl
        omega)
      rw [hMemPost x, cpiAddrWritable_mono_mode _ _ _ _ _ (cpiAddrWritable_of_owned_data sPrep.mem proposedMem _
        (tcInfo sA (sA.stackSp - 272 + 88) mint) x (by
          rw [hInvInfos]
          exact List.mem_cons_self) hWm hOm (by
          rw [hSm]
          decide) (by
          rw [hSm]
          decide) (by
          rw [hSm]
          exact hSub))]
      rfl
    rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := { sPost with mem := proposedMem }) (by omega) hWr]
    change memReadU64 proposedMem (AccountView.dataPtr mint + 36) = _
    rw [hPropEq, ← hSupEq, memReadU64_writeU64_disjoint _ _ _ _ (by omega) (by omega)
      (spansDisjoint_symm hDisjPts), memReadU64_writeU64_same]
  have hPostDst : sPost.readU64 (AccountView.dataPtr dest + 64) =
      s0.readU64 (AccountView.dataPtr dest + 64) + amount := by
    have hWr : ∀ x, inSpan (AccountView.dataPtr dest + 64) 8 x → sPost.mem x = proposedMem x := fun x hx => by
      have hWd := cpiMetaAllowsWrite_of_calleeWritable sPrep.mem _ 1 _ hW1
      have hSub : x - AccountView.dataPtr dest < 165 := UInt64.lt_iff_toNat_lt.mpr (by
        unfold inSpan at hx
        rw [u64_sub_toNat_noWrap (by omega)]
        have : (165 : UInt64).toNat = 165 := rfl
        omega)
      rw [hMemPost x, cpiAddrWritable_mono_mode _ _ _ _ _ (cpiAddrWritable_of_owned_data sPrep.mem proposedMem _
        (tcInfo sA (sA.stackSp - 272 + 144) dest) x (by
          rw [hInvInfos]
          exact List.mem_cons_of_mem _ List.mem_cons_self) hWd hOd (by
          rw [hSd]
          decide) (by
          rw [hSd]
          decide) (by
          rw [hSd]
          exact hSub))]
      rfl
    rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := { sPost with mem := proposedMem }) (by omega) hWr]
    change memReadU64 proposedMem (AccountView.dataPtr dest + 64) = _
    rw [hPropEq, ← hDstEq, memReadU64_writeU64_same]
  have hHdrEq : ∀ (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
      (acc = mint ∨ acc = dest) →
      sPost.readU64 (acc + ABI.accDataLenOffset) = s0.readU64 (acc + ABI.accDataLenOffset) ∧
      accOwner sPost acc = accOwner s0 acc := fun acc hLo hNW hMD => by
    obtain ⟨-, hOA, hLA⟩ := acc_hdr_ptrs hNW
    have hNoH : ∀ x, acc.toNat ≤ x.toNat → x.toNat < acc.toNat + 88 → sPost.mem x = s0.mem x := fun x hx1 hx2 =>
      hFr x (by omega) (fun hF => by
        unfold spansDisjoint at hDisjMD
        rcases hF with hM | hD
        · unfold inSpan at hM
          rcases hMD with rfl | rfl
          · omega
          · rcases hDisjMD with h | h
            · omega
            · omega
        · unfold inSpan at hD
          rcases hMD with rfl | rfl
          · rcases hDisjMD with h | h
            · omega
            · omega
          · omega)
    exact ⟨readU64_eq_of_memEqRange (by omega) fun x hx => hNoH x (by
        unfold inSpan at hx
        omega) (by
        unfold inSpan at hx
        omega),
      readPk_eq_of_mem_agree (by omega) fun x hx1 hx2 => hNoH x (by omega) (by omega)⟩
  have hM4 : (AccountView.dataPtr mint + 4).toNat = mint.toNat + 92 := by
    have : (4 : UInt64).toNat = 4 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPDm, this]
  have hM45 : (AccountView.dataPtr mint + 45).toNat = mint.toNat + 133 := by
    have : (45 : UInt64).toNat = 45 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPDm, this]
  have hD108 : (AccountView.dataPtr dest + 108).toNat = dest.toNat + 196 := by
    have : (108 : UInt64).toNat = 108 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPDd, this]
  refine ⟨hOwnMint, hOwnDest, hLenMint, hLenDest, (hHdrEq mint hMintLo (by omega) (Or.inl rfl)).1.trans hLenMint,
    (hHdrEq dest hDstLo (by omega) (Or.inr rfl)).1.trans hLenDest,
    (hHdrEq mint hMintLo (by omega) (Or.inl rfl)).2.trans hOwnMint,
    (hHdrEq dest hDstLo (by omega) (Or.inr rfl)).2.trans hOwnDest,
    hWM, hWD, ?_, ?_, (hPrepAbv _ (by omega)).symm.trans hMi, ?_,
    (hPrepAbv _ (by omega)).symm.trans hDi, hSupEq ▸ hSupNo, hDstEq ▸ hDstNo, hPostSup, hPostDst, ?_, hFr⟩
  · have hb : ∀ k : UInt64, k.toNat < 4 →
        s0.mem (AccountView.dataPtr mint + k) = sPrep.mem (AccountView.dataPtr mint + k) :=
      fun k hk => (hPrepAbv _ (by
        rw [u64_add_toNat_noWrap (by omega), hPDm]
        omega)).symm
    have h32 : s0.readU32 (AccountView.dataPtr mint) = sPrep.readU32 (AccountView.dataPtr mint) := by
      unfold SvmState.readU32
      rw [show s0.mem (AccountView.dataPtr mint) = sPrep.mem (AccountView.dataPtr mint) from
            (hPrepAbv _ (by omega)).symm,
        hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
    exact h32.trans hMa
  · have hAu' : readPubkey sPrep (AccountView.dataPtr mint + 4) = readPubkey sPrep (AccountView.keyPtr auth) :=
      (memEq32_iff_readPubkey sPrep _ _).mp hAu
    exact (pk_eq_abv _ (by omega) (by omega) hPrepAbv).symm.trans
      (hAu'.trans (pk_eq_abv _ (by omega) (by omega) hPrepAbv))
  · have hDm' : readPubkey sPrep (AccountView.dataPtr dest) = readPubkey sPrep (AccountView.keyPtr mint) :=
      (memEq32_iff_readPubkey sPrep _ _).mp hDm
    exact (pk_eq_abv _ (by omega) (by omega) hPrepAbv).symm.trans
      (hDm'.trans (pk_eq_abv _ (by omega) (by omega) hPrepAbv))
  · intro hNS
    have checkAuth : ∀ (acc : AccountView) (p : Ptr),
        acc ∈ [mint, dest, auth] → ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
        iAuth' = tcInfo sA p acc →
        ∃ sPrep : SvmState,
          (∀ x, ¬ inSpanNat (sA.stackSp - 272) 272 x → sPrep.mem x = sA.mem x) ∧
          (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x) ∧
          cpiSignedBySeeds sPrep.mem s0.callerProgramId (AccountView.keyPtr auth) signersPtr 1 = true := by
      intro acc p hAccMem hAccLo hAccNW hEqInfo
      subst hEqInfo
      obtain ⟨hKAcc, -, -⟩ := acc_hdr_ptrs hAccNW
      have hKeyEq : accKey s0 acc = accKey s0 auth := by
        have hEqPub := (memEq32_iff_readPubkey sPrep _ _).mp hAuthKey
        change readPubkey sPrep (AccountView.keyPtr acc) = readPubkey sPrep (AccountView.keyPtr auth) at hEqPub
        exact (pk_eq_abv _ (by omega) (by omega) hPrepAbv).symm.trans
          (hEqPub.trans (pk_eq_abv _ (by omega) (by omega) hPrepAbv))
      have hNS' : (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem
          (tcInfo sA p acc)).1 = false := by
        rw [hPrepPriv, hPriv, cpiCallerPrivileges_eq_accCaller (s0 := s0) (sPrep := sPrep) (acc := acc)
          (info := tcInfo sA p acc) rfl rfl hAccLo (by omega) hPrepAbv]
        exact hNS acc hAccMem hKeyEq
      have hSigned := signedBySeeds_of_cpi_nonSigner hNS' hS2
      change cpiSignedBySeeds sPrep.mem sPrep.callerProgramId (AccountView.keyPtr acc) _ _ = true at hSigned
      rw [hPrepCid, hCid,
        cpiSignedBySeeds_congr_keyPtr sPrep.mem s0.callerProgramId
          (AccountView.keyPtr acc) (AccountView.keyPtr auth) _ _ hAuthKey] at hSigned
      exact ⟨sPrep, hPrepOut, hPrepAbv, hSigned⟩
    rcases hAuthOr with hEq | hEq | hEq
    · exact checkAuth mint (sA.stackSp - 272 + 88) (by simp) hMintLo (by omega) hEq
    · exact checkAuth dest (sA.stackSp - 272 + 144) (by simp) hDstLo (by omega) hEq
    · exact checkAuth auth (sA.stackSp - 272 + 200) (by simp) hAuthLo (by omega) hEq

end Percolator.Verify.TypedIncMintCpiB

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncMintCpiB."
