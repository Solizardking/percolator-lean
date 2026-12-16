import Percolator.Verify.AbstractIncMintCpiH
/-! # Compiled SPL Token `MintTo` (Op 7) Core Post-State & Footprint Spec -/
namespace Percolator.Verify.AbstractIncMintCpiB
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs
open Percolator.Verify.AbstractIncMintCpiA Percolator.Verify.AbstractIncMintCpiH
export Percolator.Verify.AbstractIncMintCpiH (SplMintToFootprint)
private theorem post_readU64 {sPrep sPost : SvmState} {proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    {idx : Nat} {info : CpiAccountInfo} {d p n : UInt64} {k : Nat}
    (hMemPost : ∀ a : UInt64, sPost.mem a =
      if cpiAddrWritable sPrep.mem proposedMem inv a (cpiModeOf sPrep inv) then proposedMem a else sPrep.mem a)
    (hMem : info ∈ inv.infos) (hW : cpiCalleeIsWritable sPrep.mem inv idx info = true)
    (hOwn : memEq32 sPrep.mem info.ownerPtr inv.progKeyPtr = true) (hD : info.dataPtr = d)
    (hLen : info.dataLen = n) (hk : n.toNat = k) (hNWLen : n.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hLenMax : n ≤ MAX_ACCOUNT_DATA_LEN) (hNW : p.toNat + 8 ≤ 2 ^ 64) (hLo : d.toNat ≤ p.toNat)
    (hHi : p.toNat + 8 ≤ d.toNat + k) : sPost.readU64 p = memReadU64 proposedMem p := by
  subst hD hLen
  have h8 : (8 : UInt64).toNat = 8 := rfl
  exact readU64_eq_of_memEqRange (s1 := sPost) (s2 := { sPost with mem := proposedMem }) hNW fun x hx => by
    unfold inSpan at hx
    rw [hMemPost x, cpiAddrWritable_mono_mode _ _ _ _ _ (cpiAddrWritable_of_owned_data sPrep.mem proposedMem _
      info x hMem (cpiMetaAllowsWrite_of_calleeWritable sPrep.mem _ idx _ hW) hOwn hNWLen hLenMax
      (UInt64.lt_iff_toNat_lt.mpr (by
        rw [u64_sub_toNat_noWrap (by omega)]
        omega)))]
    rfl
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
  have hKTok := keyPtr_toNat_of_lt (a := tokProg) (by omega)
  have hKM := keyPtr_toNat_of_lt (a := mint) (by omega)
  have hOM := ownerPtr_toNat_of_lt (a := mint) (by omega)
  have hLM := ptr_add (b := mint) ABI.accDataLenOffset 80 (by omega)
  have hOD := ownerPtr_toNat_of_lt (a := dest) (by omega)
  have hLD := ptr_add (b := dest) ABI.accDataLenOffset 80 (by omega)
  have hKA := keyPtr_toNat_of_lt (a := auth) (by omega)
  obtain ⟨sPrep, proposedMem, hPrepOut, hPrepAbvA, _, _, hPrepCid, _, hPrepPriv, _, _, _, _,
    hInvProg, hInvDP, hInvDL, hOp7, hAmt, hInvInfos,
    ⟨_, hInvMLen, hMPtrNe0, hMetaRead0, hMetaRead1, hMetaRead2⟩, hProgSpl, hDefCall, hMemPost⟩ :=
    mirrorExecMintTo_prelude hHand hSpLo hSpHi hAcc0 hAcc1 hAcc2 hTokLo hTokNW
      ((key_eq_abv tokProg hTokLo hTokNW hAbvA).trans hTokId)
      hMintLo (by omega) hDstLo (by omega) hAuthLo hAuthNW hOk
  have hPrepAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x :=
    fun x hx => (hPrepAbvA x hx).trans (hAbvA x hx)
  have hPrivS : sPrep.callerSlotPrivileges = s0.callerSlotPrivileges := hPrepPriv.trans hPriv
  obtain ⟨iDst', iAuth', hDstOr, hAuthOr, _, hAuthKey, hResolved⟩ :=
    resolveDefaultCpiInfos_metas3_any sPrep.mem _ _ _ _ hInvInfos hInvMLen hMPtrNe0
      (hMetaRead0 ▸ memEq32_self sPrep.mem _) (hMetaRead1 ▸ memEq32_self sPrep.mem _)
      (hMetaRead2 ▸ memEq32_self sPrep.mem _)
  obtain ⟨hW0, hW1, hS2, hOm, hOd, hSm, hSd, hMi, hMa, hAu', hDi, hDm, hSupNo, hDstNo, hPropEq⟩ :=
    defaultCpi_mintTo_elim hProgSpl hInvDL (hInvDP ▸ hOp7) (hInvDP ▸ hAmt) hResolved hDefCall
  obtain rfl : iDst' = tcInfo sA (sA.stackSp - 272 + 144) dest := hDstOr.resolve_left fun hEq => by
    rw [hEq, hSm] at hSd
    cases hSd
  have hPk : ∀ p q : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → ACC_MEM_LO.toNat ≤ q.toNat →
      q.toNat + 32 ≤ 2 ^ 64 → memEq32 sPrep.mem p q = true → readPubkey s0 p = readPubkey s0 q :=
    fun p q h1 h2 h3 h4 h => (pk_eq_abv p h1 h2 hPrepAbv).symm.trans
      (((memEq32_iff_readPubkey sPrep p q).mp h).trans (pk_eq_abv q h3 h4 hPrepAbv))
  have hPDm := dataPtr_toNat_of_lt (a := mint) (by omega)
  have hPDd := dataPtr_toNat_of_lt (a := dest) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hM36 := ptr_add (b := AccountView.dataPtr mint) 36 36 (by omega)
  have hD64 := ptr_add (b := AccountView.dataPtr dest) 64 64 (by omega)
  have hSupEq : memReadU64 sPrep.mem (AccountView.dataPtr mint + 36) = s0.readU64 (AccountView.dataPtr mint + 36) :=
    u64_eq_abv _ (by omega) (by omega) hPrepAbv
  have hDstEq : memReadU64 sPrep.mem (AccountView.dataPtr dest + 64) = s0.readU64 (AccountView.dataPtr dest + 64) :=
    u64_eq_abv _ (by omega) (by omega) hPrepAbv
  have hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplMintToFootprint mint dest x → sPost.mem x = s0.mem x := by
    intro x hx hNot
    have hPropX : proposedMem x = sPrep.mem x := by
      rw [hPropEq, memWriteU64_outside _ _ _ _ (by omega) (fun h => hNot (Or.inr h)),
        memWriteU64_outside _ _ _ _ (by omega) (fun h => hNot (Or.inl h))]
    rw [hMemPost x, hPropX, ite_self]
    exact hPrepAbv x hx
  have hLenMint : s0.readU64 (mint + ABI.accDataLenOffset) = 82 :=
    (u64_eq_abv _ (by omega) (by omega) fun x hx => (hAbvA x hx).symm).trans hSm
  have hLenDest : s0.readU64 (dest + ABI.accDataLenOffset) = 165 :=
    (u64_eq_abv _ (by omega) (by omega) fun x hx => (hAbvA x hx).symm).trans hSd
  have hOwnMint : accOwner s0 mint = splTokenProgId :=
    (hPk _ _ (by omega) (by omega) (by omega) (by omega) (hInvProg ▸ hOm)).trans hTokId
  have hOwnDest : accOwner s0 dest = splTokenProgId :=
    (hPk _ _ (by omega) (by omega) (by omega) (by omega) (hInvProg ▸ hOd)).trans hTokId
  have hDisj : mint.toNat + 170 ≤ dest.toNat ∨ dest.toNat + 253 ≤ mint.toNat := hDisjMD
  have hDisjPts : spansDisjoint (AccountView.dataPtr dest + 64) 8 (AccountView.dataPtr mint + 36) 8 := by
    unfold spansDisjoint
    omega
  have hPostSup : sPost.readU64 (AccountView.dataPtr mint + 36) =
      s0.readU64 (AccountView.dataPtr mint + 36) + amount := by
    rw [post_readU64 (d := AccountView.dataPtr mint) (k := 82) hMemPost (hInvInfos ▸ List.mem_cons_self) hW0 hOm
        rfl hSm rfl (by decide) (by decide)
        (by omega) (by omega) (by omega), hPropEq, ← hSupEq,
      memReadU64_writeU64_disjoint _ _ _ _ (by omega) (by omega) hDisjPts, memReadU64_writeU64_same]
  have hPostDst : sPost.readU64 (AccountView.dataPtr dest + 64) =
      s0.readU64 (AccountView.dataPtr dest + 64) + amount := by
    rw [post_readU64 (d := AccountView.dataPtr dest) (k := 165) hMemPost
        (hInvInfos ▸ List.mem_cons_of_mem _ List.mem_cons_self) hW1 hOd rfl hSd rfl
        (by decide) (by decide) (by omega) (by omega) (by omega), hPropEq, ← hDstEq, memReadU64_writeU64_same]
  have hNoH : ∀ x, mint.toNat ≤ x.toNat ∧ x.toNat < mint.toNat + 88 ∨
      dest.toNat ≤ x.toNat ∧ x.toNat < dest.toNat + 88 → sPost.mem x = s0.mem x := fun x hx =>
    hFr x (by omega) fun hF => by
      unfold SplMintToFootprint inSpan at hF
      omega
  have hM4 := ptr_add (b := AccountView.dataPtr mint) 4 4 (by omega)
  have hM45 := ptr_add (b := AccountView.dataPtr mint) 45 45 (by omega)
  have hD108 := ptr_add (b := AccountView.dataPtr dest) 108 108 (by omega)
  refine ⟨hOwnMint, hOwnDest, hLenMint, hLenDest,
    (readU64_eq_of_memEqRange (by omega) fun x hx => hNoH x (by
      unfold inSpan at hx
      omega)).trans hLenMint,
    (readU64_eq_of_memEqRange (by omega) fun x hx => hNoH x (by
      unfold inSpan at hx
      omega)).trans hLenDest,
    (readPk_eq_of_mem_agree (by omega) fun x h1 h2 => hNoH x (by omega)).trans hOwnMint,
    (readPk_eq_of_mem_agree (by omega) fun x h1 h2 => hNoH x (by omega)).trans hOwnDest,
    accCallerWritable_of_cpi (info := tcInfo sA (sA.stackSp - 272 + 88) mint) rfl rfl hMintLo (by omega) hPrepAbv
      (hPrivS ▸ writable_nz_of_cpi hW0),
    accCallerWritable_of_cpi (info := tcInfo sA (sA.stackSp - 272 + 144) dest) rfl rfl hDstLo (by omega) hPrepAbv
      (hPrivS ▸ writable_nz_of_cpi hW1),
    (u32_eq_abv _ (by omega) (by omega) hPrepAbv).symm.trans hMa,
    hPk _ _ (by omega) (by omega) (by omega) (by omega)
      (memEq32_trans sPrep.mem _ iAuth'.keyPtr (AccountView.keyPtr auth) hAu' hAuthKey),
    (hPrepAbv _ (by omega)).symm.trans hMi, hPk _ _ (by omega) (by omega) (by omega) (by omega) hDm,
    (hPrepAbv _ (by omega)).symm.trans hDi, hSupEq ▸ hSupNo, hDstEq ▸ hDstNo, hPostSup, hPostDst, fun hNS => ?_, hFr⟩
  obtain ⟨acc, p, hAccMem, hAccLo, hAccNW, rfl⟩ : ∃ acc p, acc ∈ [mint, dest, auth] ∧
      ACC_MEM_LO.toNat ≤ acc.toNat ∧ acc.toNat + 88 < 2 ^ 64 ∧ iAuth' = tcInfo sA p acc := by
    rcases hAuthOr with hEq | hEq | hEq
    · exact ⟨mint, _, by simp, hMintLo, by omega, hEq⟩
    · exact ⟨dest, _, by simp, hDstLo, by omega, hEq⟩
    · exact ⟨auth, _, by simp, hAuthLo, hAuthNW, hEq⟩
  have hKAcc := keyPtr_toNat_of_lt (a := acc) (by omega)
  have hSigned := signedBySeeds_of_cpi_nonSigner (inv := decodeCpiInvocation sPrep.mem _ _ 3 signersPtr 1 _ _ _)
    (hPrivS ▸ accCallerSigner_false_of_cpi (info := tcInfo sA p acc) rfl rfl hAccLo (by omega) hPrepAbv
      (hNS acc hAccMem (hPk _ _ (by omega) (by omega) (by omega) (by omega) hAuthKey))) hS2
  change cpiSignedBySeeds sPrep.mem sPrep.callerProgramId (AccountView.keyPtr acc) _ _ = true at hSigned
  rw [hPrepCid, hCid,
    cpiSignedBySeeds_congr_keyPtr sPrep.mem s0.callerProgramId
      (AccountView.keyPtr acc) (AccountView.keyPtr auth) _ _ hAuthKey] at hSigned
  exact ⟨sPrep, hPrepOut, hPrepAbv, hSigned⟩
end Percolator.Verify.AbstractIncMintCpiB
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncMintCpiB."
