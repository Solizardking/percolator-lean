import Percolator.Verify.TypedIncMintPrep
import Percolator.Verify.TypedIncMintCpiH

/-! # Constructive SPL Token `MintTo` (Op 7) CPI Privileges & Handler Proof -/

namespace Percolator.Verify.TypedIncMintExec

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs
open Percolator.Verify.TypedIncMintCpiA Percolator.Verify.TypedIncMintCpiH
open Percolator.Verify.TypedIncPdaSign Percolator.Verify.TypedIncMintPrep

theorem memEq32_iff_pk {s : SvmState} {p q : Ptr} :
    memEq32 s.mem p q = decide (readPubkey s p = readPubkey s q) := by
  unfold memEq32 readPubkey
  have h0 : memReadU64 s.mem p = s.readU64 p := rfl
  have h1 : memReadU64 s.mem (p + 8) = s.readU64 (p + 8) := rfl
  have h2 : memReadU64 s.mem (p + 16) = s.readU64 (p + 16) := rfl
  have h3 : memReadU64 s.mem (p + 24) = s.readU64 (p + 24) := rfl
  have g0 : memReadU64 s.mem q = s.readU64 q := rfl
  have g1 : memReadU64 s.mem (q + 8) = s.readU64 (q + 8) := rfl
  have g2 : memReadU64 s.mem (q + 16) = s.readU64 (q + 16) := rfl
  have g3 : memReadU64 s.mem (q + 24) = s.readU64 (q + 24) := rfl
  rw [h0, h1, h2, h3, g0, g1, g2, g3]
  cases h : decide (Pubkey.mk (s.readU64 p) (s.readU64 (p + 8)) (s.readU64 (p + 16)) (s.readU64 (p + 24)) =
      Pubkey.mk (s.readU64 q) (s.readU64 (q + 8)) (s.readU64 (q + 16)) (s.readU64 (q + 24)))
  · simp only [decide_eq_false_iff_not, Pubkey.mk.injEq] at h
    cases c0 : (s.readU64 p == s.readU64 q)
    · rfl
    · cases c1 : (s.readU64 (p + 8) == s.readU64 (q + 8))
      · rfl
      · cases c2 : (s.readU64 (p + 16) == s.readU64 (q + 16))
        · rfl
        · cases c3 : (s.readU64 (p + 24) == s.readU64 (q + 24))
          · rfl
          · exact absurd ⟨beq_iff_eq.mp c0, beq_iff_eq.mp c1, beq_iff_eq.mp c2, beq_iff_eq.mp c3⟩ h
  · simp only [decide_eq_true_eq, Pubkey.mk.injEq] at h
    rcases h with ⟨e0, e1, e2, e3⟩
    simp [e0, e1, e2, e3]

theorem tcInfo_pinned {s0 : SvmState} {ptr : Ptr} {acc : AccountView}
    (hLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hNW : acc.toNat + 88 < 2 ^ 64) :
    cpiAccountInfoPinned (tcInfo s0 ptr acc) = true := by
  unfold cpiAccountInfoPinned tcInfo AccountView.keyPtr AccountView.ownerPtr AccountView.dataPtr
  have oL : ABI.accLamportsOffset.toNat = 72 := rfl
  have oK : ABI.accKeyOffset.toNat = 8 := rfl
  have oO : ABI.accOwnerOffset.toNat = 40 := rfl
  have oD : ABI.accDataOffset.toNat = 88 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h72 : (acc + ABI.accLamportsOffset).toNat = acc.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hGe : (acc + ABI.accLamportsOffset) ≥ ACC_MEM_LO := UInt64.le_iff_toNat_le.mpr (by omega)
  have hK : acc + ABI.accKeyOffset = acc + ABI.accLamportsOffset - 64 := UInt64.toNat_inj.mp (by
    rw [u64_add_toNat_noWrap (by omega), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h72]
    omega)
  have hO : acc + ABI.accOwnerOffset = acc + ABI.accLamportsOffset - 32 := UInt64.toNat_inj.mp (by
    rw [u64_add_toNat_noWrap (by omega), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h72]
    omega)
  have hD : acc + ABI.accDataOffset = acc + ABI.accLamportsOffset + 16 := UInt64.toNat_inj.mp (by
    rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), h72]
    omega)
  simp [hGe, hK, hO, hD]

theorem defaultCpi_mintTo_priv_and_call {sPrep s0 : SvmState} {b tokProg mint dest auth amount signersPtr : UInt64}
    (hBPos : 0 < b.toNat) (hBNW : b.toNat + 272 ≤ STACK_MEM_HI.toNat)
    (hSigNe : signersPtr ≠ 0)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthNW : auth.toNat + 88 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x)
    (hPrivEq : sPrep.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hOm : accOwner s0 mint = splTokenProgId) (hOd : accOwner s0 dest = splTokenProgId)
    (hSm : s0.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hSd : s0.readU64 (dest + ABI.accDataLenOffset) = 165)
    (hWm : accCallerWritable s0 mint = true) (hWd : accCallerWritable s0 dest = true)
    (hMi : s0.readU32 (AccountView.dataPtr mint) = 1)
    (hMa : readPubkey s0 (AccountView.dataPtr mint + 4) = accKey s0 auth)
    (hMInit : s0.mem (AccountView.dataPtr mint + 45) = 1)
    (hDm : readPubkey s0 (AccountView.dataPtr dest) = accKey s0 mint)
    (hDInit : s0.mem (AccountView.dataPtr dest + 108) = 1)
    (hSupNo : (s0.readU64 (AccountView.dataPtr mint + 36)).toNat + amount.toNat < 2 ^ 64)
    (hDstNo : (s0.readU64 (AccountView.dataPtr dest + 64)).toNat + amount.toNat < 2 ^ 64)
    (hPrivM : (s0.callerSlotPrivileges (mint + ABI.accLamportsOffset)).isSome = true)
    (hPrivD : (s0.callerSlotPrivileges (dest + ABI.accLamportsOffset)).isSome = true)
    (hPrivA : (s0.callerSlotPrivileges (auth + ABI.accLamportsOffset)).isSome = true)
    (hNeMD : accKey s0 mint ≠ accKey s0 dest)
    (hNeMA : accKey s0 mint ≠ accKey s0 auth)
    (hNeDA : accKey s0 dest ≠ accKey s0 auth)
    (inv : CpiInvocation)
    (hInvProg : inv.progKeyPtr = AccountView.keyPtr tokProg)
    (hInvMP : inv.metasPtr = b + 40) (hInvML : inv.metasLen = 3)
    (hInvDP : inv.dataPtr = b + 256) (hInvDL : inv.dataLen = 9)
    (hInvSP : inv.seedsPtr = signersPtr) (hInvSL : inv.seedsLen = 1)
    (hInvPriv : inv.callerSlotPrivileges = sPrep.callerSlotPrivileges)
    (hInvCid : inv.callerProgramId = sPrep.callerProgramId)
    (hOp7 : sPrep.mem (b + 256) = 7) (hAmt : memReadU64 sPrep.mem (b + 256 + 1) = amount)
    (hInvInfos : inv.infos = [tcInfo s0 (b + 88) mint, tcInfo s0 (b + 144) dest, tcInfo s0 (b + 200) auth])
    (hMetas : decodeCpiMetas sPrep.mem (b + 40) 3 =
      [⟨AccountView.keyPtr mint, true, false⟩, ⟨AccountView.keyPtr dest, true, false⟩,
       ⟨AccountView.keyPtr auth, false, true⟩])
    (hSigned : cpiSignedBySeeds sPrep.mem sPrep.callerProgramId (AccountView.keyPtr auth) signersPtr 1 = true) :
    let propMem := memWriteU64
      (memWriteU64 sPrep.mem (AccountView.dataPtr mint + 36)
        (memReadU64 sPrep.mem (AccountView.dataPtr mint + 36) + amount))
      (AccountView.dataPtr dest + 64)
      (memReadU64 sPrep.mem (AccountView.dataPtr dest + 64) + amount)
    cpiPrivilegesValid sPrep.mem inv = true ∧ cpiAccountInfosValid inv = true ∧
    defaultCpiHandler sPrep.mem inv = (0, propMem) ∧
    cpiMetaAllowsWrite sPrep.mem inv (tcInfo s0 (b + 200) auth) = false := by
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hMPNe : b + 40 ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    rw [u64_add_toNat_noWrap (by omega)] at this
    change b.toNat + 40 = 0 at this
    omega
  have hKM := key_eq_abv mint hMintLo (by omega) hAbv
  have hKD := key_eq_abv dest hDstLo (by omega) hAbv
  have hKA := key_eq_abv auth hAuthLo (by omega) hAbv
  have hKT := key_eq_abv tokProg hTokLo hTokNW hAbv
  have hOM' := owner_eq_abv mint hMintLo (by omega) hAbv
  have hOD' := owner_eq_abv dest hDstLo (by omega) hAbv
  have hPDm := dataPtr_toNat_of_lt (a := mint) (by omega)
  have hPDd := dataPtr_toNat_of_lt (a := dest) (by omega)
  have hEqMM : memEq32 sPrep.mem (AccountView.keyPtr mint) (AccountView.keyPtr mint) = true := by
    rw [memEq32_iff_pk]
    exact decide_eq_true rfl
  have hEqDD : memEq32 sPrep.mem (AccountView.keyPtr dest) (AccountView.keyPtr dest) = true := by
    rw [memEq32_iff_pk]
    exact decide_eq_true rfl
  have hEqAA : memEq32 sPrep.mem (AccountView.keyPtr auth) (AccountView.keyPtr auth) = true := by
    rw [memEq32_iff_pk]
    exact decide_eq_true rfl
  have hEqMD : memEq32 sPrep.mem (AccountView.keyPtr mint) (AccountView.keyPtr dest) = false := by
    rw [memEq32_iff_pk, decide_eq_false_iff_not]
    intro heq
    exact hNeMD (hKM.symm.trans (heq.trans hKD))
  have hEqMA : memEq32 sPrep.mem (AccountView.keyPtr mint) (AccountView.keyPtr auth) = false := by
    rw [memEq32_iff_pk, decide_eq_false_iff_not]
    intro heq
    exact hNeMA (hKM.symm.trans (heq.trans hKA))
  have hEqDA : memEq32 sPrep.mem (AccountView.keyPtr dest) (AccountView.keyPtr auth) = false := by
    rw [memEq32_iff_pk, decide_eq_false_iff_not]
    intro heq
    exact hNeDA (hKD.symm.trans (heq.trans hKA))
  have hPriv0 := cpiCallerPrivileges_eq_accCaller (s0 := s0) (sPrep := sPrep) (acc := mint)
    (info := tcInfo s0 (b + 88) mint) rfl rfl hMintLo (by omega) hAbv
  have hPriv1 := cpiCallerPrivileges_eq_accCaller (s0 := s0) (sPrep := sPrep) (acc := dest)
    (info := tcInfo s0 (b + 144) dest) rfl rfl hDstLo (by omega) hAbv
  have hPriv2 := cpiCallerPrivileges_eq_accCaller (s0 := s0) (sPrep := sPrep) (acc := auth)
    (info := tcInfo s0 (b + 200) auth) rfl rfl hAuthLo (by omega) hAbv
  have hPrivOk : cpiPrivilegesValid sPrep.mem inv = true := by
    unfold cpiPrivilegesValid
    simp only [hInvSL, hInvSP, hInvML, hInvMP, hInvInfos, hInvPriv, hPrivEq, hInvCid,
      show decide ((1 : UInt64) > MAX_CPI_SIGNERS) = false by decide,
      show ((1 : UInt64) != 0) = true by decide, beq_false_of_ne hSigNe,
      show decide ((3 : UInt64) > 255) = false by decide,
      show ((3 : UInt64) != 0) = true by decide, beq_false_of_ne hMPNe,
      show ((3 : UInt64) == 0) = false by decide, show (3 : UInt64).toNat = 3 from rfl,
      hMetas, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      List.all_cons, List.all_nil, List.find?_cons, tcInfo,
      hEqMM, hEqDD, hEqAA, hEqMD, hEqMA, hEqDA, hPriv0, hPriv1, hPriv2, hWm, hWd, hSigned,
      Bool.not_true, Bool.not_false, Bool.true_or, Bool.or_true, Bool.and_true]
  have hAccsOk : cpiAccountInfosValid inv = true := by
    unfold cpiAccountInfosValid
    simp only [hInvInfos, hInvPriv, hPrivEq, List.all_cons, List.all_nil,
      tcInfo_pinned hMintLo (by omega), tcInfo_pinned hDstLo (by omega), tcInfo_pinned hAuthLo hAuthNW,
      tcInfo, hPrivM, hPrivD, hPrivA, Bool.or_true, Bool.and_true]
  have hSpl : isSplTokenV1Inv sPrep.mem inv := by
    have hK : readPubkey sPrep inv.progKeyPtr = splTokenProgId := by
      rw [hInvProg]
      exact hKT.trans hTokId
    unfold readPubkey at hK
    have := Pubkey.mk.inj hK
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  rcases hSpl with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 sPrep.mem inv.progKeyPtr ||| memReadU64 sPrep.mem (inv.progKeyPtr + 8) |||
      memReadU64 sPrep.mem (inv.progKeyPtr + 16) ||| memReadU64 sPrep.mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]
    decide
  have hIsTok : (memReadU64 sPrep.mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 sPrep.mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 sPrep.mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 sPrep.mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]
    decide
  have hW0 : cpiCalleeIsWritable sPrep.mem inv 0 (tcInfo s0 (b + 88) mint) = true := by
    unfold cpiCalleeIsWritable
    simp only [hInvPriv, hPrivEq, hPriv0, hWm, hInvML, hInvMP, beq_false_of_ne hMPNe,
      show ((3 : UInt64) == 0) = false by decide, show (3 : UInt64).toNat = 3 from rfl,
      hMetas, List.getElem?_cons_zero, tcInfo, hEqMM, Bool.not_true, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, Bool.and_true]
  have hW1 : cpiCalleeIsWritable sPrep.mem inv 1 (tcInfo s0 (b + 144) dest) = true := by
    unfold cpiCalleeIsWritable
    simp only [hInvPriv, hPrivEq, hPriv1, hWd, hInvML, hInvMP, beq_false_of_ne hMPNe,
      show ((3 : UInt64) == 0) = false by decide, show (3 : UInt64).toNat = 3 from rfl,
      hMetas, List.getElem?_cons_succ, List.getElem?_cons_zero, tcInfo, hEqDD, Bool.not_true,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
  have hS2 : cpiCalleeIsSigner sPrep.mem inv 2 (tcInfo s0 (b + 200) auth) = true := by
    unfold cpiCalleeIsSigner
    simp only [hInvPriv, hInvCid, hInvSP, hInvSL, hInvML, hInvMP, beq_false_of_ne hMPNe,
      show ((3 : UInt64) == 0) = false by decide, show (3 : UInt64).toNat = 3 from rfl,
      hMetas, List.getElem?_cons_succ, List.getElem?_cons_zero, tcInfo, hEqAA, hSigned,
      Bool.or_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
  have hOmEq : memEq32 sPrep.mem (AccountView.ownerPtr mint) inv.progKeyPtr = true := by
    rw [memEq32_iff_pk, hInvProg]
    exact decide_eq_true ((hOM'.trans hOm).trans (hKT.trans hTokId).symm)
  have hOdEq : memEq32 sPrep.mem (AccountView.ownerPtr dest) inv.progKeyPtr = true := by
    rw [memEq32_iff_pk, hInvProg]
    exact decide_eq_true ((hOD'.trans hOd).trans (hKT.trans hTokId).symm)
  have hMi' : memReadU32 sPrep.mem (AccountView.dataPtr mint) = 1 :=
    (u32_eq_abv (AccountView.dataPtr mint) (by omega) (by omega) hAbv).trans hMi
  have hMa' : memEq32 sPrep.mem (AccountView.dataPtr mint + 4) (AccountView.keyPtr auth) = true := by
    rw [memEq32_iff_pk]
    have h4 : (AccountView.dataPtr mint + 4).toNat = mint.toNat + 92 := by
      have : (4 : UInt64).toNat = 4 := rfl
      rw [u64_add_toNat_noWrap (by omega), hPDm, this]
    exact decide_eq_true ((pk_eq_abv _ (by omega) (by omega) hAbv).trans (hMa.trans hKA.symm))
  have hMInit' : sPrep.mem (AccountView.dataPtr mint + 45) = 1 := by
    have h45 : (AccountView.dataPtr mint + 45).toNat = mint.toNat + 133 := by
      have : (45 : UInt64).toNat = 45 := rfl
      rw [u64_add_toNat_noWrap (by omega), hPDm, this]
    exact (hAbv _ (by omega)).trans hMInit
  have hDm' : memEq32 sPrep.mem (AccountView.dataPtr dest) (AccountView.keyPtr mint) = true := by
    rw [memEq32_iff_pk]
    exact decide_eq_true ((pk_eq_abv _ (by omega) (by omega) hAbv).trans (hDm.trans hKM.symm))
  have hDInit' : sPrep.mem (AccountView.dataPtr dest + 108) = 1 := by
    have h108 : (AccountView.dataPtr dest + 108).toNat = dest.toNat + 196 := by
      have : (108 : UInt64).toNat = 108 := rfl
      rw [u64_add_toNat_noWrap (by omega), hPDd, this]
    exact (hAbv _ (by omega)).trans hDInit
  have hM36 : (AccountView.dataPtr mint + 36).toNat = mint.toNat + 124 := by
    have : (36 : UInt64).toNat = 36 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPDm, this]
  have hD64 : (AccountView.dataPtr dest + 64).toNat = dest.toNat + 152 := by
    have : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPDd, this]
  have hSupEq : memReadU64 sPrep.mem (AccountView.dataPtr mint + 36) =
      s0.readU64 (AccountView.dataPtr mint + 36) :=
    u64_eq_abv _ (by omega) (by omega) hAbv
  have hDstEq : memReadU64 sPrep.mem (AccountView.dataPtr dest + 64) =
      s0.readU64 (AccountView.dataPtr dest + 64) :=
    u64_eq_abv _ (by omega) (by omega) hAbv
  have hNoWrapSup : ¬ (memReadU64 sPrep.mem (AccountView.dataPtr mint + 36) + amount <
      memReadU64 sPrep.mem (AccountView.dataPtr mint + 36)) := by
    rw [hSupEq, UInt64.not_lt]
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [u64_add_toNat_noWrap hSupNo]
      omega)
  have hNoWrapDst : ¬ (memReadU64 sPrep.mem (AccountView.dataPtr dest + 64) + amount <
      memReadU64 sPrep.mem (AccountView.dataPtr dest + 64)) := by
    rw [hDstEq, UInt64.not_lt]
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [u64_add_toNat_noWrap hDstNo]
      omega)
  have hEqAM : memEq32 sPrep.mem (AccountView.keyPtr auth) (AccountView.keyPtr mint) = false := by
    rw [memEq32_iff_pk, decide_eq_false_iff_not]
    intro heq
    exact hNeMA (hKM.symm.trans (heq.symm.trans hKA))
  have hEqAD : memEq32 sPrep.mem (AccountView.keyPtr auth) (AccountView.keyPtr dest) = false := by
    rw [memEq32_iff_pk, decide_eq_false_iff_not]
    intro heq
    exact hNeDA (hKD.symm.trans (heq.symm.trans hKA))
  refine ⟨hPrivOk, hAccsOk, ?_, ?_⟩
  · unfold defaultCpiHandler
    simp only [hNotSys, hIsTok, Bool.false_eq_true, ↓reduceIte, hInvDL,
      show ¬ ((9 : UInt64) < 1) by decide, hInvDP, hOp7, hAmt,
      show ((7 : UInt8) == 3) = false by decide, show ((7 : UInt8) == 12) = false by decide,
      show ((7 : UInt8) == 7) = true by decide, show ¬ ((9 : UInt64) < 9) by decide,
      hInvInfos]
    rw [hW0, hW1, hS2]
    simp only [hOmEq, hOdEq, hSm, hSd,
      hMInit', hMi', hMa', hDInit', hDm', hNoWrapSup, hNoWrapDst,
      beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.false_eq_true,
      bne_self_eq_false, decide_false, ↓reduceIte]
  · unfold cpiMetaAllowsWrite
    cases (cpiCallerPrivileges inv.callerSlotPrivileges sPrep.mem (tcInfo s0 (b + 200) auth)).2
    · rfl
    · simp only [hInvML, hInvMP, beq_false_of_ne hMPNe, show ((3 : UInt64) == 0) = false by decide,
        show (3 : UInt64).toNat = 3 from rfl, hMetas, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.any_cons, List.any_nil, hEqAM, hEqAD, Bool.true_and, Bool.false_and,
        Bool.or_false]

end Percolator.Verify.TypedIncMintExec

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncMintExec."
