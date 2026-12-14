import Percolator.Verify.TypedIncMintLens

/-! # Constructive `CPI.tokenMintToSigned` Execution Theorem -/

namespace Percolator.Verify.TypedIncMintRun

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs
open Percolator.Verify.TypedIncMintCpiA Percolator.Verify.TypedIncMintCpiH
open Percolator.Verify.TypedIncPdaSign Percolator.Verify.TypedIncMintPrep
open Percolator.Verify.TypedIncMintExec Percolator.Verify.TypedIncMintLens

private theorem tokenMintToSigned_prefix_ok {tokProg mint dest pdaAuth : AccountView}
    {amount : UInt64} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 : SvmState}
    (hSpLo : 369 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    let a := s0.stackSp - 96
    ∃ sA : SvmState,
      (∀ sPost, mirrorExecMintTo tokProg a amount (a + 80) sA = .ok () sPost →
        CPI.tokenMintToSigned tokProg mint dest pdaAuth amount tagU32 keySeedPtr bump s0 = .ok () sPost) ∧
      sA.stackSp = a ∧ sA.cpiHandler = s0.cpiHandler ∧ sA.cpiBaselineMem = s0.cpiBaselineMem ∧
      sA.txDataAllocated = s0.txDataAllocated ∧ sA.linkedCalleeProgs = s0.linkedCalleeProgs ∧
      sA.callerProgramId = s0.callerProgramId ∧ sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      Pda3BufAt sA (a + 24) tagU32 keySeedPtr bump ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x) ∧
      sA.readU64 a = mint ∧ sA.readU64 (a + 8) = dest ∧ sA.readU64 (a + 16) = pdaAuth := by
  intro a
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h96 : (96 : UInt64).toNat = 96 := rfl
  have haSub : a.toNat = s0.stackSp.toNat - 96 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    rfl
  let s1 := { s0 with stackSp := a }
  have hS3 := pda3_sA0_mem s0 a mint dest pdaAuth (by omega)
  dsimp only at hS3
  generalize hDefA0 : ((s1.writeU64 a mint).writeU64 (a + 8) dest).writeU64 (a + 16) pdaAuth = sA0 at hS3
  obtain ⟨sA, hPdaOk, hBaseA, hLinkA⟩ := mirrorWritePdaSigner3_total (a + 24) tagU32 keySeedPtr bump sA0
  have ha24 := ptr_add (b := a) 24 24 (by omega)
  have ha8 := ptr_add (b := a) 8 8 (by omega)
  have ha16 := ptr_add (b := a) 16 16 (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSpecPda := mirrorWritePdaSigner3_ok_spec (a + 24) tagU32 keySeedPtr bump sA0 sA (a + 24 + 56) (by omega) hPdaOk
  have hPrivA0 : sA.callerSlotPrivileges = s0.callerSlotPrivileges := by
    have h1 := mirrorWritePdaSigner3_callerSlotPrivileges hPdaOk
    rw [h1, ← hDefA0]
    rfl
  have hOutA : ∀ x, ¬ inSpanNat a 96 x → sA.mem x = s0.mem x := fun x hx => by
    rw [hSpecPda.2.2.2.2.2.2.2 x (fun hin => hx ⟨by
        unfold inSpanNat at hin
        omega, by
        unfold inSpanNat at hin
        omega⟩),
      hS3.2.2.2 x (fun hin => hx ⟨hin.1, by
        unfold inSpanNat at hin
        omega⟩)]
  have hF : sA.stackSp = a ∧ sA.cpiHandler = s0.cpiHandler ∧ sA.cpiBaselineMem = s0.cpiBaselineMem ∧
      sA.txDataAllocated = s0.txDataAllocated ∧ sA.linkedCalleeProgs = s0.linkedCalleeProgs ∧
      sA.callerProgramId = s0.callerProgramId := by
    rw [hSpecPda.2.1, hSpecPda.2.2.1, hBaseA, hSpecPda.2.2.2.2.1, hLinkA, hSpecPda.2.2.2.1, ← hDefA0]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨sA, ?_, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2,
    hPrivA0, hSpecPda.2.2.2.2.2.2.1, stack_preserves_above_accLo (by omega) hOutA,
    (readU64_eq_of_memEqRange (by omega) fun x hx => hSpecPda.2.2.2.2.2.2.2 x fun hin => by
      unfold inSpan at hx
      unfold inSpanNat at hin
      omega).trans hS3.1,
    (readU64_eq_of_memEqRange (by omega) fun x hx => hSpecPda.2.2.2.2.2.2.2 x fun hin => by
      unfold inSpan at hx
      unfold inSpanNat at hin
      omega).trans hS3.2.1,
    (readU64_eq_of_memEqRange (by omega) fun x hx => hSpecPda.2.2.2.2.2.2.2 x fun hin => by
      unfold inSpan at hx
      unfold inSpanNat at hin
      omega).trans hS3.2.2.1⟩
  intro sPost hMirr
  rw [tokenMintToSigned_unfold]
  apply bind_step_u (show stackAlloc 96 s0 = .ok a s1 from rfl)
  apply bind_step_u (show storeU64 a 0 mint s1 = .ok () (s1.writeU64 a mint) from by
    simp [storeU64, rawStoreU64])
  apply bind_step_u (show storeU64 a 8 dest (s1.writeU64 a mint) =
    .ok () ((s1.writeU64 a mint).writeU64 (a + 8) dest) from rfl)
  apply bind_step_u (show storeU64 a 16 pdaAuth ((s1.writeU64 a mint).writeU64 (a + 8) dest) = .ok () sA0 from by
    rw [← hDefA0]
    rfl)
  exact pda3_step_cont hPdaOk hMirr

/-- **Constructive `CPI.tokenMintToSigned` Execution Over Authentic `defaultCpiHandler`**. -/
theorem tokenMintToSigned_exec_ok {tokProg mint dest pdaAuth : AccountView}
    {amount : UInt64} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 : SvmState}
    (hHand : s0.cpiHandler = defaultCpiHandler)
    (hBase : s0.cpiBaselineMem = none) (hAlloc : s0.txDataAllocated = 0)
    (hLink : s0.linkedCalleeProgs = []) (hProgLen : s0.callerProgramId.length = 32)
    (hSpLo : 369 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ pdaAuth.toNat) (hAuthNW : pdaAuth.toNat + 88 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hDisjMD : spansDisjoint mint 170 dest 253)
    (hOm : accOwner s0 mint = splTokenProgId) (hOd : accOwner s0 dest = splTokenProgId)
    (hSm : s0.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hSd : s0.readU64 (dest + ABI.accDataLenOffset) = 165)
    (hWm : accCallerWritable s0 mint = true) (hWd : accCallerWritable s0 dest = true)
    (hMi : s0.readU32 (AccountView.dataPtr mint) = 1)
    (hMa : readPubkey s0 (AccountView.dataPtr mint + 4) = accKey s0 pdaAuth)
    (hMInit : s0.mem (AccountView.dataPtr mint + 45) = 1)
    (hDm : readPubkey s0 (AccountView.dataPtr dest) = accKey s0 mint)
    (hDInit : s0.mem (AccountView.dataPtr dest + 108) = 1)
    (hSupNo : (s0.readU64 (AccountView.dataPtr mint + 36)).toNat + amount.toNat < 2 ^ 64)
    (hDstNo : (s0.readU64 (AccountView.dataPtr dest + 64)).toNat + amount.toNat < 2 ^ 64)
    (hPrivM : (s0.callerSlotPrivileges (mint + ABI.accLamportsOffset)).isSome = true)
    (hPrivD : (s0.callerSlotPrivileges (dest + ABI.accLamportsOffset)).isSome = true)
    (hPrivA : (s0.callerSlotPrivileges (pdaAuth + ABI.accLamportsOffset)).isSome = true)
    (hNeMD : accKey s0 mint ≠ accKey s0 dest)
    (hNeMA : accKey s0 mint ≠ accKey s0 pdaAuth)
    (hNeDA : accKey s0 dest ≠ accKey s0 pdaAuth)
    (hDer : pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId =
      pubkeyToBytes (accKey s0 pdaAuth))
    (hOff : ConcreteIsOffCurvePda (accKey s0 pdaAuth)) :
    ∃ sPost, CPI.tokenMintToSigned tokProg mint dest pdaAuth amount tagU32 keySeedPtr bump s0 = .ok () sPost := by
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  let a := s0.stackSp - 96
  have h96 : (96 : UInt64).toNat = 96 := rfl
  have haSub : a.toNat = s0.stackSp.toNat - 96 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    rfl
  have ha24 := ptr_add (b := a) 24 24 (by omega)
  obtain ⟨sA, hFromMirr, hSpA, hHandA, hBaseA, hAllocA, hLinkA, hCidA, hPrivA0, hPdaBufA,
      hAbvA, hAcc0, hAcc1, hAcc2⟩ :=
    tokenMintToSigned_prefix_ok (tokProg := tokProg) (mint := mint) (dest := dest)
      (pdaAuth := pdaAuth) (amount := amount) (tagU32 := tagU32) (keySeedPtr := keySeedPtr)
      (bump := bump) hSpLo hSpHi
  have hSpAn : sA.stackSp.toNat = a.toNat := congrArg UInt64.toNat hSpA
  obtain ⟨sPrep, hMirr, hPrepOut, hPrepAbv, hPrepHand, hPrepBase, hPrepAlloc, hPrepLink, hPrepCid,
      hPrepPriv, hInvProg, hInvMP, hInvML, hInvDP, hInvDL, hOp7, hAmt, hInvInfos, hMetas⟩ :=
    mintPrep_exec (tokProg := tokProg) (accs3Ptr := a) (mint := mint) (dest := dest) (auth := pdaAuth)
      (amount := amount) (signersPtr := a + 80) (sA := sA) (s0 := s0)
      (hHandA.trans hHand) (hBaseA.trans hBase) (hAllocA.trans hAlloc)
      (hLinkA.trans hLink) (by omega) (by omega) hAbvA hAcc0 hAcc1 hAcc2
      hMintLo (by omega) hDstLo (by omega) hAuthLo hAuthNW
  let b := sA.stackSp - 272
  have h272 : (272 : UInt64).toNat = 272 := rfl
  have hbSub : b.toNat = a.toNat - 272 := by
    rw [show b = a - 272 from congrArg (· - 272) hSpA,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    rfl
  have hPdaBufPrep : Pda3BufAt sPrep (a + 24) tagU32 keySeedPtr bump :=
    pda3Buf_transfer (by omega) (fun x hx => hPrepOut x fun hin => by
      unfold inSpanNat at hx hin
      change (sA.stackSp - 272).toNat = _ at hbSub
      omega) hPdaBufA
  have hA80 : a + 24 + 56 = a + 80 := by
    rw [u64_add_assoc]
    rfl
  have hCidEq : sPrep.callerProgramId = s0.callerProgramId := hPrepCid.trans hCidA
  have hSigned : cpiSignedBySeeds sPrep.mem sPrep.callerProgramId (AccountView.keyPtr pdaAuth) (a + 80) 1 = true := by
    rw [← hA80, hCidEq]
    have hKA : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr pdaAuth).toNat ∧
        (AccountView.keyPtr pdaAuth).toNat + 32 < 2 ^ 64 := by
      have oK : ABI.accKeyOffset.toNat = 8 := rfl
      have hK : (AccountView.keyPtr pdaAuth).toNat = pdaAuth.toNat + 8 := u64_add_toNat_noWrap (by omega)
      omega
    exact cpiSignedBySeeds_of_pda3Buf (by omega) (by omega) hSeedLo hSeedNW hKA.1 hKA.2 hProgLen
      hPrepAbv hPdaBufPrep hDer hOff
  have hSigNe : a + 80 ≠ 0 := fun h => by
    have hZ := congrArg UInt64.toNat h
    have h80 : (80 : UInt64).toNat = 80 := rfl
    rw [u64_add_toNat_noWrap (by omega)] at hZ
    change a.toNat + 80 = 0 at hZ
    omega
  let inv := decodeCpiInvocation sPrep.mem b (b + 88) 3 (a + 80) 1
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
  obtain ⟨hPrivOk, hAccsOk, hCall, hMAW2⟩ :=
    defaultCpi_mintTo_priv_and_call (sPrep := sPrep) (s0 := s0) (b := b) (tokProg := tokProg)
      (mint := mint) (dest := dest) (auth := pdaAuth) (amount := amount) (signersPtr := a + 80)
      (by omega) (by omega) hSigNe hTokLo hTokNW hMintLo hMintNW hDstLo hDstNW hAuthLo hAuthNW
      hPrepAbv (hPrepPriv.trans hPrivA0) hTokId hOm hOd hSm hSd hWm hWd hMi hMa hMInit hDm hDInit
      hSupNo hDstNo hPrivM hPrivD hPrivA hNeMD hNeMA hNeDA inv
      hInvProg hInvMP hInvML hInvDP hInvDL rfl rfl rfl rfl hOp7 hAmt hInvInfos hMetas hSigned
  have hInfoLenM : memReadU64 sPrep.mem (b + 88 + 16) = 82 := by
    have hEq := congrArg (fun l => l[0]?.map CpiAccountInfo.dataLen) hInvInfos
    simpa [inv, decodeCpiInvocation, decodeCpiInfos, tcInfo, hSm] using hEq
  have hInfoLenD : memReadU64 sPrep.mem (b + 144 + 16) = 165 := by
    have hEq := congrArg (fun l => l[1]?.map CpiAccountInfo.dataLen) hInvInfos
    have h144 : b + 88 + 56 = b + 144 := by
      rw [u64_add_assoc]
      rfl
    have h144' : sA.stackSp - 272 + 88 + 56 = sA.stackSp - 272 + 144 := h144
    simpa [inv, decodeCpiInvocation, decodeCpiInfos, h144', tcInfo, hSd] using hEq
  obtain ⟨hLensOk, hInc0⟩ :=
    defaultCpi_mintTo_lens_and_inc (sPrep := sPrep) (s0 := s0) (b := b) (mint := mint)
      (dest := dest) (auth := pdaAuth) (amount := amount) (by omega) hMintLo hMintNW hDstLo hDstNW
      hDisjMD hPrepAbv hSm hSd inv hInvInfos hInfoLenM hInfoLenD hMAW2
  have hBNe : b ≠ 0 := fun h => by
    have hZ := congrArg UInt64.toNat h
    change b.toNat = 0 at hZ
    omega
  have hB88Ne : b + 88 ≠ 0 := fun h => by
    have hZ := congrArg UInt64.toNat h
    have h88 : (88 : UInt64).toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega)] at hZ
    change b.toNat + 88 = 0 at hZ
    omega
  have hSys := LeanSVM.Verify.ConstructiveCpiFwd.sysInvokeSignedC_succeeds
    b (b + 88) 3 (a + 80) 1 sPrep inv _ hBNe (Or.inr hB88Ne) (by decide) rfl hPrivOk hAccsOk
    (by simp [hPrepBase]) (hPrepHand ▸ hCall) (by simp [cpiModeOf, hPrepLink]) hLensOk
    (by simp [hPrepAlloc, hInc0]) (by
      rw [hPrepAlloc, hInc0]
      decide)
  exact ⟨_, hFromMirr _ (hMirr _ hSys)⟩

end Percolator.Verify.TypedIncMintRun

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncMintRun."
