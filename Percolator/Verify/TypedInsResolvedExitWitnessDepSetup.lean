import Percolator.Verify.TypedInsResolvedExitWitnessDepStage
import LeanSVM.Verify.Hygiene

/-!
# Concrete Stage 2c: `CpiStaging.stageWord` -> `s2_preProg_spec` (Issue #163)

Stages `s2CpiSetup` on the post-`depWrites` state via `CpiStaging.stageWord` and proves
`s2_preProg_spec`: `s2PreProg s2Fast` succeeds with `sPre` whose `decodeCpiInvocation = s2InvLit`,
`decodeCpiMetas`, 9-byte `rIxCoreDep`, and all account memory (`>= ACC_MEM_LO`) agree identically
with the O(1) flat memory `s2FlatMem`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessDepSetup

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.WitnessAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessHelper
open Percolator.Verify.TypedInsResolvedExitWitnessDepPre
open Percolator.Verify.TypedInsResolvedExitWitnessDepStage
open Percolator.Verify.TypedAuthenticModuleDepositStage

private theorem s2CpiSetup_of_stage {sW s2 sM sI sPre : SvmState}
    (hSpW : sW.stackSp = STACK_MEM_HI - 96)
    (hT0 : sW.readU64 (STACK_MEM_HI - 96 + 0) = s2A 3)
    (hT1 : sW.readU64 (STACK_MEM_HI - 96 + 8) = s2A 4)
    (hT2 : sW.readU64 (STACK_MEM_HI - 96 + 16) = s2A 2)
    (hT3 : sW.readU64 (STACK_MEM_HI - 96 + 24) = s2A 5)
    (hT4 : sW.readU64 (STACK_MEM_HI - 96 + 32) = s2A 6)
    (hT5 : sW.readU64 (STACK_MEM_HI - 96 + 40) = s2A 7)
    (hT6 : sW.readU64 (STACK_MEM_HI - 96 + 48) = s2A 8)
    (hOp : (storeU8 (s2Buf + 544) 0 IxOp.depositInsurance >>= fun _ =>
        storeU64 (s2Buf + 544) 1 1000) { sW with stackSp := s2Buf } = .ok () s2)
    (hM : writeMetasList s2CpiLayout.metasPtr s2CpiLayout.entries s2 = .ok () sM)
    (hI : writeInfosList s2CpiLayout.infosPtr s2CpiLayout.views sM = .ok () sI)
    (hX : CPI.writeInstruction s2Buf (s2A 9).keyPtr s2CpiLayout.metasPtr
      (UInt64.ofNat s2CpiLayout.entries.length) (s2Buf + 544) 9 sI = .ok () sPre) :
    s2CpiSetup (s2A 9) (STACK_MEM_HI - 96) 1000 IxOp.depositInsurance sW =
      .ok (s2Buf, s2Infos) sPre := by
  unfold s2CpiSetup
  have hLd {β : Type} (p off : Ptr) (f : UInt64 → SolanaM β) (st : SvmState) :
      (loadU64 p off >>= f) st = f (st.readU64 (p + off)) st := rfl
  have hB1 : ∀ {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (st st' : SvmState) (a : α),
      m st = .ok a st' → (m >>= f) st = f a st' := fun _ _ _ _ _ h => by
    simp only [Bind.bind, SolanaM.bind, h]
  rw [hLd, hLd, hLd, hLd, hLd, hLd, hLd, hT0, hT1, hT2, hT3, hT4, hT5, hT6]
  have hAl : stackAlloc 560 sW = .ok s2Buf { sW with stackSp := s2Buf } := by
    have hAl560 : (((560 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8) = 560 := rfl
    have hSubB : (STACK_MEM_HI - 96 - 560 : Ptr) = s2Buf := by decide
    unfold stackAlloc rawStackAlloc
    dsimp only
    rw [hSpW, hAl560, hSubB]
  have hInf : (s2Buf + 152 : Ptr) = s2Infos := by decide
  have hComb : ((storeU8 (s2Buf + 544) 0 IxOp.depositInsurance >>= fun _ =>
        storeU64 (s2Buf + 544) 1 1000) >>= fun _ =>
      writeMetasList s2CpiLayout.metasPtr s2CpiLayout.entries >>= fun _ =>
      writeInfosList s2CpiLayout.infosPtr s2CpiLayout.views >>= fun _ =>
      CPI.writeInstruction s2Buf (s2A 9).keyPtr s2CpiLayout.metasPtr
        (UInt64.ofNat s2CpiLayout.entries.length) (s2Buf + 544) 9 >>= fun _ =>
      pure (s2Buf, s2Buf + 152)) { sW with stackSp := s2Buf } = .ok (s2Buf, s2Buf + 152) sPre := by
    rw [hB1 _ _ _ _ _ hOp, hB1 _ _ _ _ _ hM, hB1 _ _ _ _ _ hI, hB1 _ _ _ _ _ hX]
    rfl
  rw [hB1 _ _ _ _ _ hAl, ← hInf]
  simpa only [s2CpiLayout, s2CpiEntries, s2CpiViews, metasFirstLayout, writeMetasList,
    writeInfosList, bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using hComb

private theorem s2Inv_eq_of_pre {sW sPre : SvmState}
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → sW.mem a = s2FlatMem a)
    (hWire : CpiInvokeSpec sW sPre s2CpiLayout.call (s2A 9) ⟨s2Buf + 544, 9⟩ s2CpiEntries s2CpiViews)
    (hHdr : IxHdrReady sPre s2Buf (s2A 9).keyPtr (s2Buf + 40) 7 (s2Buf + 544) 9)
    (hTx : sPre.txDataAllocated = 0)
    (hPid : sPre.callerProgramId = pubkeyToBytes fModProg)
    (hPrv : sPre.callerSlotPrivileges = s2Fast.callerSlotPrivileges) :
    decodeCpiInvocation sPre.mem s2Buf s2Infos 7 0 0
      sPre.callerProgramId sPre.txDataAllocated sPre.callerSlotPrivileges = s2InvLit := by
  have hRdU64 (p : Ptr) (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + 8 ≤ 2 ^ 64) :
      sW.readU64 p = memReadU64 s2FlatMem p := by
    rw [← memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (s1 := sW) (s2 := { sW with mem := s2FlatMem }) hHi fun y hy => by
      unfold inSpan at hy
      have : (8 : UInt64).toNat = 8 := rfl
      exact hAcc y (by omega)
  have hCallEq : s2CpiLayout.call.inv sPre =
      decodeCpiInvocation sPre.mem s2Buf s2Infos 7 0 0
        sPre.callerProgramId sPre.txDataAllocated sPre.callerSlotPrivileges := by
    change decodeCpiInvocation sPre.mem s2Buf (s2Buf + UInt64.ofNat (40 + 16 * 7)) 7 0 0
      sPre.callerProgramId sPre.txDataAllocated sPre.callerSlotPrivileges = _
    have hInf : (s2Buf + UInt64.ofNat (40 + 16 * 7) : Ptr) = s2Infos := by decide
    rw [hInf]
  obtain ⟨_, hPk, hMp, hMl, hDp, hDl⟩ := hHdr
  have hHdrEq : decodeCpiInvocation sPre.mem s2Buf s2Infos 7 0 0
      sPre.callerProgramId sPre.txDataAllocated sPre.callerSlotPrivileges =
      { progKeyPtr := (s2A 9).keyPtr, metasPtr := s2Buf + 40, metasLen := 7,
        dataPtr := s2Buf + 544, dataLen := 9, infos := decodeCpiInfos sPre.mem s2Infos 7,
        seedsPtr := 0, seedsLen := 0, callerProgramId := pubkeyToBytes fModProg,
        txDataAllocated := 0, callerSlotPrivileges := s2Fast.callerSlotPrivileges } := by
    unfold decodeCpiInvocation
    rw [hTx, hPid, hPrv, memReadU64_eq_readU64, memReadU64_eq_readU64, memReadU64_eq_readU64,
      memReadU64_eq_readU64, memReadU64_eq_readU64, hPk, hMp, hMl, hDp, hDl]
    rfl
  rw [hHdrEq]
  congr 1
  have hInf' : decodeCpiInfos sPre.mem s2Infos 7 = expectedCpiInfosList sW s2Infos s2CpiViews := by
    have hInf := hWire.infos
    rw [hCallEq] at hInf
    have hInfP : s2CpiLayout.call.infosPtr = s2Infos := by
      change (s2Buf + UInt64.ofNat (40 + 16 * 7) : Ptr) = s2Infos
      decide
    rw [hInfP] at hInf
    exact hInf
  rw [hInf']
  have hLenVals :
      memReadU64 s2FlatMem (s2A 3 + ABI.accDataLenOffset) = 136 ∧
      memReadU64 s2FlatMem (s2A 4 + ABI.accDataLenOffset) = 464 ∧
      memReadU64 s2FlatMem (s2A 2 + ABI.accDataLenOffset) = 0 ∧
      memReadU64 s2FlatMem (s2A 5 + ABI.accDataLenOffset) = 165 ∧
      memReadU64 s2FlatMem (s2A 6 + ABI.accDataLenOffset) = 82 ∧
      memReadU64 s2FlatMem (s2A 7 + ABI.accDataLenOffset) = 165 ∧
      memReadU64 s2FlatMem (s2A 8 + ABI.accDataLenOffset) = 0 := by decide +kernel
  have hFlgVals :
      (s2FlatMem (s2A 3 + ABI.accIsSignerOffset) = 0 ∧ s2FlatMem (s2A 3 + ABI.accIsWritableOffset) = 1) ∧
      (s2FlatMem (s2A 4 + ABI.accIsSignerOffset) = 0 ∧ s2FlatMem (s2A 4 + ABI.accIsWritableOffset) = 1) ∧
      (s2FlatMem (s2A 2 + ABI.accIsSignerOffset) = 1 ∧ s2FlatMem (s2A 2 + ABI.accIsWritableOffset) = 0) ∧
      (s2FlatMem (s2A 5 + ABI.accIsSignerOffset) = 0 ∧ s2FlatMem (s2A 5 + ABI.accIsWritableOffset) = 1) ∧
      (s2FlatMem (s2A 6 + ABI.accIsSignerOffset) = 0 ∧ s2FlatMem (s2A 6 + ABI.accIsWritableOffset) = 0) ∧
      (s2FlatMem (s2A 7 + ABI.accIsSignerOffset) = 0 ∧ s2FlatMem (s2A 7 + ABI.accIsWritableOffset) = 1) ∧
      (s2FlatMem (s2A 8 + ABI.accIsSignerOffset) = 0 ∧ s2FlatMem (s2A 8 + ABI.accIsWritableOffset) = 0) := by
    decide +kernel
  have hL (j : Nat) (v : UInt64) (hLo : ACC_MEM_LO.toNat ≤ (s2A j + ABI.accDataLenOffset).toNat)
      (hHi : (s2A j + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64)
      (hv : memReadU64 s2FlatMem (s2A j + ABI.accDataLenOffset) = v) :
      sW.readU64 (s2A j + ABI.accDataLenOffset) = v := (hRdU64 _ hLo hHi).trans hv
  have hS (j : Nat) (v : UInt8) (hLo : ACC_MEM_LO.toNat ≤ (s2A j + ABI.accIsSignerOffset).toNat)
      (hv : s2FlatMem (s2A j + ABI.accIsSignerOffset) = v) :
      sW.mem (s2A j + ABI.accIsSignerOffset) = v := (hAcc _ hLo).trans hv
  have hW' (j : Nat) (v : UInt8) (hLo : ACC_MEM_LO.toNat ≤ (s2A j + ABI.accIsWritableOffset).toNat)
      (hv : s2FlatMem (s2A j + ABI.accIsWritableOffset) = v) :
      sW.mem (s2A j + ABI.accIsWritableOffset) = v := (hAcc _ hLo).trans hv
  unfold s2CpiViews s2InvInfos s2MkInfo
  simp only [expectedCpiInfosList, expectedCpiInfo,
    hL 3 136 (by decide) (by decide) hLenVals.1,
    hL 4 464 (by decide) (by decide) hLenVals.2.1,
    hL 2 0 (by decide) (by decide) hLenVals.2.2.1,
    hL 5 165 (by decide) (by decide) hLenVals.2.2.2.1,
    hL 6 82 (by decide) (by decide) hLenVals.2.2.2.2.1,
    hL 7 165 (by decide) (by decide) hLenVals.2.2.2.2.2.1,
    hL 8 0 (by decide) (by decide) hLenVals.2.2.2.2.2.2,
    hS 3 0 (by decide) hFlgVals.1.1, hW' 3 1 (by decide) hFlgVals.1.2,
    hS 4 0 (by decide) hFlgVals.2.1.1, hW' 4 1 (by decide) hFlgVals.2.1.2,
    hS 2 1 (by decide) hFlgVals.2.2.1.1, hW' 2 0 (by decide) hFlgVals.2.2.1.2,
    hS 5 0 (by decide) hFlgVals.2.2.2.1.1, hW' 5 1 (by decide) hFlgVals.2.2.2.1.2,
    hS 6 0 (by decide) hFlgVals.2.2.2.2.1.1, hW' 6 0 (by decide) hFlgVals.2.2.2.2.1.2,
    hS 7 0 (by decide) hFlgVals.2.2.2.2.2.1.1, hW' 7 1 (by decide) hFlgVals.2.2.2.2.2.1.2,
    hS 8 0 (by decide) hFlgVals.2.2.2.2.2.2.1, hW' 8 0 (by decide) hFlgVals.2.2.2.2.2.2.2,
    AccountView.keyPtr, bne_self_eq_false,
    show ((1 : UInt8) != 0) = true from rfl]

private theorem s2_flat_metas :
    decodeCpiMetas s2FlatMem (s2Buf + 40) 7 = expectedCpiMetasList s2CpiEntries := by
  have hB : (List.zip (decodeCpiMetas s2FlatMem (s2Buf + 40) 7) (expectedCpiMetasList s2CpiEntries)).all
      (fun p => p.1.pubkeyPtr == p.2.pubkeyPtr && p.1.isWritable == p.2.isWritable &&
        p.1.isSigner == p.2.isSigner) = true := by decide +kernel
  have hStep : ∀ (l1 l2 : List CpiAccountMeta), l1.length = l2.length →
      (l1.zip l2).all (fun p => p.1.pubkeyPtr == p.2.pubkeyPtr &&
        p.1.isWritable == p.2.isWritable && p.1.isSigner == p.2.isSigner) = true → l1 = l2 := by
    intro l1 l2
    induction l1 generalizing l2 with
    | nil =>
      intro hL _
      cases l2
      · rfl
      · simp at hL
    | cons a xs ih =>
      intro hL hA
      cases l2 with
      | nil => simp at hL
      | cons b bs =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hA
        rcases a with ⟨p1, w1, s1⟩
        rcases b with ⟨p2, w2, s2⟩
        dsimp only at hA
        rcases hA with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hRest⟩
        exact congrArg _ (ih bs (by simpa using hL) hRest)
  exact hStep _ _ (by simp [decodeCpiMetas, expectedCpiMetasList, s2CpiEntries]) hB

private theorem s2_flat_ix :
    memReadBytes s2FlatMem (s2Buf + 544) 9 = [IxOp.depositInsurance] ++ u64ToLeBytes 1000 := by
  decide +kernel

private theorem s2PreProg_combine {s s1 sW sPre : SvmState}
    (h1 : depPreInit 0 ACC_MEM_LO s = .ok (s2Accs, 1000, 1000, 4000, 3000) s1)
    (h2 : depInitReceipt (s2A 1) (s2A 0) (s2A 2) s1 = .ok () s1)
    (h3 : depWrites s2Accs 1000 4000 s1 = .ok (STACK_MEM_HI - 96) sW)
    (h4 : s2CpiSetup (s2A 9) (STACK_MEM_HI - 96) 1000 IxOp.depositInsurance sW =
      .ok (s2Buf, s2Infos) sPre) :
    s2PreProg s = .ok (s2Buf, s2Infos, 1000, 1000, 4000, 3000) sPre := by
  unfold s2PreProg
  have hR : s2Accs.receipt = s2A 1 := rfl
  have hP : s2Accs.pool = s2A 0 := rfl
  have hO : s2Accs.owner = s2A 2 := rfl
  have hC : s2Accs.core = s2A 9 := rfl
  simp only [Bind.bind, SolanaM.bind, h1, hR, hP, hO, hC, h2, h3,
    poolDepositOp, beq_self_eq_true, ↓reduceIte, h4, Pure.pure, SolanaM.pure]

theorem s2_preProg_spec :
    ∃ sPre,
      s2PreProg s2Fast = .ok (s2Buf, s2Infos, 1000, 1000, 4000, 3000) sPre ∧
      decodeCpiInvocation sPre.mem s2Buf s2Infos 7 0 0
        sPre.callerProgramId sPre.txDataAllocated sPre.callerSlotPrivileges = s2InvLit ∧
      decodeCpiMetas sPre.mem (s2Buf + 40) 7 = decodeCpiMetas s2FlatMem (s2Buf + 40) 7 ∧
      (∀ k < 9, sPre.mem (s2Buf + 544 + UInt64.ofNat k) = s2FlatMem (s2Buf + 544 + UInt64.ofNat k)) ∧
      (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → sPre.mem a = s2FlatMem a) ∧
      sPre.cpiBaselineMem = none ∧ sPre.txDataAllocated = 0 ∧
      sPre.cpiHandler = calleeLinkedProgramCpiHandler fCoreProg Core.dispatch defaultCpiHandler ∧
      sPre.linkedCalleeProgs = [pubkeyToBytes fCoreProg] ∧
      sPre.callerProgramId = pubkeyToBytes fModProg ∧
      sPre.callerSlotPrivileges = s2Fast.callerSlotPrivileges := by
  obtain ⟨s1, hPre1, hFr1, hSp1, hBl1, hTx1, hH1, hLk1, hPid1, hPrv1, hSlot1⟩ := s2_depPre_ok
  have hInit := s2_depInit_ok hFr1
  obtain ⟨sW, hW, hSpW, hT0, hT1, hT2, hT3, hT4, hT5, hT6, hAccW, hBlW, hTxW, hHW, hLkW, hPidW, hPrvW⟩ :=
    s2_depWrites_ok hFr1 hSp1 hSlot1
  have hRoom : (560 : UInt64).toNat ≤ sW.stackSp.toNat ∧ sW.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    ⟨by rw [hSpW]
        decide, by rw [hSpW]
                   decide⟩
  have hNz : (560 : UInt64) < sW.stackSp := by
    rw [hSpW]
    decide
  have hBuf := CpiScratchBudget.of_room hRoom hNz
  have hBufEq : sW.stackSp - 560 = s2Buf := by
    rw [hSpW]
    decide
  have hFit : s2CpiLayout.Fits (sW.stackSp - 560) sW.stackSp := by
    have hF0 := hBuf.fits_metasFirst (entries := s2CpiEntries) (views := s2CpiViews)
      (groups := 0) (count := 0) (by decide) (by decide) (by decide)
    rw [hBufEq] at hF0 ⊢
    exact hF0
  have hMems : ∀ a ∈ s2CpiLayout.views, WireAuto.CpiBufAuto.inAccMem a 88 := by
    intro a ha
    simp only [s2CpiLayout, s2CpiViews, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide, by decide⟩
  obtain ⟨s2, sM, sI, sPre, hOp, hM, hI, hX, hWire, hSc, hCfg, _, _, hHdr, hBr, _⟩ :=
    CpiStaging.stageWord (L := s2CpiLayout) (km := 40) (ki := 152) (kd := 544)
      (s2A 9) IxOp.depositInsurance 1000 hBuf hFit hMems
      (hBufEq ▸ rfl) (hBufEq ▸ rfl) (hBufEq ▸ rfl) (by decide) (by decide) (by decide) (by decide)
  rw [hBufEq] at hOp hX hWire hHdr hBr
  have hSetup := s2CpiSetup_of_stage hSpW hT0 hT1 hT2 hT3 hT4 hT5 hT6 hOp hM hI hX
  have hProg := s2PreProg_combine hPre1 hInit hW hSetup
  have hAccPre : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → sPre.mem a = s2FlatMem a := fun a ha => by
    have hGe : sW.stackSp.toNat ≤ a.toNat := by
      rw [hSpW]
      have : (STACK_MEM_HI - 96).toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    exact (hSc.agreeAbove a hGe).trans (hAccW a ha)
  have hTxP : sPre.txDataAllocated = 0 := hSc.txAlloc.trans (hTxW.trans hTx1)
  have hPidP : sPre.callerProgramId = pubkeyToBytes fModProg := hSc.caller.trans (hPidW.trans hPid1)
  have hPrvP : sPre.callerSlotPrivileges = s2Fast.callerSlotPrivileges := hSc.privileges.trans (hPrvW.trans hPrv1)
  have hInvEq := s2Inv_eq_of_pre hAccW hWire hHdr hTxP hPidP hPrvP
  have hMetasEq : decodeCpiMetas sPre.mem (s2Buf + 40) 7 = decodeCpiMetas s2FlatMem (s2Buf + 40) 7 := by
    have hCallEq : s2CpiLayout.call.inv sPre = s2InvLit := by
      have hInf : (s2Buf + UInt64.ofNat (40 + 16 * 7) : Ptr) = s2Infos := by decide
      change decodeCpiInvocation sPre.mem s2Buf (s2Buf + UInt64.ofNat (40 + 16 * 7)) 7 0 0
        sPre.callerProgramId sPre.txDataAllocated sPre.callerSlotPrivileges = s2InvLit
      rw [hInf]
      exact hInvEq
    have hM := hWire.metas
    rw [hCallEq] at hM
    exact hM.trans s2_flat_metas.symm
  have hIxEq : ∀ k < 9, sPre.mem (s2Buf + 544 + UInt64.ofNat k) =
      s2FlatMem (s2Buf + 544 + UInt64.ofNat k) := fun k hk => by
    have hEqL : memReadBytes sPre.mem (s2Buf + 544) 9 = memReadBytes s2FlatMem (s2Buf + 544) 9 :=
      hBr.2.trans s2_flat_ix.symm
    have hGet : ∀ (m : Ptr → UInt8) (j : Nat) (hj : j < 9),
        (memReadBytes m (s2Buf + 544) 9)[j]'(by
          have : (memReadBytes m (s2Buf + 544) 9).length = 9 := by simp [memReadBytes]
          omega) = m (s2Buf + 544 + UInt64.ofNat j) := by
      intro m j hj
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
        simp [memReadBytes, UInt64.add_assoc]
    rw [← hGet sPre.mem k hk, ← hGet s2FlatMem k hk]
    simp only [hEqL]
  exact ⟨sPre, hProg, hInvEq, hMetasEq, hIxEq, hAccPre,
    hCfg.1.trans (hBlW.trans hBl1), hTxP, hSc.handler.trans (hHW.trans hH1),
    hCfg.2.2.trans (hLkW.trans hLk1), hPidP, hPrvP⟩

end Percolator.Verify.TypedInsResolvedExitWitnessDepSetup

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessDepSetup."
