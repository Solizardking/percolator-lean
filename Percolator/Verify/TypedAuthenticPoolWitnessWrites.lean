import Percolator.Verify.TypedAuthenticPoolWitnessDepW
import Percolator.Verify.AbstractAuthenticLinkedStage

/-!
Stages `cpiDepSetup` on `sW` via `CpiStaging.stageWord`, yielding the complete pre-CPI state `sPre`
with `witPreProg witFlatInit = .ok (witBuf, witInfos, 100, 100, 600, 500) sPre`, full
`MemStackOr witFlatInit sPre witPreWrite`, `insPool.totalShares = 600`, and exact `CpiInvokeSpec`
+ `BytesReady` for the 7-account Core CPI.
-/
namespace Percolator.Verify.TypedAuthenticPoolWitnessWrites

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedAuthenticCoreReplayPrims Percolator.Verify.AbstractAuthenticModuleDepositStage
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticLinkedStage
open Percolator.Verify.TypedAuthenticPoolWitnessSetup Percolator.Verify.TypedAuthenticPoolWitnessCore
open Percolator.Verify.TypedAuthenticPoolWitnessCoreRun Percolator.Verify.TypedAuthenticPoolWitnessMod
open Percolator.Verify.TypedAuthenticPoolWitnessPre Percolator.Verify.TypedAuthenticPoolWitnessDepW
open ConstructiveAuto TxForward SymExec FrameAuto

def witCpiEntries : List MetaEntry :=
  [(witA 3, 1, 0), (witA 4, 1, 0), (witA 2, 0, 1), (witA 5, 1, 0),
   (witA 6, 0, 0), (witA 7, 1, 0), (witA 8, 0, 0)]

def witCpiViews : List AccountView :=
  [witA 3, witA 4, witA 2, witA 5, witA 6, witA 7, witA 8]

def witCpiLayout : CpiBufLayout :=
  metasFirstLayout witBuf witCpiEntries witCpiViews 0 0

private theorem cpiDepSetup_of_stage {sW s2 sM sI sPre : SvmState}
    (hSpW : sW.stackSp = STACK_MEM_HI - 96)
    (hT0 : sW.readU64 (STACK_MEM_HI - 96 + 0) = witA 3)
    (hT1 : sW.readU64 (STACK_MEM_HI - 96 + 8) = witA 4)
    (hT2 : sW.readU64 (STACK_MEM_HI - 96 + 16) = witA 2)
    (hT3 : sW.readU64 (STACK_MEM_HI - 96 + 24) = witA 5)
    (hT4 : sW.readU64 (STACK_MEM_HI - 96 + 32) = witA 6)
    (hT5 : sW.readU64 (STACK_MEM_HI - 96 + 40) = witA 7)
    (hT6 : sW.readU64 (STACK_MEM_HI - 96 + 48) = witA 8)
    (hOp : (storeU8 (witBuf + 544) 0 IxOp.depositInsurance >>= fun _ =>
        storeU64 (witBuf + 544) 1 100) { sW with stackSp := witBuf } = .ok () s2)
    (hM : writeMetasList witCpiLayout.metasPtr witCpiLayout.entries s2 = .ok () sM)
    (hI : writeInfosList witCpiLayout.infosPtr witCpiLayout.views sM = .ok () sI)
    (hX : CPI.writeInstruction witBuf (witA 9).keyPtr witCpiLayout.metasPtr
      (UInt64.ofNat witCpiLayout.entries.length) (witBuf + 544) 9 sI = .ok () sPre) :
    cpiDepSetup (witA 9) (STACK_MEM_HI - 96) 100 IxOp.depositInsurance sW =
      .ok (witBuf, witInfos) sPre := by
  unfold cpiDepSetup
  have hLd {β : Type} (p off : Ptr) (f : UInt64 → SolanaM β) (st : SvmState) :
      (loadU64 p off >>= f) st = f (st.readU64 (p + off)) st := rfl
  have hB1 : ∀ {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (st st' : SvmState) (a : α),
      m st = .ok a st' → (m >>= f) st = f a st' := fun _ _ _ _ _ h => by
    simp only [Bind.bind, SolanaM.bind, h]
  rw [hLd, hLd, hLd, hLd, hLd, hLd, hLd, hT0, hT1, hT2, hT3, hT4, hT5, hT6]
  have hAl : stackAlloc 560 sW = .ok witBuf { sW with stackSp := witBuf } := by
    have hAl560 : (((560 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8) = 560 := rfl
    have hSubB : (STACK_MEM_HI - 96 - 560 : Ptr) = witBuf := by decide
    unfold stackAlloc rawStackAlloc
    dsimp only
    rw [hSpW, hAl560, hSubB]
  have hInf : (witBuf + 152 : Ptr) = witInfos := by decide
  have hComb : ((storeU8 (witBuf + 544) 0 IxOp.depositInsurance >>= fun _ =>
        storeU64 (witBuf + 544) 1 100) >>= fun _ =>
      writeMetasList witCpiLayout.metasPtr witCpiLayout.entries >>= fun _ =>
      writeInfosList witCpiLayout.infosPtr witCpiLayout.views >>= fun _ =>
      CPI.writeInstruction witBuf (witA 9).keyPtr witCpiLayout.metasPtr
        (UInt64.ofNat witCpiLayout.entries.length) (witBuf + 544) 9 >>= fun _ =>
      pure (witBuf, witBuf + 152)) { sW with stackSp := witBuf } = .ok (witBuf, witBuf + 152) sPre := by
    rw [hB1 _ _ _ _ _ hOp, hB1 _ _ _ _ _ hM, hB1 _ _ _ _ _ hI, hB1 _ _ _ _ _ hX]
    rfl
  rw [hB1 _ _ _ _ _ hAl, ← hInf]
  simpa only [witCpiLayout, witCpiEntries, witCpiViews, metasFirstLayout, writeMetasList,
    writeInfosList, bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using hComb

private theorem witPreProg_combine {s sW sPre : SvmState}
    (h1 : depPreInit 0 ACC_MEM_LO s = .ok (witAccs, 100, 100, 600, 500) s)
    (h2 : depInitReceipt (witA 1) (witA 0) (witA 2) s = .ok () s)
    (h3 : depWrites witAccs 100 600 s = .ok (STACK_MEM_HI - 96) sW)
    (h4 : cpiDepSetup (witA 9) (STACK_MEM_HI - 96) 100 IxOp.depositInsurance sW =
      .ok (witBuf, witInfos) sPre) :
    witPreProg s = .ok (witBuf, witInfos, 100, 100, 600, 500) sPre := by
  unfold witPreProg
  have hR : witAccs.receipt = witA 1 := rfl
  have hP : witAccs.pool = witA 0 := rfl
  have hO : witAccs.owner = witA 2 := rfl
  have hC : witAccs.core = witA 9 := rfl
  simp only [Bind.bind, SolanaM.bind, h1, hR, hP, hO, hC, h2, h3,
    poolDepositOp, beq_self_eq_true, ↓reduceIte, h4, Pure.pure, SolanaM.pure]

theorem wit_preProg_ok :
    ∃ sW sPre,
      witPreProg witFlatInit = .ok (witBuf, witInfos, 100, 100, 600, 500) sPre ∧
      MemStackOr witFlatInit sW witPreWrite ∧ MemStackOr witFlatInit sPre witPreWrite ∧
      sPre.readU64 (dataPtr (witA 0) + 16) = 600 ∧
      CpiInvokeSpec sW sPre witCpiLayout.call (witA 9) ⟨witBuf + 544, 9⟩ witCpiEntries witCpiViews ∧
      IxHdrReady sPre witBuf (witA 9).keyPtr (witBuf + 40) 7 (witBuf + 544) 9 ∧
      BytesReady sPre (witBuf + 544) ([IxOp.depositInsurance] ++ u64ToLeBytes 100) ∧
      sPre.cpiBaselineMem = none ∧ sPre.txDataAllocated = 0 ∧ sPre.cpiHandler = witCpi ∧
      sPre.linkedCalleeProgs = [pubkeyToBytes concreteTypedWorld.progId] ∧
      sPre.callerProgramId = pubkeyToBytes witModId ∧
      sPre.callerSlotPrivileges = witFlatInit.callerSlotPrivileges := by
  obtain ⟨sW, hW, hMW, hTotW, hSpW, hT0, hT1, hT2, hT3, hT4, hT5, hT6,
      hBlW, hTxW, hCpiW, hLkW, hPidW, hPrvW⟩ :=
    depWrites_ok_gen (s := witFlatInit) rfl rfl
      (flat_rdU64 (dataPtr (witA 1) + InsRecOff.shares) 0 (by decide))
      (flat_rdU64 (dataPtr (witA 1) + InsRecOff.minShares) 0 (by decide))
  have hRoom : (560 : UInt64).toNat ≤ sW.stackSp.toNat ∧ sW.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    ⟨by
      rw [hSpW]
      decide, by
      rw [hSpW]
      decide⟩
  have hNz : (560 : UInt64) < sW.stackSp := by
    rw [hSpW]
    decide
  have hBuf := CpiScratchBudget.of_room hRoom hNz
  have hBufEq : sW.stackSp - 560 = witBuf := by
    rw [hSpW]
    decide
  have hFit : witCpiLayout.Fits (sW.stackSp - 560) sW.stackSp := by
    have hF0 := hBuf.fits_metasFirst (entries := witCpiEntries) (views := witCpiViews)
      (groups := 0) (count := 0) (by decide) (by decide) (by decide)
    rw [hBufEq] at hF0 ⊢
    exact hF0
  have hMems : ∀ a ∈ witCpiLayout.views, WireAuto.CpiBufAuto.inAccMem a 88 := by
    intro a ha
    simp only [witCpiLayout, witCpiViews, metasFirstLayout, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide, by decide⟩
  obtain ⟨s2, sM, sI, sPre, hOp, hM, hI, hX, hWire, hSc, hCfg, _, _, hHdr, hBr, _⟩ :=
    CpiStaging.stageWord (L := witCpiLayout) (km := 40) (ki := 152) (kd := 544)
      (witA 9) IxOp.depositInsurance 100 hBuf hFit hMems
      (by rw [hBufEq]
          rfl) (by rw [hBufEq]
                   rfl) (by rw [hBufEq]
                            rfl) (by decide) (by decide) (by decide) (by decide)
  rw [hBufEq] at hOp hX hWire hHdr hBr
  have hSetup := cpiDepSetup_of_stage hSpW hT0 hT1 hT2 hT3 hT4 hT5 hT6 hOp hM hI hX
  have hPreProg := witPreProg_combine wit_depPreInit_ok wit_depInitReceipt_ok hW hSetup
  have hMPre : MemStackOr witFlatInit sPre witPreWrite :=
    mso_trans hMW fun x hx => hSc.agreeAbove x (by
      have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hLt => hx (Or.inl hLt)
      rw [hSpW]
      have : (STACK_MEM_HI - 96).toNat ≤ STACK_MEM_HI.toNat := by decide
      omega)
  have hTotPre : sPre.readU64 (dataPtr (witA 0) + 16) = 600 := by
    rw [← hTotW]
    exact readU64_eq_of_memEqRange (by decide) fun y hy => hSc.agreeAbove y (by
      unfold inSpan at hy
      have : (STACK_MEM_HI - 96).toNat ≤ (dataPtr (witA 0) + 16).toNat := by decide
      rw [hSpW]
      omega)
  exact ⟨sW, sPre, hPreProg, hMW, hMPre, hTotPre, hWire, hHdr, hBr,
    hCfg.1.trans hBlW, hSc.txAlloc.trans hTxW, hSc.handler.trans hCpiW,
    hCfg.2.2.trans hLkW, hSc.caller.trans hPidW, hSc.privileges.trans hPrvW⟩

end Percolator.Verify.TypedAuthenticPoolWitnessWrites
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticPoolWitnessWrites."
