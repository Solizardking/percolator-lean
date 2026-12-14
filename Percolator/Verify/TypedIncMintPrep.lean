import Percolator.Verify.TypedIncPdaSign
import LeanSVM.Verify.ConstructiveCpiFwd

/-! # Constructive SPL Token `MintTo` (Op 7) CPI Stack Prep -/

namespace Percolator.Verify.TypedIncMintPrep

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs
open Percolator.Verify.TypedIncMintCpiA Percolator.Verify.TypedIncPdaSign

theorem mintPrep_exec {tokProg accs3Ptr mint dest auth amount signersPtr : UInt64}
    {sA s0 : SvmState}
    (hHand : sA.cpiHandler = defaultCpiHandler)
    (hBase : sA.cpiBaselineMem = none) (hAlloc : sA.txDataAllocated = 0)
    (hLink : sA.linkedCalleeProgs = [])
    (hSpLo : 272 ≤ sA.stackSp.toNat) (hSpHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hAcc0 : sA.readU64 accs3Ptr = mint) (hAcc1 : sA.readU64 (accs3Ptr + 8) = dest)
    (hAcc2 : sA.readU64 (accs3Ptr + 16) = auth)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 88 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthNW : auth.toNat + 88 < 2 ^ 64) :
    let b := sA.stackSp - 272
    ∃ sPrep : SvmState,
      (∀ sPost, sysInvokeSignedC b (b + 88) 3 signersPtr 1 sPrep = .ok 0 sPost →
        mirrorExecMintTo tokProg accs3Ptr amount signersPtr sA = .ok () sPost) ∧
      (∀ x, ¬ inSpanNat b 272 x → sPrep.mem x = sA.mem x) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x) ∧
      sPrep.cpiHandler = defaultCpiHandler ∧ sPrep.cpiBaselineMem = none ∧
      sPrep.txDataAllocated = 0 ∧ sPrep.linkedCalleeProgs = [] ∧
      sPrep.callerProgramId = sA.callerProgramId ∧
      sPrep.callerSlotPrivileges = sA.callerSlotPrivileges ∧
      let inv := decodeCpiInvocation sPrep.mem b (b + 88) 3 signersPtr 1
        sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
      inv.progKeyPtr = AccountView.keyPtr tokProg ∧
      inv.metasPtr = b + 40 ∧ inv.metasLen = 3 ∧
      inv.dataPtr = b + 256 ∧ inv.dataLen = 9 ∧
      sPrep.mem (b + 256) = 7 ∧ memReadU64 sPrep.mem (b + 256 + 1) = amount ∧
      inv.infos = [tcInfo s0 (b + 88) mint, tcInfo s0 (b + 144) dest, tcInfo s0 (b + 200) auth] ∧
      decodeCpiMetas sPrep.mem (b + 40) 3 =
        [⟨AccountView.keyPtr mint, true, false⟩, ⟨AccountView.keyPtr dest, true, false⟩,
         ⟨AccountView.keyPtr auth, false, true⟩] := by
  intro b
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h272 : (272 : UInt64).toNat = 272 := rfl
  have hSpSub : b.toNat = sA.stackSp.toNat - 272 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    rfl
  have hBufNW : b.toNat + 272 ≤ STACK_MEM_HI.toNat := by omega
  have hP : ∀ c : UInt64, c.toNat ≤ 272 → (b + c).toNat = b.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have hNW : ∀ (c : UInt64) (w : Nat), c.toNat + w ≤ 272 → (b + c).toNat + w ≤ 2 ^ 64 := by
    intro c w hcw
    rw [hP c (by omega)]
    omega
  have hAllocOk : stackAlloc 272 sA = .ok b { sA with stackSp := b } := rfl
  let s1 := { sA with stackSp := b }
  let sD0 := s1.writeU8 (b + 256) 7
  let sD1 := sD0.writeU64 (b + 256 + 1) amount
  obtain ⟨sM0, hM0, hBM0, hAM0, hLM0⟩ := writeMeta_total (b + 40) mint 1 0 sD1
  obtain ⟨sM1, hM1, hBM1, hAM1, hLM1⟩ := writeMeta_total (b + 56) dest 1 0 sM0
  obtain ⟨sM2, hM2, hBM2, hAM2, hLM2⟩ := writeMeta_total (b + 72) auth 0 1 sM1
  obtain ⟨sI0, hI0, hBI0, hAI0, hLI0⟩ := writeAccountInfo_total (b + 88) mint sM2
  obtain ⟨sI1, hI1, hBI1, hAI1, hLI1⟩ := writeAccountInfo_total (b + 144) dest sI0
  obtain ⟨sI2, hI2, hBI2, hAI2, hLI2⟩ := writeAccountInfo_total (b + 200) auth sI1
  obtain ⟨sPrep, hIx, hBIx, hAIx, hLIx⟩ :=
    writeInstruction_total b (AccountView.keyPtr tokProg) (b + 40) 3 (b + 256) 9 sI2
  have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (hNW 40 16 (by decide)) hM0
  have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (hNW 56 16 (by decide)) hM1
  have hS_M2 := writeMeta_ok_spec _ _ _ _ _ _ (hNW 72 16 (by decide)) hM2
  have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (hNW 88 56 (by decide)) hI0
  have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (hNW 144 56 (by decide)) hI1
  have hS_I2 := writeAccountInfo_ok_spec _ _ _ _ (hNW 200 56 (by decide)) hI2
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have h256 := ptr_add (b := b) 256 256 (by omega)
  have h257 : (b + 256 + 1).toNat = b.toNat + 257 := by
    rw [ptr_add 1 1 (by omega), h256]
  have hWData : ∀ x, ¬ inSpanNat (b + 256) 9 x → sD1.mem x = sA.mem x := fun x hx => by
    show (sD0.writeU64 (b + 256 + 1) amount).mem x = sA.mem x
    rw [mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => hx ⟨by
        have := hin.1
        omega, by
        have := hin.2
        have : (8 : UInt64).toNat = 8 := rfl
        omega⟩),
      mem_writeU8_ne _ _ x _ (fun h => hx ⟨by
        rw [h]
        exact Nat.le_refl _, by
        rw [h]
        omega⟩)]
  have hSub : ∀ (c : UInt64) (len : Nat) (x : UInt64), c.toNat + len ≤ 272 →
      ¬ inSpanNat b 272 x → ¬ inSpanNat (b + c) len x := fun c len x hcl hx hin =>
    hx ⟨by
      have := hin.1
      rw [hP c (by omega)] at this
      omega, by
      have := hin.2
      rw [hP c (by omega)] at this
      omega⟩
  have hPrepOut : ∀ x, ¬ inSpanNat b 272 x → sPrep.mem x = sA.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by
        unfold inSpanNat at hin
        omega⟩),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hSub 200 51 x (by decide) hx),
      hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hSub 144 51 x (by decide) hx),
      hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hSub 88 51 x (by decide) hx),
      hS_M2.2.2.2.2.2.2.2 x (hSub 72 10 x (by decide) hx),
      hS_M1.2.2.2.2.2.2.2 x (hSub 56 10 x (by decide) hx),
      hS_M0.2.2.2.2.2.2.2 x (hSub 40 10 x (by decide) hx),
      hWData x (hSub 256 9 x (by decide) hx)]
  have hStepAbv : ∀ (st1 st2 : SvmState) (c : UInt64) (len : Nat), c.toNat + len ≤ 272 →
      (∀ x, ¬ inSpanNat (b + c) len x → st2.mem x = st1.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st1.mem x = s0.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st2.mem x = s0.mem x) := fun st1 st2 c len hcl h1 h2 x hx => by
    rw [h1 x fun hin => by
      unfold inSpanNat at hin
      rw [hP c (by omega)] at hin
      omega]
    exact h2 x hx
  have hAbvD1 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sD1.mem x = s0.mem x :=
    fun x hx => (stack_preserves_above_accLo (by omega) hWData x hx).trans (hAbvA x hx)
  have hAbvM2 := hStepAbv _ _ 72 10 (by decide) hS_M2.2.2.2.2.2.2.2
    (hStepAbv _ _ 56 10 (by decide) hS_M1.2.2.2.2.2.2.2
      (hStepAbv _ _ 40 10 (by decide) hS_M0.2.2.2.2.2.2.2 hAbvD1))
  have hAbvI0 := hStepAbv _ _ 88 51 (by decide) hS_I0.2.2.2.2.2.2.2.2.2.2.2 hAbvM2
  have hAbvI1 := hStepAbv _ _ 144 51 (by decide) hS_I1.2.2.2.2.2.2.2.2.2.2.2 hAbvI0
  have hRSub : ∀ (c1 : UInt64) (l1 : Nat) (c2 : UInt64) (l2 : Nat),
      c1.toNat + l1 ≤ 272 → c2.toNat + l2 ≤ 272 →
      (c1.toNat + l1 ≤ c2.toNat ∨ c2.toNat + l2 ≤ c1.toNat) →
      ∀ x, inSpanNat (b + c1) l1 x → ¬ inSpanNat (b + c2) l2 x :=
    fun c1 l1 c2 l2 h1 h2 hd x hx hin => by
      unfold inSpanNat at hx hin
      rw [hP c1 (by omega)] at hx
      rw [hP c2 (by omega)] at hin
      omega
  have hIxMiss : ∀ (c : UInt64) (len : Nat), 40 ≤ c.toNat → c.toNat + len ≤ 272 → ∀ x,
      inSpanNat (b + c) len x → ¬ inSpanNat b 40 x := fun c len hc1 hc2 x hx hin => by
    unfold inSpanNat at hx hin
    rw [hP c (by omega)] at hx
    omega
  have hDataEq : ∀ x, inSpanNat (b + 256) 9 x → sPrep.mem x = sD1.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (hIxMiss 256 9 (by decide) (by decide) x hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 256 9 200 51 (by decide) (by decide) (by decide) x hx),
      hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 256 9 144 51 (by decide) (by decide) (by decide) x hx),
      hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 256 9 88 51 (by decide) (by decide) (by decide) x hx),
      hS_M2.2.2.2.2.2.2.2 x (hRSub 256 9 72 10 (by decide) (by decide) (by decide) x hx),
      hS_M1.2.2.2.2.2.2.2 x (hRSub 256 9 56 10 (by decide) (by decide) (by decide) x hx),
      hS_M0.2.2.2.2.2.2.2 x (hRSub 256 9 40 10 (by decide) (by decide) (by decide) x hx)]
  have hMetaEq : ∀ (c : UInt64) (st : SvmState), c = 40 ∧ st = sM0 ∨ c = 56 ∧ st = sM1 ∨ c = 72 ∧ st = sM2 →
      ∀ x, inSpanNat (b + c) 10 x → sPrep.mem x = st.mem x := fun c st hc x hx => by
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (hIxMiss 40 10 (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 40 10 200 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 40 10 144 51 (by decide) (by decide) (by decide) x hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 40 10 88 51 (by decide) (by decide) (by decide) x hx),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 40 10 72 10 (by decide) (by decide) (by decide) x hx),
        hS_M1.2.2.2.2.2.2.2 x (hRSub 40 10 56 10 (by decide) (by decide) (by decide) x hx)]
    · rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (hIxMiss 56 10 (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 56 10 200 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 56 10 144 51 (by decide) (by decide) (by decide) x hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 56 10 88 51 (by decide) (by decide) (by decide) x hx),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 56 10 72 10 (by decide) (by decide) (by decide) x hx)]
    · rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (hIxMiss 72 10 (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 72 10 200 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 72 10 144 51 (by decide) (by decide) (by decide) x hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 72 10 88 51 (by decide) (by decide) (by decide) x hx)]
  have hRS0 := accHeader_eq_of_above hMintLo (by omega) hAbvM2
  have hRS1 := accHeader_eq_of_above hDstLo (by omega) hAbvI0
  have hRS2 := accHeader_eq_of_above hAuthLo (by omega) hAbvI1
  refine ⟨sPrep, ?_, hPrepOut, fun x hx => (stack_preserves_above_accLo hBufNW hPrepOut x hx).trans (hAbvA x hx),
    by
      rw [hS_Ix.2.1, hS_I2.2.1, hS_I1.2.1, hS_I0.2.1, hS_M2.2.1, hS_M1.2.1, hS_M0.2.1]
      exact hHand,
    by
      rw [hBIx, hBI2, hBI1, hBI0, hBM2, hBM1, hBM0]
      exact hBase,
    by
      rw [hAIx, hAI2, hAI1, hAI0, hAM2, hAM1, hAM0]
      exact hAlloc,
    by
      rw [hLIx, hLI2, hLI1, hLI0, hLM2, hLM1, hLM0]
      exact hLink,
    by
      rw [hS_Ix.2.2.1, hS_I2.2.2.1, hS_I1.2.2.1, hS_I0.2.2.1, hS_M2.2.2.1, hS_M1.2.2.1, hS_M0.2.2.1]
      rfl,
    by
      rw [writeInstruction_callerSlotPrivileges hIx, writeAccountInfo_callerSlotPrivileges hI2,
        writeAccountInfo_callerSlotPrivileges hI1, writeAccountInfo_callerSlotPrivileges hI0,
        writeMeta_callerSlotPrivileges hM2, writeMeta_callerSlotPrivileges hM1,
        writeMeta_callerSlotPrivileges hM0]
      rfl,
    hS_Ix.2.2.2.2.1, hS_Ix.2.2.2.2.2.1, hS_Ix.2.2.2.2.2.2.1, hS_Ix.2.2.2.2.2.2.2.1, hS_Ix.2.2.2.2.2.2.2.2.1,
    ?_, ?_, ?_, ?_⟩
  · intro sPost hSys
    unfold mirrorExecMintTo
    apply bind_step_u (show loadU64 accs3Ptr 0 sA = .ok mint sA from by
      simpa [loadU64, rawLoadU64, u64_add_0] using congrArg (SvmStep.ok · sA) hAcc0)
    apply bind_step_u (show loadU64 accs3Ptr 8 sA = .ok dest sA from congrArg (SvmStep.ok · sA) hAcc1)
    apply bind_step_u (show loadU64 accs3Ptr 16 sA = .ok auth sA from congrArg (SvmStep.ok · sA) hAcc2)
    apply bind_step_u hAllocOk
    apply bind_step_u (show storeU8 (b + 256) 0 7 s1 = .ok () sD0 from by
      simp [storeU8, rawStoreU8, sD0])
    apply bind_step_u (show storeU64 (b + 256) 1 amount sD0 = .ok () sD1 from rfl)
    apply bind_step_u hM0
    apply bind_step_u (by simpa [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl] using hM1)
    apply bind_step_u (by simpa [u64_add_assoc, show (40 : UInt64) + 32 = 72 from rfl] using hM2)
    apply bind_step_u hI0
    apply bind_step_u (by simpa [u64_add_assoc, show (88 : UInt64) + 56 = 144 from rfl] using hI1)
    apply bind_step_u (by simpa [u64_add_assoc, show (88 : UInt64) + 112 = 200 from rfl] using hI2)
    apply bind_step_u hIx
    apply bind_step_u hSys
    rfl
  · rw [hDataEq _ ⟨Nat.le_refl _, by omega⟩]
    show (sD0.writeU64 (b + 256 + 1) amount).mem (b + 256) = 7
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by
        unfold inSpan at hin
        omega), mem_writeU8_same]
  · rw [memReadU64_eq_readU64, readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sD1) (by omega) (fun x hx => by
      unfold inSpan at hx
      have : (8 : UInt64).toNat = 8 := rfl
      exact hDataEq x ⟨by omega, by omega⟩)]
    exact SvmState.readU64_writeU64_same sD0 (b + 256 + 1) amount
  · show decodeCpiInfos sPrep.mem (b + 88) 3 = _
    simp only [decodeCpiInfos,
      (u64_add_assoc b 88 56).trans (congrArg (b + ·) (show (88 : UInt64) + 56 = 144 from rfl)),
      (u64_add_assoc b 144 56).trans (congrArg (b + ·) (show (144 : UInt64) + 56 = 200 from rfl))]
    refine congrArg (· :: _) ?_ |>.trans (congrArg (_ :: ·) ?_)
    · exact decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI0) (s0 := s0) (ptr := b + 88) (acc := mint)
        (Nat.lt_of_lt_of_le (by omega) (hNW 88 56 (by decide))) (fun x hx => by
          rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (hIxMiss 88 51 (by decide) (by decide) x hx),
            hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 88 51 200 51 (by decide) (by decide) (by decide) x hx),
            hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 88 51 144 51 (by decide) (by decide) (by decide) x hx)])
        hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.1.trans hRS0.1) hS_I0.2.2.2.2.2.2.2.1
        hS_I0.2.2.2.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.1)
        (hS_I0.2.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.2)
    · refine congrArg (· :: _) ?_ |>.trans (congrArg (_ :: ·) ?_)
      · exact decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI1) (s0 := s0) (ptr := b + 144) (acc := dest)
          (Nat.lt_of_lt_of_le (by omega) (hNW 144 56 (by decide))) (fun x hx => by
            rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (hIxMiss 144 51 (by decide) (by decide) x hx),
              hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 144 51 200 51 (by decide) (by decide) (by decide) x hx)])
          hS_I1.2.2.2.2.1 hS_I1.2.2.2.2.2.1 (hS_I1.2.2.2.2.2.2.1.trans hRS1.1) hS_I1.2.2.2.2.2.2.2.1
          hS_I1.2.2.2.2.2.2.2.2.1 (hS_I1.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.1)
          (hS_I1.2.2.2.2.2.2.2.2.2.2.1.trans hRS1.2.2)
      · exact congrArg (· :: []) (decodeOneInfo_eq (sPrep := sPrep) (sInfo := sI2) (s0 := s0) (ptr := b + 200)
          (acc := auth) (Nat.lt_of_lt_of_le (by omega) (hNW 200 56 (by decide)))
          (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x (hIxMiss 200 51 (by decide) (by decide) x hx))
          hS_I2.2.2.2.2.1 hS_I2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.1.trans hRS2.1) hS_I2.2.2.2.2.2.2.2.1
          hS_I2.2.2.2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.1)
          (hS_I2.2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.2))
  · have hM : ∀ (c : UInt64) (st : SvmState),
        (c = 40 ∧ st = sM0 ∨ c = 56 ∧ st = sM1 ∨ c = 72 ∧ st = sM2) →
        ∀ (a : AccountView) (w sg : UInt8), st.readU64 (b + c) = AccountView.keyPtr a →
        st.mem (b + c + 8) = w → st.mem (b + c + 9) = sg →
        memReadU64 sPrep.mem (b + c) = AccountView.keyPtr a ∧
          sPrep.mem (b + c + 8) = w ∧ sPrep.mem (b + c + 9) = sg := fun c st hc a w sg hK hW hSg => by
      have hCn : c.toNat + 10 ≤ 272 := by
        rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · decide
        · decide
        · decide
      have hBC := hP c (by omega)
      have hK' : memReadU64 sPrep.mem (b + c) = AccountView.keyPtr a := by
        rw [memReadU64_eq_readU64, readU64_eq_of_memEqRange (s1 := sPrep) (s2 := st) (hNW c 8 (by omega))
          (fun x hx => hMetaEq c st hc x ⟨hx.1, by
            have := hx.2
            have : (8 : UInt64).toNat = 8 := rfl
            omega⟩), hK]
      have hW' : sPrep.mem (b + c + 8) = w :=
        (hMetaEq c st hc _ ⟨by
          rw [ptr_add 8 8 (by omega)]
          omega, by
          rw [ptr_add 8 8 (by omega)]
          omega⟩).trans hW
      have hSg' : sPrep.mem (b + c + 9) = sg :=
        (hMetaEq c st hc _ ⟨by
          rw [ptr_add 9 9 (by omega)]
          omega, by
          rw [ptr_add 9 9 (by omega)]
          omega⟩).trans hSg
      exact ⟨hK', hW', hSg'⟩
    have h0 := hM 40 sM0 (Or.inl ⟨rfl, rfl⟩) mint 1 0 hS_M0.2.2.2.2.1 hS_M0.2.2.2.2.2.1 hS_M0.2.2.2.2.2.2.1
    have h1 := hM 56 sM1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) dest 1 0 hS_M1.2.2.2.2.1 hS_M1.2.2.2.2.2.1 hS_M1.2.2.2.2.2.2.1
    have h2 := hM 72 sM2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) auth 0 1 hS_M2.2.2.2.2.1 hS_M2.2.2.2.2.2.1 hS_M2.2.2.2.2.2.2.1
    have h56 : b + 40 + 16 = b + 56 := by
      rw [u64_add_assoc]
      rfl
    have h72 : b + 56 + 16 = b + 72 := by
      rw [u64_add_assoc]
      rfl
    simp only [decodeCpiMetas, h56, h72, h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
    rfl

end Percolator.Verify.TypedIncMintPrep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncMintPrep."
