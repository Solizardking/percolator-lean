import Percolator.Verify.AbstractIncSubmitCore

/-! # Constructive PDA, Clock, and `mulDiv64` Prefix for `SubmitReceipt` (Op 2) -/

namespace Percolator.Verify.AbstractIncSubmitPda

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrims
open Percolator.Verify.TypedGovPdaBuf Percolator.Verify.TypedGovPdaExec
open Percolator.Verify.TypedGovExecHelp Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.AbstractIncSafetyData
open Percolator.Verify.AbstractIncSubmitRun

/-- Execute both `checkPdaKey` calls, `getClockSlot`, `claimOpenSlot`, and `mulDiv64` for `SubmitReceipt`. -/
theorem submit_pda_clk_mul {cfg : IncCfg} {targetKey poolKey chkKey rcptKey ownerKey : Pubkey}
    {c : Chain} {tBump cBump : UInt8} {delta : UInt64}
    (b : TxSlotBundle c (submitMetas cfg.cfgKey targetKey poolKey chkKey rcptKey ownerKey)
      [ownerKey] (submitIx 0) cfg.incProg 6)
    (nd : ∀ i : Fin 6, b.nonDup i = true)
    (h : SubmitPre cfg targetKey poolKey chkKey rcptKey ownerKey c tBump cBump delta) :
    let eStart := cfg.genesisSlot + (incPoolRecord c poolKey).epoch * cfg.epochLenSlots
    let eEnd := eStart + cfg.epochLenSlots
    let cOpen := eEnd + submitGraceSlots cfg.epochLenSlots
    ∃ sPda1 sPda2 sClk sM1,
      checkPdaKey (b.slotPtr 1) b.progIdPtr TAG_INC_TARGET (AccountView.keyPtr (b.slotPtr 0))
        (b.dataPtr 1 + IncentiveTarget.targetKeyOff) 32 b.sPre = .ok () sPda1 ∧
      checkPdaKey (b.slotPtr 3) b.progIdPtr TAG_INC_CHK (AccountView.keyPtr (b.slotPtr 0))
        (AccountView.keyPtr (b.slotPtr 4)) 32 sPda1 = .ok () sPda2 ∧
      getClockSlot sPda2 = .ok c.slot sClk ∧
      claimOpenSlot cfg.genesisSlot cfg.epochLenSlots (incPoolRecord c poolKey).epoch sClk =
        .ok (eStart, eEnd, cOpen) sClk ∧
      decide (c.slot < cOpen) = true ∧
      mulDiv64 (activeShares (byteArrayReadU64 (c.acctOrEmpty rcptKey).data 72)
          (byteArrayReadU64 (c.acctOrEmpty rcptKey).data 88))
        (uncountedSlots (byteArrayReadU64 (c.acctOrEmpty rcptKey).data 104) eStart 0 c.slot eEnd
          (byteArrayReadU64 (c.acctOrEmpty rcptKey).data 112))
        cfg.epochLenSlots sClk = .ok delta sM1 ∧
      MemStackOr b.sPre sM1 (fun _ => False) := by
  intro eStart eEnd cOpen
  have hTgtR := readStruct b (i := 1) (nd 1) (svm_codec IncentiveTarget) (Nat.le_of_eq h.tgtSz.symm)
  have hK0 : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 0)).toNat ∧
      (AccountView.keyPtr (b.slotPtr 0)).toNat + 32 < 2 ^ 64 := keyPtr_bounds b (i := 0) (nd 0)
  have hK1 : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 1)).toNat ∧
      (AccountView.keyPtr (b.slotPtr 1)).toNat + 32 < 2 ^ 64 := keyPtr_bounds b (i := 1) (nd 1)
  have hK3 : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 3)).toNat ∧
      (AccountView.keyPtr (b.slotPtr 3)).toNat + 32 < 2 ^ 64 := keyPtr_bounds b (i := 3) (nd 3)
  have hK4 : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 4)).toNat ∧
      (AccountView.keyPtr (b.slotPtr 4)).toNat + 32 < 2 ^ 64 := keyPtr_bounds b (i := 4) (nd 4)
  have hK0Eq : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = cfg.cfgKey :=
    (slotHeader b (i := 0) (nd 0)).key
  have hK1Eq : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) = targetKey :=
    (slotHeader b (i := 1) (nd 1)).key
  have hK3Eq : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 3)) = chkKey :=
    (slotHeader b (i := 3) (nd 3)).key
  have hK4Eq : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 4)) = rcptKey :=
    (slotHeader b (i := 4) (nd 4)).key
  have hPidB := progIdPtr_bounds b
  have hPidEq : readPubkey b.sPre b.progIdPtr = cfg.incProg :=
    serializeTx_progId_eq c _ [ownerKey] (submitIx 0) cfg.incProg b.hB
  have hTgtKeyPtrB : ACC_MEM_LO.toNat ≤ (b.dataPtr 1 + IncentiveTarget.targetKeyOff).toNat ∧
      (b.dataPtr 1 + IncentiveTarget.targetKeyOff).toNat + 32 < 2 ^ 64 := by
    have hInfo1 := b.slot_info (nd 1)
    have hLo1 : ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat := hInfo1.1
    have hHi1 : (b.slotPtr 1).toNat + 88 + (c.acctOrEmpty targetKey).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
    have hD1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 := dataPtr_toNat_of_lt (by omega)
    have h40 : IncentiveTarget.targetKeyOff.toNat = 40 := rfl
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hAdd : (b.dataPtr 1 + IncentiveTarget.targetKeyOff).toNat = (b.dataPtr 1).toNat + 40 :=
      u64_add_toNat_noWrap (by omega)
    exact ⟨by omega, by omega⟩
  have hPda1Eq : tryFindPda (u32ToLeBytes TAG_INC_TARGET ++
        memReadBytes b.sPre.mem (AccountView.keyPtr (b.slotPtr 0)) 32 ++
        memReadBytes b.sPre.mem (b.dataPtr 1 + IncentiveTarget.targetKeyOff) (32 : UInt64).toNat)
      (memReadBytes b.sPre.mem b.progIdPtr 32) = some (pubkeyToBytes targetKey, tBump) := by
    have hTK : readPubkey b.sPre (b.dataPtr 1 + IncentiveTarget.targetKeyOff) =
        (IncentiveTarget.readBytes (c.acctOrEmpty targetKey).data).targetKey := congrArg IncentiveTarget.targetKey hTgtR
    rw [show (32 : UInt64).toNat = 32 from rfl, memReadBytes_32_eq_pubkeyToBytes,
      memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes, hK0Eq, hPidEq, hTK]
    exact h.tgtPda
  obtain ⟨sPda1, hPda1Ok, hPda1Sp, hPda1Sl, -, -, -, -, -, -, hPda1Fr⟩ :=
    checkPdaKey_ok (s := b.sPre) (acc := b.slotPtr 1) (progId := b.progIdPtr)
      (tag := TAG_INC_TARGET) (k1 := AccountView.keyPtr (b.slotPtr 0))
      (k2 := b.dataPtr 1 + IncentiveTarget.targetKeyOff) (k2Len := 32)
      (expected := targetKey) (bump := tBump)
      (show STACK_MEM_LO.toNat + 104 ≤ STACK_MEM_HI.toNat from by decide) (Nat.le_refl _)
      (show STACK_MEM_HI.toNat % 8 = 0 from by decide)
      hK0.1 hK0.2 (Or.inr hTgtKeyPtrB.1) hTgtKeyPtrB.2 (by decide)
      hPidB.1 hPidB.2 hK1.1 hK1.2 hK1Eq hPda1Eq
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPda1Abv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPda1.mem x = b.sPre.mem x := fun x hx =>
    hPda1Fr x fun hBad => hBad.elim (by omega) False.elim
  have hPkPda1 : ∀ {p : UInt64}, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 < 2 ^ 64 →
      readPubkey sPda1 p = readPubkey b.sPre p := fun hLo hHi =>
    readPubkey_eq_of_mem_agree (by omega) fun x hx => hPda1Abv x (by
      unfold inSpanNat at hx
      omega)
  have hPda2Eq : tryFindPda (u32ToLeBytes TAG_INC_CHK ++
        memReadBytes sPda1.mem (AccountView.keyPtr (b.slotPtr 0)) 32 ++
        memReadBytes sPda1.mem (AccountView.keyPtr (b.slotPtr 4)) (32 : UInt64).toNat)
      (memReadBytes sPda1.mem b.progIdPtr 32) = some (pubkeyToBytes chkKey, cBump) := by
    rw [show (32 : UInt64).toNat = 32 from rfl, memReadBytes_32_eq_pubkeyToBytes,
      memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes,
      hPkPda1 hK0.1 hK0.2, hPkPda1 hK4.1 hK4.2, hPkPda1 hPidB.1 hPidB.2, hK0Eq, hK4Eq, hPidEq]
    exact h.chkPda
  have hK3Pda1 : readPubkey sPda1 (AccountView.keyPtr (b.slotPtr 3)) = chkKey :=
    (hPkPda1 hK3.1 hK3.2).trans hK3Eq
  have hPda1Sp' : sPda1.stackSp = STACK_MEM_HI - 104 := hPda1Sp
  obtain ⟨sPda2, hPda2Ok, hPda2Sp, hPda2Sl, -, -, -, -, -, -, hPda2Fr⟩ :=
    checkPdaKey_ok (s := sPda1) (acc := b.slotPtr 3) (progId := b.progIdPtr)
      (tag := TAG_INC_CHK) (k1 := AccountView.keyPtr (b.slotPtr 0))
      (k2 := AccountView.keyPtr (b.slotPtr 4)) (k2Len := 32)
      (expected := chkKey) (bump := cBump)
      (hPda1Sp' ▸ by decide) (hPda1Sp' ▸ by decide) (hPda1Sp' ▸ by decide)
      hK0.1 hK0.2 (Or.inr hK4.1) hK4.2 (by decide)
      hPidB.1 hPidB.2 hK3.1 hK3.2 hK3Pda1 hPda2Eq
  have hPda2Sp' : sPda2.stackSp = STACK_MEM_HI - 104 - 104 := by rw [hPda2Sp, hPda1Sp']
  obtain ⟨sClk, hClkOk, hClkSp, hClkFr⟩ := getClockSlot_succeeds sPda2
    (hPda2Sp' ▸ by decide) (hPda2Sp' ▸ by decide) (hPda2Sp' ▸ by decide) (hPda2Sp' ▸ by decide)
  have hClkSp' : sClk.stackSp = STACK_MEM_HI - 104 - 104 - 40 := by rw [hClkSp, hPda2Sp']
  have hEStartFit : cfg.genesisSlot.toNat + ((incPoolRecord c poolKey).epoch * cfg.epochLenSlots).toNat < 2 ^ 64 := by
    rw [MathAuto.toNat_mul_eq h.epochFit]
    exact h.eStartFit
  have hEEndFit : eStart.toNat + cfg.epochLenSlots.toNat < 2 ^ 64 := by
    change (cfg.genesisSlot + (incPoolRecord c poolKey).epoch * cfg.epochLenSlots).toNat + _ < 2 ^ 64
    rw [MathAuto.toNat_add_eq hEStartFit, MathAuto.toNat_mul_eq h.epochFit]
    exact h.eEndFit
  have hCOpenFit : eEnd.toNat + (submitGraceSlots cfg.epochLenSlots).toNat < 2 ^ 64 := by
    change (eStart + cfg.epochLenSlots).toNat + _ < 2 ^ 64
    rw [MathAuto.toNat_add_eq hEEndFit, MathAuto.toNat_add_eq hEStartFit,
      MathAuto.toNat_mul_eq h.epochFit, AbstractIncentivesSpecs.submitGraceSlots_toNat]
    exact h.cOpenFit
  have hMulEp : checkedMul64 (incPoolRecord c poolKey).epoch cfg.epochLenSlots sClk =
      .ok ((incPoolRecord c poolKey).epoch * cfg.epochLenSlots) sClk := by
    unfold checkedMul64
    by_cases h0 : (incPoolRecord c poolKey).epoch = 0
    · simp [h0]
    · have hPos : 0 < (incPoolRecord c poolKey).epoch.toNat :=
        Nat.pos_of_ne_zero fun z => h0 (UInt64.toNat_inj.mp z)
      have hDiv : (incPoolRecord c poolKey).epoch * cfg.epochLenSlots / (incPoolRecord c poolKey).epoch =
          cfg.epochLenSlots := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_div, MathAuto.toNat_mul_eq h.epochFit, Nat.mul_div_cancel_left _ hPos])
      simp [h0, hDiv]
      rfl
  have hOpen : claimOpenSlot cfg.genesisSlot cfg.epochLenSlots (incPoolRecord c poolKey).epoch sClk =
      .ok (eStart, eEnd, cOpen) sClk := by
    unfold claimOpenSlot
    exact bind_step hMulEp
      (bind_step (checkedAdd64_ok hEStartFit)
        (bind_step (checkedAdd64_ok hEEndFit)
          (bind_step (checkedAdd64_ok hCOpenFit) rfl)))
  have hBefore : decide (c.slot < cOpen) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by
    change c.slot.toNat < (eEnd + submitGraceSlots cfg.epochLenSlots).toNat
    rw [MathAuto.toNat_add_eq hCOpenFit, MathAuto.toNat_add_eq hEEndFit,
      MathAuto.toNat_add_eq hEStartFit, MathAuto.toNat_mul_eq h.epochFit,
      AbstractIncentivesSpecs.submitGraceSlots_toNat]
    exact h.beforeOpen))
  have hELNe : cfg.epochLenSlots ≠ 0 := fun e => by
    have := h.epochLenPos
    rw [e] at this
    exact Nat.lt_irrefl 0 this
  obtain ⟨dOut, sM1, hMul, hDEq, -, -, hFrM1, -⟩ :=
    MathSpecs.mulDiv64_succeeds_full
      (activeShares (byteArrayReadU64 (c.acctOrEmpty rcptKey).data 72)
        (byteArrayReadU64 (c.acctOrEmpty rcptKey).data 88))
      (uncountedSlots (byteArrayReadU64 (c.acctOrEmpty rcptKey).data 104) eStart 0 c.slot eEnd
        (byteArrayReadU64 (c.acctOrEmpty rcptKey).data 112))
      cfg.epochLenSlots sClk hELNe (h.deltaEq ▸ delta.toNat_lt)
      ⟨hClkSp' ▸ by decide, hClkSp' ▸ by decide⟩
  have hDOut : dOut = delta := UInt64.toNat_inj.mp (hDEq.trans h.deltaEq.symm)
  subst hDOut
  have hFrPre : MemStackOr b.sPre sM1 (fun _ => False) := by
    have hFr12 := memStackOr_trans_same hPda1Fr hPda2Fr
    have hFrClk := memStackOr_trans_same hFr12 fun x hx => hClkFr x fun hin => by
      have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
      unfold inSpan at hin
      rw [hPda2Sp'] at hin
      have : (STACK_MEM_HI - 104 - 104 - 40 : UInt64).toNat + (40 : UInt64).toNat ≤ STACK_MEM_HI.toNat := by decide
      omega
    exact memStackOr_trans_same hFrClk fun x hx => hFrM1 x fun hLt => hx (Or.inl hLt)
  have hSl : sPda2.slot = c.slot := hPda2Sl.trans hPda1Sl
  exact ⟨sPda1, sPda2, sClk, sM1, hPda1Ok, hPda2Ok, hSl ▸ hClkOk, hOpen, hBefore, hMul, hFrPre⟩

end Percolator.Verify.AbstractIncSubmitPda

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncSubmitPda."
