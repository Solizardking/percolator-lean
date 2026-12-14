import Percolator.Verify.TypedAuthenticCorePoolHelpers
import LeanSVM.Verify.Hygiene

/-!
Slot-1 portfolio VM postcondition for compiled Core Op 6 (`handleDepositCollateral`)
and `Core.dispatch` routing for Op 6 / Op 7 on any `ValidSerializedInput cs ACC_MEM_LO specs 9`.
-/

namespace Percolator.Verify.TypedVaultQueueCpiDepVm

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers

private theorem checkDexVaultAndMint_pure {d : Ptr} {m v t : AccountView} {s s' : SvmState}
    (h : Kernels.checkDexVaultAndMint d m v t s = .ok () s') : s' = s := by
  unfold Kernels.checkDexVaultAndMint Kernels.checkTokenProg at h
  svm_symexec h
  exact hpost

private theorem parseIxOnly_valid {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) :
    Input.parseIxOnly ACC_MEM_LO cs = .ok (UInt64.ofNat specs.length, accPtr ACC_MEM_LO specs 0,
      ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩, afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) cs := by
  unfold Input.parseIxOnly Input.numAccounts rawLoadU64
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
  have hSk := hv.skipAccounts_valid 0 (Nat.zero_le _)
  have hO0 : accOffsetNat specs 0 = 0 := by
    cases specs with
    | nil => rfl
    | cons _ _ => rfl
  have hP0 : accPtr ACC_MEM_LO specs 0 = Input.firstAccount ACC_MEM_LO := by
    simp [accPtr, hO0, Input.firstAccount]
  rw [Nat.sub_zero, hP0] at hSk
  rw [hv.numAccsEq, hSk]
  dsimp only
  rw [hv.ixLenEq, hP0]

/-- Route `Core.dispatch` on a 9-byte `ValidSerializedInput` to Op 6 or Op 7. -/
theorem dispatch_collateral_op {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hRun : Core.dispatch ACC_MEM_LO cs = .ok () cs') :
    (cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.depositCollateral →
      handleDepositCollateral ACC_MEM_LO cs = .ok () cs') ∧
    (cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.withdrawCollateral →
      handleWithdrawCollateral ACC_MEM_LO cs = .ok () cs') := by
  unfold Core.dispatch at hRun
  svm_symexec hRun
  cases (parseIxOnly_valid hv).symm.trans hparse
  simp only [u64_add_0] at hRun
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hEq : cs.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = 6 := h
    rw [hEq] at hRun
    simpa [IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio,
      IxOp.depositCollateral] using hRun
  · have hEq : cs.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = 7 := h
    rw [hEq] at hRun
    simpa [IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio,
      IxOp.depositCollateral, IxOp.withdrawCollateral] using hRun

/-- Writing a `UInt64` inside slot 0 (DEX) preserves every byte of slot 1 (portfolio). -/
theorem write_dex_preserves_slot1 {cs t : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd0 : (specs[0]'(by omega)).isDup = false)
    (hSz0 : DexOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat)
    {dOff v : UInt64} (hdB : dOff.toNat + 8 ≤ DexOff.size.toNat)
    {x : Ptr} (hx : inSpanNat (accPtr ACC_MEM_LO specs 1) (specs[1]'(by omega)).stride.toNat x) :
    (t.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff) v).mem x = t.mem x := by
  have h0 := nonDup_slot_bounds hv (k := 0) (by omega) hNd0
  have hD := slot_disj_other hv (i := 0) (j := 1) (by omega) (by omega) (by decide)
  dsimp only at h0
  rw [h0.2.2.1] at h0
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hDD : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hDO : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff).toNat =
      (accPtr ACC_MEM_LO specs 0).toNat + 88 + dOff.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hDD]
  exact mem_writeU64_outside_span t _ x v (by omega) (fun hIn => by
    unfold inSpan at hIn
    unfold inSpanNat at hx
    have : (8 : UInt64).toNat = 8 := rfl
    omega)

/-- Slot-1 portfolio VM postcondition for compiled Core Op 6 (`handleDepositCollateral`). -/
theorem core_depositCollateral_vm_post {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hSp : cs.stackSp = STACK_MEM_HI)
    (hRun : handleDepositCollateral ACC_MEM_LO cs = .ok () cs') :
    ∃ (hLen : 7 ≤ specs.length), (specs[1]'(by omega)).isDup = false ∧
      (specs[1]'(by omega)).isWritable ≠ 0 ∧
      (specs[1]'(by omega)).owner = readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) ∧
      (specs[1]'(by omega)).dataLen = PflOff.size ∧
      let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
      let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
      let cap := cs.readU64 (fData + PflOff.capital)
      cap.toNat + amt.toNat < 2 ^ 64 ∧
      cs'.readU64 (fData + PflOff.capital) = cap + amt ∧
      ∀ x : Ptr, inSpanNat (accPtr ACC_MEM_LO specs 1) (specs[1]'(by omega)).stride.toNat x →
        ¬ inSpan (fData + PflOff.capital) 8 x → cs'.mem x = cs.mem x := by
  unfold handleDepositCollateral at hRun
  obtain ⟨r, sU, hU, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hSU, hLen, hTuple, hNd⟩ := unpack7_valid hv hU
  rw [hSU, hTuple] at hRun
  obtain ⟨-, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨-, hRun⟩ := PeelFrameAuto.bind_checkSigner_ok hRun
  obtain ⟨-, hRun⟩ := PeelFrameAuto.bind_checkWritable_ok hRun
  obtain ⟨hW1, hRun⟩ := PeelFrameAuto.bind_checkWritable_ok hRun
  obtain ⟨⟨-, hSz0, -⟩, hRun⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok hRun
  obtain ⟨⟨hOwn1, hSz1, -⟩, hRun⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok hRun
  obtain ⟨-, hRun⟩ := PeelFrameAuto.bind_requireKeyEq_ok hRun
  obtain ⟨⟨⟩, sVm, hVm, hRun1⟩ := (bind_ok_iff ..).mp hRun
  rw [checkDexVaultAndMint_pure hVm] at hRun1
  obtain ⟨-, hRun2⟩ := PeelFrameAuto.bind_requireKeyNe_ok hRun1
  svm_symexec hRun2 3
  obtain ⟨_, t, hXfer, hRun⟩ := (bind_ok_iff ..).mp hRun2
  have hS0 := hv.slotsValid 0 (by omega)
  have hS1 := hv.slotsValid 1 (by omega)
  simp only [ValidAccSlot, hNd ⟨0, by decide⟩, hNd ⟨1, by decide⟩, Bool.false_eq_true, ↓reduceIte] at hS0 hS1
  have hW1' : (specs[1]'(by omega)).isWritable ≠ 0 := fun hz => hW1 (hS1.2.2.1.trans hz)
  have hOwn1' : (specs[1]'(by omega)).owner = readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) :=
    hS1.2.2.2.2.2.1.symm.trans hOwn1
  have hSz0' : DexOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat := by
    rw [← hS0.2.2.2.2.2.2.2.1, hSz0]
    exact Nat.le_refl _
  have hSz1' : (specs[1]'(by omega)).dataLen = PflOff.size := hS1.2.2.2.2.2.2.2.1.symm.trans hSz1
  have hStHi : 376 ≤ STACK_MEM_HI.toNat := by decide
  have hX := tokenTransferChecked_preserves_slot1 hv hLen hNd (jSrc := ⟨3, by decide⟩) (jMint := ⟨4, by decide⟩)
    (jDst := ⟨5, by decide⟩) (jAuth := ⟨2, by decide⟩) (by decide) (by decide) (by decide) (by decide)
    ⟨by rw [hSp]
        omega, by rw [hSp]
                  exact Nat.le_refl _⟩ hXfer
  unfold Dex.add_vaultBalance Dex.add_totalCapital PortfolioHeader.add_capital at hRun
  obtain ⟨r1, _, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨-, -, -, rfl⟩ := (addU64AtErr_ok_iff ..).mp h1
  obtain ⟨r2, _, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨-, -, -, rfl⟩ := (addU64AtErr_ok_iff ..).mp h2
  obtain ⟨r3, _, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hOv, hr3, -, rfl⟩ := (addU64AtErr_ok_iff ..).mp h3
  obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hRun
  have h1b := nonDup_slot_bounds hv (k := 1) (by omega) (hNd ⟨1, by decide⟩)
  dsimp only at h1b
  rw [h1b.2.2.1, hSz1'] at h1b
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hCapO : PflOff.capital.toNat = 88 := rfl
  have hPflS : PflOff.size.toNat = 976 := rfl
  have hD1 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hFC : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 176 := by
    rw [u64_add_toNat_noWrap (by omega), hD1, hCapO]
  have hPreEq (x : Ptr) (hx : inSpanNat (accPtr ACC_MEM_LO specs 1) (specs[1]'(by omega)).stride.toNat x) :
      ((t.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + Dex.vaultBalanceOff) r1).writeU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + Dex.totalCapitalOff) r2).mem x = cs.mem x := by
    rw [write_dex_preserves_slot1 hv hLen (hNd ⟨0, by decide⟩) hSz0' (by decide) hx,
      write_dex_preserves_slot1 hv hLen (hNd ⟨0, by decide⟩) hSz0' (by decide) hx, hX x hx]
  have hCapPre : ((t.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + Dex.vaultBalanceOff) r1).writeU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + Dex.totalCapitalOff) r2).readU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) =
      cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => hPreEq x (by
      unfold inSpan at hx
      unfold inSpanNat
      have : (8 : UInt64).toNat = 8 := rfl
      omega)
  refine ⟨hLen, hNd ⟨1, by decide⟩, hW1', hOwn1', hSz1', hCapPre ▸ hOv, ?_, fun x hx hNot => ?_⟩
  · rw [readU64_writeU64_same', hr3, hCapPre]
  · exact (mem_writeU64_outside_span _ _ x _ (by omega) hNot).trans (hPreEq x hx)

#print axioms dispatch_collateral_op
#print axioms write_dex_preserves_slot1
#print axioms core_depositCollateral_vm_post

end Percolator.Verify.TypedVaultQueueCpiDepVm

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiDepVm."
