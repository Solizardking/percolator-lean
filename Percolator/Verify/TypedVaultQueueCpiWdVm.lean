import Percolator.Verify.TypedVaultQueueCpiDepVm
import Percolator.Verify.TypedLiqMode1
import LeanSVM.Verify.Hygiene

/-!
Slot-1 portfolio VM postcondition for compiled Core Op 7 (`handleWithdrawCollateral`)
on any `ValidSerializedInput cs ACC_MEM_LO specs 9` state with `cs.stackSp = STACK_MEM_HI`.
-/

namespace Percolator.Verify.TypedVaultQueueCpiWdVm

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers
open Percolator.Verify.TypedVaultQueueCpiDepVm

private theorem checkDexVaultAndMint_pure {d : Ptr} {m v t : AccountView} {s s' : SvmState}
    (h : Kernels.checkDexVaultAndMint d m v t s = .ok () s') : s' = s := by
  unfold Kernels.checkDexVaultAndMint Kernels.checkTokenProg at h
  svm_symexec h
  exact hpost

private theorem w64_disj {s : SvmState} {p q v : Ptr} (hp : p.toNat + 8 ≤ 2 ^ 64)
    (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    (s.writeU64 p v).readU64 q = s.readU64 q :=
  readU64_eq_of_memEqRange hq fun x hx => mem_writeU64_outside_span s p x v hp (fun hIn => by
    unfold inSpan at hx hIn
    have : (8 : UInt64).toNat = 8 := rfl
    omega)

private theorem write_slot01_dataLen {cs t : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hSz0 : DexOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat)
    (hSz1 : PflOff.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat)
    {vC vT vV : UInt64} (k : Fin 7) (hk : k.val ≠ 1) :
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
    let s3 := ((t.writeU64 (fData + PflOff.capital) vC).writeU64
      (dData + DexOff.totalCapital) vT).writeU64 (dData + DexOff.vaultBalance) vV
    s3.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) =
      t.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) := by
  have h0 := nonDup_slot_bounds hv (k := 0) (by omega) (hNd ⟨0, by decide⟩)
  have h1 := nonDup_slot_bounds hv (k := 1) (by omega) (hNd ⟨1, by decide⟩)
  have hbk := nonDup_slot_bounds hv (k := k.val) (by omega) (hNd k)
  dsimp only at h0 h1 hbk
  rw [h0.2.2.1] at h0
  rw [h1.2.2.1] at h1
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hCapO : PflOff.capital.toNat = 88 := rfl
  have hTcO : DexOff.totalCapital.toNat = 96 := rfl
  have hVbO : DexOff.vaultBalance.toNat = 88 := rfl
  have hDexS : DexOff.size.toNat = 136 := rfl
  have hPflS : PflOff.size.toNat = 976 := rfl
  have hD0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hD1 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hK80 : (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset).toNat =
      (accPtr ACC_MEM_LO specs k.val).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80]
  have hFC : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 176 := by
    rw [u64_add_toNat_noWrap (by omega), hD1, hCapO]
  have hDT : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalCapital).toNat =
      (accPtr ACC_MEM_LO specs 0).toNat + 184 := by
    rw [u64_add_toNat_noWrap (by omega), hD0, hTcO]
  have hDV : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance).toNat =
      (accPtr ACC_MEM_LO specs 0).toNat + 176 := by
    rw [u64_add_toNat_noWrap (by omega), hD0, hVbO]
  have hDisj1 := slot_disj_other hv (i := 1) (j := k.val) (by omega) (by omega) hk.symm
  dsimp only
  by_cases hk0 : k.val = 0
  · simp only [hk0] at hK80 hDisj1 ⊢
    rw [w64_disj (by omega) (by omega) (by omega), w64_disj (by omega) (by omega) (by omega),
      w64_disj (by omega) (by omega) (by omega)]
  · have hDisj0 := slot_disj_other hv (i := 0) (j := k.val) (by omega) (by omega) (fun h => hk0 h.symm)
    rw [w64_disj (by omega) (by omega) (by omega), w64_disj (by omega) (by omega) (by omega),
      w64_disj (by omega) (by omega) (by omega)]

private theorem freshCtx_peel {pid ts tc : UInt64} {sClk t : SvmState} {f : Ptr → SolanaM Unit}
    (hSp : 880 ≤ sClk.stackSp.toNat ∧ sClk.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : (do
      let freshCtx ← stackAlloc Kernels.FreshCtx.size
      Kernels.FreshCtx.set_progId freshCtx pid
      Kernels.FreshCtx.set_mktArr freshCtx 0
      Kernels.FreshCtx.set_nArr freshCtx 0
      Kernels.FreshCtx.set_trailStart freshCtx (if tc > 0 then ts else 0)
      Kernels.FreshCtx.set_trailCnt freshCtx tc
      f freshCtx) sClk = .ok () t) :
    ∃ freshCtx sCtx, MemStackOr sClk sCtx (fun _ => False) ∧ StackStep sClk sCtx 40 ∧
      f freshCtx sCtx = .ok () t := by
  unfold Kernels.FreshCtx.set_progId Kernels.FreshCtx.set_mktArr Kernels.FreshCtx.set_nArr
    Kernels.FreshCtx.set_trailStart Kernels.FreshCtx.set_trailCnt at hRun
  have hRm : MathSpecs.StackRoom sClk 40 := ⟨by omega, hSp.2⟩
  svm_symexec hRun 6
  refine ⟨_, _, ?_, hstack.mono (by decide), hRun⟩
  svm_frame_close

/-- Slot-1 portfolio VM postcondition for compiled Core Op 7 (`handleWithdrawCollateral`). -/
theorem core_withdrawCollateral_vm_post {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hSp : cs.stackSp = STACK_MEM_HI)
    (hRun : handleWithdrawCollateral ACC_MEM_LO cs = .ok () cs') :
    ∃ (hLen : 7 ≤ specs.length), (specs[1]'(by omega)).isDup = false ∧
      (specs[1]'(by omega)).isWritable ≠ 0 ∧
      (specs[1]'(by omega)).owner = readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) ∧
      (specs[1]'(by omega)).dataLen = PflOff.size ∧
      let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
      let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
      let cap := cs.readU64 (fData + PflOff.capital)
      amt.toNat ≤ cap.toNat ∧
      cs'.readU64 (fData + PflOff.capital) = cap - amt ∧
      ∀ x : Ptr, inSpanNat (accPtr ACC_MEM_LO specs 1) (specs[1]'(by omega)).stride.toNat x →
        ¬ inSpan (fData + PflOff.capital) 8 x → cs'.mem x = cs.mem x := by
  unfold handleWithdrawCollateral at hRun
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, ts, tc, ix, pid⟩, sP, hp, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hSP, hLen, h0, h1, h2, h3, h4, h5, h6, hts, htc, _, hix, hpid,
    m0, m1, m2, m3, m4, m5, m6⟩ := hv.parseStrict7Trail_ok hp
  rw [hSP, h0, h1, h2, h3, h4, h5, h6, hts, htc, hix, hpid] at hRun
  have hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false := fun k => by
    match k with
    | ⟨0, _⟩ => exact m0
    | ⟨1, _⟩ => exact m1
    | ⟨2, _⟩ => exact m2
    | ⟨3, _⟩ => exact m3
    | ⟨4, _⟩ => exact m4
    | ⟨5, _⟩ => exact m5
    | ⟨6, _⟩ => exact m6
  obtain ⟨-, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨-, hRun⟩ := PeelFrameAuto.bind_checkSigner_ok hRun
  obtain ⟨-, hRun⟩ := PeelFrameAuto.bind_checkWritable_ok hRun
  obtain ⟨hW1, hRun⟩ := PeelFrameAuto.bind_checkWritable_ok hRun
  obtain ⟨⟨-, hSz0, -⟩, hRun⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok hRun
  obtain ⟨⟨hOwn1, hSz1, -⟩, hRun⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok hRun
  obtain ⟨-, hRun⟩ := PeelFrameAuto.bind_requireKeyEq_ok hRun
  obtain ⟨-, hRun⟩ := PeelFrameAuto.bind_requireKeyEq_ok hRun
  obtain ⟨⟨⟩, sVm, hVm, hRun1⟩ := (bind_ok_iff ..).mp hRun
  rw [checkDexVaultAndMint_pure hVm] at hRun1
  obtain ⟨-, hRun2⟩ := PeelFrameAuto.bind_requireKeyNe_ok hRun1
  svm_symexec hRun2 2
  obtain ⟨curSlot, sClk, hClk, hRun⟩ := (bind_ok_iff ..).mp hRun2
  have hRm0 : MathSpecs.StackRoom cs 41 := by
    unfold MathSpecs.StackRoom
    rw [hSp]
    decide
  obtain ⟨hFrClk, hStClk, _⟩ := TypedLiqMode1.getClockSlot_stk hRm0 hClk
  have hSpClkLo : 880 ≤ sClk.stackSp.toNat ∧ sClk.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h1 := hStClk.1
    have h2 := hStClk.2
    rw [hSp] at h1 h2
    have : 920 ≤ STACK_MEM_HI.toNat := by decide
    omega
  obtain ⟨freshCtx, sCtx, hCtxFr, hCtxSt, hRun⟩ := freshCtx_peel hSpClkLo hRun
  obtain ⟨_, sFr, hFresh, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hRmFr : MathSpecs.StackRoom sCtx ((8 - (0 : UInt64).toNat) * if true then 40 else 24) := by
    have h1 := hCtxSt.1
    have h2 := hCtxSt.2
    exact ⟨by change 320 ≤ sCtx.stackSp.toNat
              omega, Nat.le_trans h2 hSpClkLo.2⟩
  obtain ⟨hFrLoop, hStLoop⟩ := TypedLiqMode1.checkAllLegsFreshLoop_stack _ _ _ 0 true hRmFr hFresh
  have hPreFr : MemStackOr cs sFr (fun _ => False) :=
    hFrClk.trans_same (hCtxFr.trans_same hFrLoop)
  have hSpFr : 448 ≤ sFr.stackSp.toNat ∧ sFr.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h1 := hStLoop.1
    have h2 := hStLoop.2
    have h3 := hCtxSt.1
    have h4 := hCtxSt.2
    have h320 : (8 - (0 : UInt64).toNat) * (if true then 40 else 24) = 320 := rfl
    rw [h320] at h1
    exact ⟨by omega, Nat.le_trans h2 (Nat.le_trans h4 hSpClkLo.2)⟩
  unfold PortfolioHeader.get_capital PortfolioHeader.get_totalLockedMm PortfolioHeader.get_totalIm
    PortfolioHeader.set_capital Dex.sub_totalCapital Dex.sub_vaultBalance
    Dex.get_decimals Dex.get_vaultBump at hRun
  svm_symexec hRun 6
  obtain ⟨_, _, hSetC, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := (storeU64_ok_iff ..).mp hSetC
  obtain ⟨r1, _, hSub1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff ..).mp hSub1
  obtain ⟨r2, _, hSub2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff ..).mp hSub2
  svm_symexec hRun 2
  have hS0 := hv.slotsValid 0 (by omega)
  have hS1 := hv.slotsValid 1 (by omega)
  simp only [ValidAccSlot, m0, m1, Bool.false_eq_true, ↓reduceIte] at hS0 hS1
  have hW1' : (specs[1]'(by omega)).isWritable ≠ 0 := fun hz => hW1 (hS1.2.2.1.trans hz)
  have hOwn1' : (specs[1]'(by omega)).owner = readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) :=
    hS1.2.2.2.2.2.1.symm.trans hOwn1
  have hSz0' : DexOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat := by
    rw [← hS0.2.2.2.2.2.2.2.1, hSz0]
    exact Nat.le_refl _
  have hSz1' : (specs[1]'(by omega)).dataLen = PflOff.size := hS1.2.2.2.2.2.2.2.1.symm.trans hSz1
  have h1b := nonDup_slot_bounds hv (k := 1) (by omega) m1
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
  have hFrAbv (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sFr.mem x = cs.mem x :=
    hPreFr x (fun h => h.elim (fun hlo => by omega) id)
  have hCapFr : sFr.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) =
      cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => hFrAbv x (by
      unfold inSpan at hx
      omega)
  have hDlS3 (k : Fin 7) (hk : k.val ≠ 1) :
      (((sFr.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital)
        (sFr.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) -
          cs.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1))).writeU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + Dex.totalCapitalOff) r1).writeU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + Dex.vaultBalanceOff) r2).readU64
        (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen := by
    rw [write_slot01_dataLen hv hLen hNd hSz0' (Nat.le_of_eq (congrArg UInt64.toNat hSz1'.symm)) k hk]
    have hkb := nonDup_slot_bounds hv (k := k.val) (by omega) (hNd k)
    dsimp only at hkb
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hK80 : (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO specs k.val).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h80]
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => hFrAbv x (by
      unfold inSpan at hx
      omega)).trans hkb.2.2.1
  have hX := tokenTransferCheckedSigned_preserves_slot1 hv hLen hNd hDlS3
    (jSrc := ⟨5, by decide⟩) (jMint := ⟨4, by decide⟩) (jDst := ⟨3, by decide⟩) (jAuth := ⟨5, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) hSpFr hRun
  have hLe : (cs.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toNat ≤
      (cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital)).toNat := by
    rw [← hCapFr]
    exact hsub
  refine ⟨hLen, m1, hW1', hOwn1', hSz1', hLe, ?_, fun x hx hNot => ?_⟩
  · have hEqC : cs'.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) =
        (sFr.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital)
          (sFr.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) -
            cs.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1))).readU64
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        have hIn1 : inSpanNat (accPtr ACC_MEM_LO specs 1) (specs[1]'(by omega)).stride.toNat x := by
          unfold inSpan at hx
          unfold inSpanNat
          have : (8 : UInt64).toNat = 8 := rfl
          omega
        rw [hX x hIn1, write_dex_preserves_slot1 hv hLen m0 hSz0' (by decide) hIn1,
          write_dex_preserves_slot1 hv hLen m0 hSz0' (by decide) hIn1]
    rw [hEqC, readU64_writeU64_same', hCapFr]
  · rw [hX x hx, write_dex_preserves_slot1 hv hLen m0 hSz0' (by decide) hx,
      write_dex_preserves_slot1 hv hLen m0 hSz0' (by decide) hx,
      mem_writeU64_outside_span _ _ x _ (by omega) hNot, hFrAbv x (by
        unfold inSpanNat at hx
        omega)]

#print axioms core_withdrawCollateral_vm_post

end Percolator.Verify.TypedVaultQueueCpiWdVm

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiWdVm."
