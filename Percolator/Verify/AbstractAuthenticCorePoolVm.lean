import Percolator.Verify.AbstractAuthenticCorePoolHelpers

/-!
Slot-1 market postconditions for compiled Core pool handlers (`handleDepositInsurance`,
`handleDepositBuffer`, `handleWithdrawInsurance`, `handleWithdrawBuffer`) on any
`ValidSerializedInput cs ACC_MEM_LO specs 9` state with `cs.stackSp = STACK_MEM_HI`.
-/
namespace Percolator.Verify.AbstractAuthenticCorePoolVm

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.Verify.PeelFrameAuto Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCorePoolHelpers

theorem checkDexVaultAndMint_pure {d : Ptr} {m v t : AccountView} {s s' : SvmState}
    (h : Kernels.checkDexVaultAndMint d m v t s = .ok () s') : s' = s := by
  unfold Kernels.checkDexVaultAndMint Kernels.checkTokenProg at h
  svm_symexec h
  exact hpost

theorem pubkeyIsZero_pure {p : Ptr} {b : Bool} {s s' : SvmState}
    (h : Kernels.pubkeyIsZero p s = .ok b s') : s' = s := by
  unfold Kernels.pubkeyIsZero at h
  svm_symexec h
  exact hpost

/-- Slot-1 VM postcondition for `handleDepositInsurance` (`false`) and `handleDepositBuffer` (`true`). -/
theorem deposit_vm_post {cs cs' : SvmState} {specs : List SerializedAccSpec} {isBuf : Bool}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hSp : cs.stackSp = STACK_MEM_HI)
    (hRun : (if isBuf then handleDepositBuffer else handleDepositInsurance) ACC_MEM_LO cs = .ok () cs') :
    ∃ (hLen : 7 ≤ specs.length), (specs[1]'(by omega)).isDup = false ∧
      (specs[1]'(by omega)).isWritable ≠ 0 ∧
      (specs[1]'(by omega)).owner = readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) ∧
      let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
      let off := if isBuf then MktOff.buffer else MktOff.insurance
      let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
      let cash := cs.readU64 (mData + off)
      cash.toNat + amt.toNat < 2 ^ 64 ∧ cs'.readU64 (mData + off) = cash + amt ∧
      cs'.readU64 (mData + MktOff.insFronted) = cs.readU64 (mData + MktOff.insFronted) ∧
      cs'.mem (mData + MktOff.status) = cs.mem (mData + MktOff.status) := by
  cases isBuf
  all_goals
    obtain ⟨_, _, hU, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, hLen, rfl, hNd⟩ := unpack7_valid hv hU
    obtain ⟨hW1, hO1, hS0, hS1, hRun⟩ := peel_common_header hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hRun
    refine ⟨hLen, hNd ⟨1, by decide⟩, hW1, hO1, ?_⟩
    obtain ⟨⟨⟩, s0, hVm, hRun⟩ := (bind_ok_iff ..).mp hRun
    rw [checkDexVaultAndMint_pure hVm] at hRun
    obtain ⟨-, hRun⟩ := bind_requireKeyNe_ok hRun
    svm_symexec hRun 5
    obtain ⟨_, t, hXfer, hRun⟩ := (bind_ok_iff ..).mp hRun
    have hX := tokenTransferChecked_preserves_slot1 hv hLen hNd (jSrc := ⟨3, by decide⟩) (jMint := ⟨4, by decide⟩)
      (jDst := ⟨5, by decide⟩) (jAuth := ⟨2, by decide⟩) (by decide) (by decide) (by decide) (by decide)
      ⟨hSp ▸ (by decide : 376 ≤ STACK_MEM_HI.toNat), hSp ▸ Nat.le_refl _⟩ hXfer
    simp only [bind_ok_iff, Market.add_insurance, Market.add_buffer, Dex.add_totalInsurance, Dex.add_totalBuffer,
      Dex.add_vaultBalance, addU64AtErr_ok_iff, pure_ok_iff] at hRun
    obtain ⟨r1, _, ⟨hOv, hr1, -, rfl⟩, r2, _, ⟨-, -, -, rfl⟩, r3, _, ⟨-, -, -, rfl⟩, -, rfl⟩ := hRun
    have eF := slot1_read_eq hv hLen (hNd ⟨1, by decide⟩) hX (off := MktOff.insFronted) (Nat.le_trans (by decide) hS1)
    rw [(slot1_read_eq hv hLen (hNd ⟨1, by decide⟩) hX (Nat.le_trans ?_ hS1)).1] at hOv hr1
    any_goals decide
    exact
      have tr := trio_write_reads hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hS0 hS1
        (t := t) (vM := r1) (vD := r2) (vV := r3) (by decide) (by decide) (by decide) (by decide)
      ⟨hOv, tr.1.trans hr1, tr.2.1.trans eF.1, tr.2.2.1.trans eF.2⟩

/-- Slot-1 VM postcondition for `handleWithdrawInsurance` (`false`) and `handleWithdrawBuffer` (`true`). -/
theorem withdraw_vm_post {cs cs' : SvmState} {specs : List SerializedAccSpec} {isBuf : Bool}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hSp : cs.stackSp = STACK_MEM_HI)
    (hRun : (if isBuf then handleWithdrawBuffer else handleWithdrawInsurance) ACC_MEM_LO cs = .ok () cs') :
    ∃ (hLen : 7 ≤ specs.length), (specs[1]'(by omega)).isDup = false ∧
      (specs[1]'(by omega)).isWritable ≠ 0 ∧
      (specs[1]'(by omega)).owner = readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) ∧
      let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
      let off := if isBuf then MktOff.buffer else MktOff.insurance
      let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
      let cash := cs.readU64 (mData + off)
      amt.toNat ≤ cash.toNat ∧ cs'.readU64 (mData + off) = cash - amt ∧
      cs'.readU64 (mData + MktOff.insFronted) = cs.readU64 (mData + MktOff.insFronted) ∧
      cs'.mem (mData + MktOff.status) = cs.mem (mData + MktOff.status) := by
  cases isBuf
  all_goals
    obtain ⟨_, _, hU, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, hLen, rfl, hNd⟩ := unpack7_valid hv hU
    obtain ⟨hW1, hO1, hS0, hS1, hRun⟩ := peel_common_header hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hRun
    refine ⟨hLen, hNd ⟨1, by decide⟩, hW1, hO1, ?_⟩
    obtain ⟨_, s0, hPz, hRun⟩ := (bind_ok_iff ..).mp hRun
    rw [pubkeyIsZero_pure hPz] at hRun
    obtain ⟨-, hRun⟩ := SvmPeel.bind_require_ok hRun
    obtain ⟨-, hRun⟩ := bind_requireKeyEq_ok hRun
    obtain ⟨⟨⟩, s1, hVm, hRun⟩ := (bind_ok_iff ..).mp hRun
    rw [checkDexVaultAndMint_pure hVm] at hRun
    obtain ⟨-, hRun⟩ := bind_requireKeyNe_ok hRun
    svm_symexec hRun 4
    simp only [bind_ok_iff, Market.sub_insurance, Market.sub_buffer, Dex.sub_totalInsurance, Dex.sub_totalBuffer,
      Dex.sub_vaultBalance, subU64At_ok_iff, Dex.get_decimals, Dex.get_vaultBump, loadU8_ok_iff] at hRun
    obtain ⟨r1, _, ⟨hLe, hr1, -, rfl⟩, r2, _, ⟨-, -, -, rfl⟩, r3, _, ⟨-, -, -, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩,
      hRun⟩ := hRun
    refine
      have tr := trio_write_reads hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hS0 hS1
        (vM := r1) (vD := r2) (vV := r3) ?_ ?_ ?_ ?_
      have hX := tokenTransferCheckedSigned_preserves_slot1 hv hLen hNd
        (fun k hk => (tr.2.2.2 k hk (hNd k)).trans (nonDup_slot_bounds hv (k := k.val) (by omega) (hNd k)).2.2.1)
        (jSrc := ⟨5, by decide⟩) (jMint := ⟨4, by decide⟩) (jDst := ⟨3, by decide⟩) (jAuth := ⟨5, by decide⟩)
        (by decide) (by decide) (by decide) (by decide)
        ⟨hSp ▸ (by decide : 448 ≤ STACK_MEM_HI.toNat), hSp ▸ Nat.le_refl _⟩ hRun
      have eF := slot1_read_eq hv hLen (hNd ⟨1, by decide⟩) hX (off := MktOff.insFronted) (Nat.le_trans (by decide) hS1)
      have eM := slot1_read_eq hv hLen (hNd ⟨1, by decide⟩) hX (Nat.le_trans (by decide) hS1)
      ⟨hLe, (eM.1.trans tr.1).trans hr1, eF.1.trans tr.2.1, eF.2.trans tr.2.2.1⟩
    all_goals decide

/-- Read the 8-byte `UInt64` payload at offset 1 of a 9-byte marshaled CPI instruction. -/
theorem marshal_ix_u64_at1 {pid : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs : SvmState} (hM : marshalCpiCalleeState pid mem inv = some cs)
    (hDl : inv.dataLen = 9) (hSrcNW : inv.dataPtr.toNat + 9 ≤ 2 ^ 64) :
    cs.readU64 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1) =
      memReadU64 mem (inv.dataPtr + 1) := by
  have _ := hSrcNW
  apply CpiCommitAuto.memReadU64_eq_of_8bytes_ptrs
  intro k hk
  simpa only [UInt64.add_assoc, UInt64.ofNat_add, UInt64.ofNat_one] using
    marshalCpiCalleeState_ix_byte hM (off := 1 + k) (hDl ▸ Nat.add_lt_add_left hk 1)


end Percolator.Verify.AbstractAuthenticCorePoolVm

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticCorePoolVm."
