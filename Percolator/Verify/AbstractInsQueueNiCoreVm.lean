import Percolator.Verify.AbstractAuthenticCorePoolHelpers
import LeanSVM.Verify.Hygiene
/-! # Opposite-pool market byte preservation for the compiled Core pool deposit/withdraw handlers -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsQueueNiCoreVm
open LeanSVM Verify MathSpecs DoStep SymExec PeelFrameAuto Percolator Core VaultOps
open AbstractAuthenticCorePoolFrame AbstractAuthenticCorePoolHelpers
private theorem checkDexVaultAndMint_pure {d : Ptr} {m v t : AccountView} {s s' : SvmState}
    (h : Kernels.checkDexVaultAndMint d m v t s = .ok () s') : s' = s := by
  unfold Kernels.checkDexVaultAndMint Kernels.checkTokenProg at h
  svm_symexec h
  exact hpost
private theorem pubkeyIsZero_pure {p : Ptr} {b : Bool} {s s' : SvmState} (h : Kernels.pubkeyIsZero p s = .ok b s') :
    s' = s := by
  unfold Kernels.pubkeyIsZero at h
  svm_symexec h
  exact hpost
private theorem w64_ne {s : SvmState} {p v x : UInt64} (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hOut : x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) : (s.writeU64 p v).mem x = s.mem x :=
  mem_writeU64_outside_span s p x v hNW fun hIn => by
    unfold inSpan at hIn
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega
private theorem data_nat {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length)
    (hnd : (specs[k]'hk).isDup = false) :
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs k)).toNat = (accPtr ACC_MEM_LO specs k).toNat + 88 ∧
    (accPtr ACC_MEM_LO specs k).toNat + 88 + (specs[k]'hk).dataLen.toNat ≤
      (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'hk).stride.toNat ∧
    (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'hk).stride.toNat < 2 ^ 64 := by
  have hb := nonDup_slot_bounds hv hk hnd
  dsimp only at hb
  rw [hb.2.2.1] at hb
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  exact ⟨by rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88], by omega, hb.2.2.2.2.2⟩
private theorem trio_write_byte_outside {cs t : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd0 : (specs[0]'(by omega)).isDup = false) (hNd1 : (specs[1]'(by omega)).isDup = false)
    (hSz0 : DexOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat)
    (hSz1 : MktOff.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat) {mOff dOff vM vD vV : UInt64}
    (hmB : mOff.toNat + 8 ≤ MktOff.size.toNat) (hdB : dOff.toNat + 8 ≤ DexOff.size.toNat) {bOff : Nat}
    (hbFit : bOff < MktOff.size.toNat) (hbDisj : bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff) :
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
    (((t.writeU64 (mData + mOff) vM).writeU64 (dData + dOff) vD).writeU64 (dData + DexOff.vaultBalance) vV).mem
      (mData + UInt64.ofNat bOff) = t.mem (mData + UInt64.ofNat bOff) := by
  have h0 := data_nat hv (k := 0) (by omega) hNd0
  have h1 := data_nat hv (k := 1) (by omega) hNd1
  have hD := slot_disj_other hv (i := 0) (j := 1) (by omega) (by omega) (by decide)
  have hVbB : DexOff.vaultBalance.toNat + 8 ≤ DexOff.size.toNat := by decide
  have hMO := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (b := mOff) (by omega)
  have hMB := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (k := bOff)
    (by omega)
  have hDO := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (b := dOff) (by omega)
  have hDV := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
    (b := DexOff.vaultBalance) (by omega)
  dsimp only
  rw [w64_ne (by omega) (by omega), w64_ne (by omega) (by omega), w64_ne (by omega) (by omega)]
private theorem slot1_byte_eq {cs s1 s2 : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd1 : (specs[1]'(by omega)).isDup = false)
    (hEq : ∀ x : Ptr, inSpanNat (accPtr ACC_MEM_LO specs 1) (specs[1]'(by omega)).stride.toNat x → s2.mem x = s1.mem x)
    {bOff : Nat} (hbFit : bOff < (specs[1]'(by omega)).dataLen.toNat) :
    s2.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff) =
      s1.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff) := by
  have h1 := data_nat hv (k := 1) (by omega) hNd1
  have hMB := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (k := bOff)
    (by omega)
  exact hEq _ ⟨by omega, by omega⟩
/-- Compiled `handleDepositInsurance` / `handleDepositBuffer` keeps slot-1 market bytes outside its cash field. -/
theorem deposit_vm_opp_byte {cs cs' : SvmState} {specs : List SerializedAccSpec} {isBuf : Bool}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hSp : cs.stackSp = STACK_MEM_HI)
    (hRun : (if isBuf then handleDepositBuffer else handleDepositInsurance) ACC_MEM_LO cs = .ok () cs')
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hbDisj : let mOff := if isBuf then MktOff.buffer else MktOff.insurance
      bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff) :
    ∃ (hLen : 7 ≤ specs.length), (specs[1]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isWritable ≠ 0 ∧
      (specs[1]'(by omega)).owner = readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) ∧
      cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff) =
        cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff) := by
  have hStHi : 376 ≤ STACK_MEM_HI.toNat := by decide
  cases isBuf
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at hRun hbDisj
    first
    | unfold handleDepositInsurance at hRun
    | unfold handleDepositBuffer at hRun
    obtain ⟨_, _, hU, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, hLen, rfl, hNd⟩ := unpack7_valid hv hU
    obtain ⟨hW1, hO1, hS0, hS1, hBody⟩ := peel_common_header hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hRun
    refine ⟨hLen, hNd ⟨1, by decide⟩, hW1, hO1, ?_⟩
    obtain ⟨⟨⟩, s0, hVm, hBody⟩ := (bind_ok_iff ..).mp hBody
    cases checkDexVaultAndMint_pure hVm
    obtain ⟨-, hBody⟩ := bind_requireKeyNe_ok hBody
    svm_symexec hBody 5
    obtain ⟨_, t, hXfer, hBody⟩ := (bind_ok_iff ..).mp hBody
    have hX := tokenTransferChecked_preserves_slot1 hv hLen hNd (jSrc := ⟨3, by decide⟩) (jMint := ⟨4, by decide⟩)
      (jDst := ⟨5, by decide⟩) (jAuth := ⟨2, by decide⟩) (by decide) (by decide) (by decide) (by decide)
      ⟨hSp ▸ hStHi, hSp ▸ Nat.le_refl _⟩ hXfer
    obtain ⟨r1, _, h1, hBody⟩ := (bind_ok_iff ..).mp hBody
    obtain ⟨-, -, -, rfl⟩ := (addU64AtErr_ok_iff ..).mp h1
    obtain ⟨r2, _, h2, hBody⟩ := (bind_ok_iff ..).mp hBody
    obtain ⟨-, -, -, rfl⟩ := (addU64AtErr_ok_iff ..).mp h2
    obtain ⟨r3, _, h3, hBody⟩ := (bind_ok_iff ..).mp hBody
    obtain ⟨-, -, -, rfl⟩ := (addU64AtErr_ok_iff ..).mp h3
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hBody
    exact (trio_write_byte_outside hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hS0 hS1 (by decide)
      (by decide) hbFit hbDisj).trans (slot1_byte_eq hv hLen (hNd ⟨1, by decide⟩) hX (by omega))
/-- Compiled `handleWithdrawInsurance` / `handleWithdrawBuffer` keeps slot-1 market bytes outside its cash field. -/
theorem withdraw_vm_opp_byte {cs cs' : SvmState} {specs : List SerializedAccSpec} {isBuf : Bool}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hSp : cs.stackSp = STACK_MEM_HI)
    (hRun : (if isBuf then handleWithdrawBuffer else handleWithdrawInsurance) ACC_MEM_LO cs = .ok () cs')
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hbDisj : let mOff := if isBuf then MktOff.buffer else MktOff.insurance
      bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff) :
    ∃ (hLen : 7 ≤ specs.length), (specs[1]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isWritable ≠ 0 ∧
      (specs[1]'(by omega)).owner = readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) ∧
      cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff) =
        cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff) := by
  have hStHi : 448 ≤ STACK_MEM_HI.toNat := by decide
  cases isBuf
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at hRun hbDisj
    first
    | unfold handleWithdrawInsurance at hRun
    | unfold handleWithdrawBuffer at hRun
    obtain ⟨_, _, hU, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, hLen, rfl, hNd⟩ := unpack7_valid hv hU
    obtain ⟨hW1, hO1, hS0, hS1, hBody⟩ := peel_common_header hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hRun
    refine ⟨hLen, hNd ⟨1, by decide⟩, hW1, hO1, ?_⟩
    obtain ⟨_, s0, hPz, hBody⟩ := (bind_ok_iff ..).mp hBody
    cases pubkeyIsZero_pure hPz
    obtain ⟨-, hBody⟩ := SvmPeel.bind_require_ok hBody
    obtain ⟨-, hBody⟩ := bind_requireKeyEq_ok hBody
    obtain ⟨⟨⟩, s1, hVm, hBody⟩ := (bind_ok_iff ..).mp hBody
    cases checkDexVaultAndMint_pure hVm
    obtain ⟨-, hBody⟩ := bind_requireKeyNe_ok hBody
    svm_symexec hBody 4
    obtain ⟨r1, _, h1, hBody⟩ := (bind_ok_iff ..).mp hBody
    obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff ..).mp h1
    obtain ⟨r2, _, h2, hBody⟩ := (bind_ok_iff ..).mp hBody
    obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff ..).mp h2
    obtain ⟨r3, _, h3, hBody⟩ := (bind_ok_iff ..).mp hBody
    obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff ..).mp h3
    svm_symexec hBody 2
    have hX := tokenTransferCheckedSigned_preserves_slot1 hv hLen hNd
      (fun k hk => ((trio_write_reads hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hS0 hS1 (by decide)
        (by decide) (by decide) (by decide)).2.2.2 k hk (hNd k)).trans
        (nonDup_slot_bounds hv (k := k.val) (by omega) (hNd k)).2.2.1)
      (jSrc := ⟨5, by decide⟩) (jMint := ⟨4, by decide⟩) (jDst := ⟨3, by decide⟩) (jAuth := ⟨5, by decide⟩)
      (by decide) (by decide) (by decide) (by decide) ⟨hSp ▸ hStHi, hSp ▸ Nat.le_refl _⟩ hBody
    exact (slot1_byte_eq hv hLen (hNd ⟨1, by decide⟩) hX (by omega)).trans (trio_write_byte_outside hv hLen
      (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hS0 hS1 (by decide) (by decide) hbFit hbDisj)
end Percolator.Verify.AbstractInsQueueNiCoreVm
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsQueueNiCoreVm."
