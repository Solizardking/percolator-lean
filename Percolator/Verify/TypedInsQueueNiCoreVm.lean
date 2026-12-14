import Percolator.Verify.TypedAuthenticCorePoolHelpers
import LeanSVM.Verify.Hygiene

/-!
# Opposite-Pool Market Byte Preservation for Compiled Core Pool VM Handlers

Proves that compiled `Core.VaultOps.handleDepositInsurance` /
`handleWithdrawInsurance` preserve every market byte outside `MktOff.insurance`
(including `MktOff.buffer`), and `handleDepositBuffer` / `handleWithdrawBuffer`
preserve every market byte outside `MktOff.buffer` (including `MktOff.insurance`,
`MktOff.insFronted`, and `MktOff.status`).
-/

namespace Percolator.Verify.TypedInsQueueNiCoreVm

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.Verify.PeelFrameAuto Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers

private theorem checkDexVaultAndMint_pure {d : Ptr} {m v t : AccountView} {s s' : SvmState}
    (h : Kernels.checkDexVaultAndMint d m v t s = .ok () s') : s' = s := by
  unfold Kernels.checkDexVaultAndMint Kernels.checkTokenProg at h
  svm_symexec h
  exact hpost

private theorem pubkeyIsZero_pure {p : Ptr} {b : Bool} {s s' : SvmState}
    (h : Kernels.pubkeyIsZero p s = .ok b s') : s' = s := by
  unfold Kernels.pubkeyIsZero at h
  svm_symexec h
  exact hpost

private theorem w64_ne {s : SvmState} {p v x : UInt64} (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hOut : x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) : (s.writeU64 p v).mem x = s.mem x :=
  mem_writeU64_outside_span s p x v hNW fun hIn => by
    unfold inSpan at hIn
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega

private theorem trio_write_byte_outside {cs t : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen)
    (hLen : 7 ≤ specs.length)
    (hNd0 : (specs[0]'(by omega)).isDup = false) (hNd1 : (specs[1]'(by omega)).isDup = false)
    (hSz0 : DexOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat)
    (hSz1 : MktOff.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat)
    {mOff dOff vM vD vV : UInt64} (hmB : mOff.toNat + 8 ≤ MktOff.size.toNat)
    (hdB : dOff.toNat + 8 ≤ DexOff.size.toNat)
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hbDisj : bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff) :
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
    let s3 := ((t.writeU64 (mData + mOff) vM).writeU64 (dData + dOff) vD).writeU64
      (dData + DexOff.vaultBalance) vV
    s3.mem (mData + UInt64.ofNat bOff) = t.mem (mData + UInt64.ofNat bOff) := by
  have h0 := nonDup_slot_bounds hv (k := 0) (by omega) hNd0
  have h1 := nonDup_slot_bounds hv (k := 1) (by omega) hNd1
  dsimp only at h0 h1
  rw [h0.2.2.1] at h0
  rw [h1.2.2.1] at h1
  have hD := slot_disj_other hv (i := 0) (j := 1) (by omega) (by omega) (by decide)
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hVbB : DexOff.vaultBalance.toNat + 8 ≤ DexOff.size.toNat := by decide
  have hDD : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat =
      (accPtr ACC_MEM_LO specs 0).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hMD : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hMO : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + mOff).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 88 + mOff.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hMD]
  have hMB : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 88 + bOff := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), hMD]
  have hDO : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff).toNat =
      (accPtr ACC_MEM_LO specs 0).toNat + 88 + dOff.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hDD]
  have hDV : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance).toNat =
      (accPtr ACC_MEM_LO specs 0).toNat + 88 + DexOff.vaultBalance.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hDD]
  dsimp only
  rw [w64_ne (by omega) (by omega), w64_ne (by omega) (by omega), w64_ne (by omega) (by omega)]

private theorem slot1_byte_eq {cs s1 s2 : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen)
    (hLen : 7 ≤ specs.length) (hNd1 : (specs[1]'(by omega)).isDup = false)
    (hEq : ∀ x : Ptr, inSpanNat (accPtr ACC_MEM_LO specs 1)
      (specs[1]'(by omega)).stride.toNat x → s2.mem x = s1.mem x)
    {bOff : Nat} (hbFit : bOff < (specs[1]'(by omega)).dataLen.toNat) :
    s2.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff) =
      s1.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff) := by
  have hb := nonDup_slot_bounds hv (k := 1) (by omega) hNd1
  dsimp only at hb
  rw [hb.2.2.1] at hb
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hMD : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hMB : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 88 + bOff := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), hMD]
  exact hEq _ ⟨by omega, by omega⟩

/-- Compiled `handleDepositInsurance` (`false`) / `handleDepositBuffer` (`true`)
preserves every slot-1 market byte outside its target 8-byte cash field. -/
theorem deposit_vm_opp_byte {cs cs' : SvmState} {specs : List SerializedAccSpec}
    {isBuf : Bool} (hv : ValidSerializedInput cs ACC_MEM_LO specs 9)
    (hSp : cs.stackSp = STACK_MEM_HI)
    (hRun : (if isBuf then handleDepositBuffer else handleDepositInsurance) ACC_MEM_LO cs =
      .ok () cs')
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hbDisj : let mOff := if isBuf then MktOff.buffer else MktOff.insurance
      bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff) :
    ∃ (hLen : 7 ≤ specs.length), (specs[1]'(by omega)).isDup = false ∧
      (specs[1]'(by omega)).isWritable ≠ 0 ∧
      (specs[1]'(by omega)).owner = readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) ∧
      cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff) =
        cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff) := by
  have body {mOff dOff : UInt64} (hLen : 7 ≤ specs.length)
      (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
      (hS0 : DexOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat)
      (hS1 : MktOff.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat)
      (hmB : mOff.toNat + 8 ≤ MktOff.size.toNat) (hdB : dOff.toNat + 8 ≤ DexOff.size.toNat)
      (hDisj : bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff)
      (hBody : (Kernels.checkDexVaultAndMint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 6) >>=
        fun _ => requireKeyNe (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3))
          (AccountView.keyPtr (accPtr ACC_MEM_LO specs 5)) PErr.aliasedAccounts >>= fun _ =>
        Market.get_status (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) >>= fun st =>
        SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus >>=
        fun _ => loadU64 (afterAccsPtr ACC_MEM_LO specs + 8) 1 >>= fun amt =>
        SolanaM.require (amt > 0) PErr.invalidParams >>= fun _ =>
        Dex.get_decimals (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) >>= fun dec =>
        CPI.tokenTransferChecked (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 3)
          (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 2)
          amt dec >>= fun _ =>
        addU64AtErr (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) mOff amt
          Err.arithmeticOverflow >>= fun _ =>
        addU64AtErr (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) dOff amt
          Err.arithmeticOverflow >>= fun _ =>
        addU64AtErr (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.vaultBalance amt
          Err.arithmeticOverflow >>= fun _ => pure ()) cs = .ok () cs') :
      cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff) =
        cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff) := by
    have hStHi : 376 ≤ STACK_MEM_HI.toNat := by decide
    obtain ⟨⟨⟩, s0, hVm, hBody⟩ := (bind_ok_iff ..).mp hBody
    cases checkDexVaultAndMint_pure hVm
    obtain ⟨-, hBody⟩ := bind_requireKeyNe_ok hBody
    svm_symexec hBody 5
    obtain ⟨_, t, hXfer, hBody⟩ := (bind_ok_iff ..).mp hBody
    have hSp1 : 376 ≤ cs.stackSp.toNat ∧ cs.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      rw [hSp]
      omega
    have hX := tokenTransferChecked_preserves_slot1 hv hLen hNd (jSrc := ⟨3, by decide⟩)
      (jMint := ⟨4, by decide⟩) (jDst := ⟨5, by decide⟩) (jAuth := ⟨2, by decide⟩)
      (by decide) (by decide) (by decide) (by decide) hSp1 hXfer
    obtain ⟨r1, _, h1, hBody⟩ := (bind_ok_iff ..).mp hBody
    obtain ⟨-, -, -, rfl⟩ := (addU64AtErr_ok_iff ..).mp h1
    obtain ⟨r2, _, h2, hBody⟩ := (bind_ok_iff ..).mp hBody
    obtain ⟨-, -, -, rfl⟩ := (addU64AtErr_ok_iff ..).mp h2
    obtain ⟨r3, _, h3, hBody⟩ := (bind_ok_iff ..).mp hBody
    obtain ⟨-, -, -, rfl⟩ := (addU64AtErr_ok_iff ..).mp h3
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hBody
    exact (trio_write_byte_outside hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩)
      hS0 hS1 hmB hdB hbFit hDisj).trans
      (slot1_byte_eq hv hLen (hNd ⟨1, by decide⟩) hX (by omega))
  cases isBuf
  · simp only [Bool.false_eq_true, ↓reduceIte] at hRun hbDisj
    unfold handleDepositInsurance at hRun
    obtain ⟨_, _, hU, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, hLen, rfl, hNd⟩ := unpack7_valid hv hU
    obtain ⟨hW1, hO1, hS0, hS1, hRun⟩ :=
      peel_common_header hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hRun
    exact ⟨hLen, hNd ⟨1, by decide⟩, hW1, hO1,
      body hLen hNd hS0 hS1 (by decide) (by decide) hbDisj hRun⟩
  · simp only [↓reduceIte] at hRun hbDisj
    unfold handleDepositBuffer at hRun
    obtain ⟨_, _, hU, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, hLen, rfl, hNd⟩ := unpack7_valid hv hU
    obtain ⟨hW1, hO1, hS0, hS1, hRun⟩ :=
      peel_common_header hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hRun
    exact ⟨hLen, hNd ⟨1, by decide⟩, hW1, hO1,
      body hLen hNd hS0 hS1 (by decide) (by decide) hbDisj hRun⟩

/-- Compiled `handleWithdrawInsurance` (`false`) / `handleWithdrawBuffer` (`true`)
preserves every slot-1 market byte outside its target 8-byte cash field. -/
theorem withdraw_vm_opp_byte {cs cs' : SvmState} {specs : List SerializedAccSpec}
    {isBuf : Bool} (hv : ValidSerializedInput cs ACC_MEM_LO specs 9)
    (hSp : cs.stackSp = STACK_MEM_HI)
    (hRun : (if isBuf then handleWithdrawBuffer else handleWithdrawInsurance) ACC_MEM_LO cs =
      .ok () cs')
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hbDisj : let mOff := if isBuf then MktOff.buffer else MktOff.insurance
      bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff) :
    ∃ (hLen : 7 ≤ specs.length), (specs[1]'(by omega)).isDup = false ∧
      (specs[1]'(by omega)).isWritable ≠ 0 ∧
      (specs[1]'(by omega)).owner = readPubkey cs (afterAccsPtr ACC_MEM_LO specs + 8 + 9) ∧
      cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff) =
        cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff) := by
  have body {authPtr mOff dOff : UInt64} (hLen : 7 ≤ specs.length)
      (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
      (hS0 : DexOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat)
      (hS1 : MktOff.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat)
      (hmB : mOff.toNat + 8 ≤ MktOff.size.toNat)
      (hmF : mOff.toNat + 8 ≤ MktOff.insFronted.toNat ∨ MktOff.insFronted.toNat + 8 ≤ mOff.toNat)
      (hmS : 5 ≤ mOff.toNat) (hdB : dOff.toNat + 8 ≤ DexOff.size.toNat)
      (hDisj : bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff)
      (hBody : (Kernels.pubkeyIsZero authPtr >>= fun z =>
        SolanaM.require (!z) PErr.unauthorized >>= fun _ =>
        requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO specs 2)) authPtr PErr.unauthorized >>=
        fun _ => Kernels.checkDexVaultAndMint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
          (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 6) >>=
        fun _ => requireKeyNe (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3))
          (AccountView.keyPtr (accPtr ACC_MEM_LO specs 5)) PErr.aliasedAccounts >>= fun _ =>
        loadU64 (afterAccsPtr ACC_MEM_LO specs + 8) 1 >>= fun amt =>
        SolanaM.require (amt > 0) PErr.invalidParams >>= fun _ =>
        loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) mOff >>= fun cash =>
        SolanaM.require (amt <= cash) PErr.insufficientFunds >>= fun _ =>
        subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) mOff amt
          Err.arithmeticOverflow >>= fun _ =>
        subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) dOff amt
          Err.arithmeticOverflow >>= fun _ =>
        subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.vaultBalance amt
          Err.arithmeticOverflow >>= fun _ => do
          let dec ← Dex.get_decimals (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
          let bump ← Dex.get_vaultBump (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
          CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 5)
            (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 3) (accPtr ACC_MEM_LO specs 5)
            amt dec TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) bump)
        cs = .ok () cs') :
      cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff) =
        cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat bOff) := by
    have hStHi : 448 ≤ STACK_MEM_HI.toNat := by decide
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
    have tr := trio_write_reads hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hS0 hS1
      (t := cs) (mOff := mOff) (dOff := dOff) (vM := r1) (vD := r2) (vV := r3) hmB hmF hmS hdB
    let s3 := ((cs.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + mOff) r1).writeU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + dOff) r2).writeU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) r3
    have hSp3 : 448 ≤ s3.stackSp.toNat ∧ s3.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      have hEq : s3.stackSp = STACK_MEM_HI := hSp
      rw [hEq]
      omega
    have hX := tokenTransferCheckedSigned_preserves_slot1 hv hLen hNd
      (fun k hk => (tr.2.2.2 k hk (hNd k)).trans
        (nonDup_slot_bounds hv (k := k.val) (by omega) (hNd k)).2.2.1)
      (jSrc := ⟨5, by decide⟩) (jMint := ⟨4, by decide⟩) (jDst := ⟨3, by decide⟩)
      (jAuth := ⟨5, by decide⟩) (by decide) (by decide) (by decide) (by decide) hSp3 hBody
    exact (slot1_byte_eq hv hLen (hNd ⟨1, by decide⟩) hX (by omega)).trans
      (trio_write_byte_outside hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩)
        hS0 hS1 hmB hdB hbFit hDisj)
  cases isBuf
  · simp only [Bool.false_eq_true, ↓reduceIte] at hRun hbDisj
    unfold handleWithdrawInsurance at hRun
    obtain ⟨_, _, hU, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, hLen, rfl, hNd⟩ := unpack7_valid hv hU
    obtain ⟨hW1, hO1, hS0, hS1, hRun⟩ :=
      peel_common_header hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hRun
    exact ⟨hLen, hNd ⟨1, by decide⟩, hW1, hO1,
      body hLen hNd hS0 hS1 (by decide) (by decide) (by decide) (by decide) hbDisj hRun⟩
  · simp only [↓reduceIte] at hRun hbDisj
    unfold handleWithdrawBuffer at hRun
    obtain ⟨_, _, hU, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, hLen, rfl, hNd⟩ := unpack7_valid hv hU
    obtain ⟨hW1, hO1, hS0, hS1, hRun⟩ :=
      peel_common_header hv hLen (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hRun
    exact ⟨hLen, hNd ⟨1, by decide⟩, hW1, hO1,
      body hLen hNd hS0 hS1 (by decide) (by decide) (by decide) (by decide) hbDisj hRun⟩

#print axioms deposit_vm_opp_byte
#print axioms withdraw_vm_opp_byte

end Percolator.Verify.TypedInsQueueNiCoreVm

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsQueueNiCoreVm."
