import Percolator.Verify.AbstractAuthenticCorePoolHelpers
import LeanSVM.Verify.SplTransferAuto
import LeanSVM.Verify.Hygiene

/-!
# Vault `isNative` Preservation for `Core.VaultOps.handleWithdrawBuffer` (Issue #167)

Proves that `Core.VaultOps.handleWithdrawBuffer` under `defaultCpiHandler` preserves the SPL
`isNative` u32 tag at byte offset 109 of slot 5 (`vault`) across `commitTx`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedAuthenticVaultNn

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.SymExec LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.AgaveAuto
  LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core Percolator.Core.VaultOps
  Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCorePoolHelpers

private theorem pubkeyIsZero_pure {p : Ptr} {b : Bool} {s s' : SvmState}
    (h : Kernels.pubkeyIsZero p s = .ok b s') : s' = s := by
  unfold Kernels.pubkeyIsZero at h
  svm_symexec h
  exact hpost

private theorem checkDexVaultAndMint_pure {d : Ptr} {m v t : AccountView} {s s' : SvmState}
    (h : Kernels.checkDexVaultAndMint d m v t s = .ok () s') : s' = s := by
  unfold Kernels.checkDexVaultAndMint Kernels.checkTokenProg at h
  svm_symexec h
  exact hpost

private theorem mem_outside_three_u64 {s : SvmState} {p1 p2 p3 v1 v2 v3 x : Ptr}
    (h1 : p1.toNat + 8 ≤ 2 ^ 64) (h2 : p2.toNat + 8 ≤ 2 ^ 64) (h3 : p3.toNat + 8 ≤ 2 ^ 64)
    (hx1 : ¬ inSpan p1 8 x) (hx2 : ¬ inSpan p2 8 x) (hx3 : ¬ inSpan p3 8 x) :
    (((s.writeU64 p1 v1).writeU64 p2 v2).writeU64 p3 v3).mem x = s.mem x := by
  rw [mem_writeU64_outside_span _ _ _ _ h3 hx3, mem_writeU64_outside_span _ _ _ _ h2 hx2,
    mem_writeU64_outside_span _ _ _ _ h1 hx1]

theorem handleWithdrawBuffer_vault_nn {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cs' : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hLen : 7 ≤ metas.length) (hIx9 : ix.size = 9)
    (hNd : ∀ k : Fin 7, ((txAccSpecs c metas sg)[k.val]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hTok : (metas[6]'(by omega)).key = splTokenProgId)
    (hW5 : metaIsWritable metas (metas[5]'(by omega)).key = true)
    (hVPre : (c.acctOrEmpty (metas[5]'(by omega)).key).data.size = 165)
    (hRun : handleWithdrawBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid defaultCpiHandler) = .ok () cs') :
    ∀ vPost, (commitTx c metas sg cs').accts (metas[5]'(by omega)).key = some vPost →
      vPost.data.size = 165 →
      byteArrayReadU32 vPost.data 109 =
        byteArrayReadU32 (c.acctOrEmpty (metas[5]'(by omega)).key).data 109 := by
  let cs := serializeTxWithCpi c metas sg ix pid defaultCpiHandler
  let specs := txAccSpecs c metas sg
  have hv0 := serializeTxWithCpi_valid_input_of_bounds c metas sg ix pid defaultCpiHandler hB
  have h9 : UInt64.ofNat ix.size = 9 := by rw [hIx9]
                                           rfl
  have hv : ValidSerializedInput cs ACC_MEM_LO specs 9 := h9 ▸ hv0
  have hSp : cs.stackSp = STACK_MEM_HI := rfl
  unfold handleWithdrawBuffer at hRun
  obtain ⟨_, _, hU, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, hSLen, rfl, hNd'⟩ := unpack7_valid hv hU
  obtain ⟨_, _, hS0, hS1, hRun⟩ := peel_common_header hv hSLen (hNd' ⟨0, by decide⟩) (hNd' ⟨1, by decide⟩) hRun
  obtain ⟨_, _, hZ, hRun⟩ := (bind_ok_iff ..).mp hRun
  cases pubkeyIsZero_pure hZ
  obtain ⟨-, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨-, hRun⟩ := bind_requireKeyEq_ok hRun
  obtain ⟨_, _, hVm, hRun⟩ := (bind_ok_iff ..).mp hRun
  cases checkDexVaultAndMint_pure hVm
  obtain ⟨hNe35, hRun⟩ := bind_requireKeyNe_ok hRun
  svm_symexec hRun 4
  obtain ⟨r1, _, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff ..).mp h1
  obtain ⟨r2, _, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff ..).mp h2
  obtain ⟨r3, _, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff ..).mp h3
  svm_symexec hRun 2
  let s3 := ((cs.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.buffer) r1).writeU64
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalBuffer) r2).writeU64
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) r3
  have hb (k : Nat) (hk : k < 7) := nonDup_slot_bounds hv (k := k) (by omega) (hNd' ⟨k, hk⟩)
  have hD0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat =
      (accPtr ACC_MEM_LO specs 0).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := (hb 0 (by decide)).2.2.2.2.1
                            have := (hb 0 (by decide)).2.2.2.2.2
                            omega)
  have hD1 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := (hb 1 (by decide)).2.2.2.2.1
                            have := (hb 1 (by decide)).2.2.2.2.2
                            omega)
  have hD5 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)).toNat =
      (accPtr ACC_MEM_LO specs 5).toNat + 88 :=
    dataPtr_toNat_of_lt (by have := (hb 5 (by decide)).2.2.2.2.1
                            have := (hb 5 (by decide)).2.2.2.2.2
                            omega)
  have hDl0 : (specs[0]'(by omega)).dataLen.toNat ≥ DexOff.size.toNat := hS0
  have hDl1 : (specs[1]'(by omega)).dataLen.toNat ≥ MktOff.size.toNat := hS1
  have hMsz : MktOff.buffer.toNat + 8 ≤ MktOff.size.toNat := by decide
  have hDszB : DexOff.totalBuffer.toNat + 8 ≤ DexOff.size.toNat := by decide
  have hDszV : DexOff.vaultBalance.toNat + 8 ≤ DexOff.size.toNat := by decide
  have hP1 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.buffer).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 88 + MktOff.buffer.toNat := by
    have hL := (hb 1 (by decide)).2.2.1
    have hB1 := (hb 1 (by decide)).2.2.2.2.1
    have hB2 := (hb 1 (by decide)).2.2.2.2.2
    rw [hL] at hB1
    rw [u64_add_toNat_noWrap (by omega), hD1]
  have hP2 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalBuffer).toNat =
      (accPtr ACC_MEM_LO specs 0).toNat + 88 + DexOff.totalBuffer.toNat := by
    have hL := (hb 0 (by decide)).2.2.1
    have hB1 := (hb 0 (by decide)).2.2.2.2.1
    have hB2 := (hb 0 (by decide)).2.2.2.2.2
    rw [hL] at hB1
    rw [u64_add_toNat_noWrap (by omega), hD0]
  have hP3 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance).toNat =
      (accPtr ACC_MEM_LO specs 0).toNat + 88 + DexOff.vaultBalance.toNat := by
    have hL := (hb 0 (by decide)).2.2.1
    have hB1 := (hb 0 (by decide)).2.2.2.2.1
    have hB2 := (hb 0 (by decide)).2.2.2.2.2
    rw [hL] at hB1
    rw [u64_add_toNat_noWrap (by omega), hD0]
  have hKeep (k : Nat) (hk : k < 7) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (x : Ptr)
      (hxLo : (accPtr ACC_MEM_LO specs k).toNat ≤ x.toNat)
      (hxHi : x.toNat < (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'(by omega)).stride.toNat) :
      s3.mem x = cs.mem x := by
    have hd0 := slot_disj_other hv (i := k) (j := 0) (by omega) (by omega) hk0
    have hd1 := slot_disj_other hv (i := k) (j := 1) (by omega) (by omega) hk1
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h0L := (hb 0 (by decide)).2.2.1
    have h1L := (hb 1 (by decide)).2.2.1
    have h0B := (hb 0 (by decide)).2.2.2.2.1
    have h0S := (hb 0 (by decide)).2.2.2.2.2
    have h1B := (hb 1 (by decide)).2.2.2.2.1
    have h1S := (hb 1 (by decide)).2.2.2.2.2
    rw [h0L] at h0B
    rw [h1L] at h1B
    exact mem_outside_three_u64 (by omega) (by omega) (by omega)
      (fun h => by unfold inSpan at h
                   rcases hd1 with hl | hr
                   all_goals omega)
      (fun h => by unfold inSpan at h
                   rcases hd0 with hl | hr
                   all_goals omega)
      (fun h => by unfold inSpan at h
                   rcases hd0 with hl | hr
                   all_goals omega)
  have hGeo : SplTransferAuto.TransferGeometry s3 (accPtr ACC_MEM_LO specs 6)
      (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 4)
      (accPtr ACC_MEM_LO specs 3) (accPtr ACC_MEM_LO specs 5) := by
    have hKp (k : Nat) (hk : k < 7) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (p : Ptr) (w : UInt64)
        (hpLo : (accPtr ACC_MEM_LO specs k).toNat ≤ p.toNat)
        (hpHi : p.toNat + w.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat +
          (specs[k]'(by omega)).stride.toNat) :
        ∀ x, inSpan p w x → s3.mem x = cs.mem x := fun x hx => by
      unfold inSpan at hx
      exact hKeep k hk hk0 hk1 x (by omega) (by omega)
    have hK6 : accKey s3 (accPtr ACC_MEM_LO specs 6) = splTokenProgId := by
      have hB6 := hb 6 (by decide)
      have hK8 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)).toNat =
          (accPtr ACC_MEM_LO specs 6).toNat + 8 := by
        unfold AccountView.keyPtr
        have h8 : ABI.accKeyOffset.toNat = 8 := rfl
        rw [u64_add_toNat_noWrap (by omega), h8]
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hEq : accKey s3 (accPtr ACC_MEM_LO specs 6) = accKey cs (accPtr ACC_MEM_LO specs 6) :=
        readPubkey_eq_of_memEqRange (a := AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)) (by omega)
          (hKp 6 (by decide) (by decide) (by decide)
            (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)) 32 (by omega) (by omega))
      exact hEq.trans ((serializeTx_slot_accKey c metas sg ix pid hB (j := 6) (by omega)
        (hNd 6)).trans hTok)
    have hDL (k : Nat) (hk : k < 7) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
        s3.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) =
          (specs[k]'(by omega)).dataLen := by
      have hBk := hb k hk
      have h80 : (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset).toNat =
          (accPtr ACC_MEM_LO specs k).toNat + 80 := by
        have h80o : ABI.accDataLenOffset.toNat = 80 := rfl
        rw [u64_add_toNat_noWrap (by omega), h80o]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hEq : s3.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) =
          cs.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (a := accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) (by omega)
          (hKp k hk hk0 hk1 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) 8 (by omega) (by omega))
      exact hEq.trans hBk.2.2.1
    have hEnd (k : Nat) (hk : k < 7) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
        (accPtr ACC_MEM_LO specs k).toNat + 88 +
          (s3.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 := by
      rw [hDL k hk hk0 hk1]
      have hBk := hb k hk
      dsimp only at hBk
      have hL := hBk.2.2.1
      have hB1 := hBk.2.2.2.2.1
      have hB2 := hBk.2.2.2.2.2
      rw [hL] at hB1
      have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
      omega
    exact ⟨(hb 6 (by decide)).2.1,
      by have := (hb 6 (by decide)).2.2.2.2.1
         have := (hb 6 (by decide)).2.2.2.2.2
         omega,
      hK6,
      (hb 5 (by decide)).2.1, hEnd 5 (by decide) (by decide) (by decide),
      (hb 3 (by decide)).2.1, hEnd 3 (by decide) (by decide) (by decide),
      (hb 4 (by decide)).2.1,
      by have := (hb 4 (by decide)).2.2.2.2.1
         have := (hb 4 (by decide)).2.2.2.2.2
         have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
         omega,
      (hb 5 (by decide)).2.1,
      by have := (hb 5 (by decide)).2.2.2.2.1
         have := (hb 5 (by decide)).2.2.2.2.2
         omega,
      fun hEq => by
        have hAt (k : Nat) (hk : k < 7) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
            accKey s3 (accPtr ACC_MEM_LO specs k) = accKey cs (accPtr ACC_MEM_LO specs k) := by
          have hBk := hb k hk
          have hK8 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs k)).toNat =
              (accPtr ACC_MEM_LO specs k).toNat + 8 := by
            unfold AccountView.keyPtr
            have h8 : ABI.accKeyOffset.toNat = 8 := rfl
            rw [u64_add_toNat_noWrap (by omega), h8]
          have h32 : (32 : UInt64).toNat = 32 := rfl
          exact readPubkey_eq_of_memEqRange (a := AccountView.keyPtr (accPtr ACC_MEM_LO specs k))
            (by omega) (hKp k hk hk0 hk1 (AccountView.keyPtr (accPtr ACC_MEM_LO specs k)) 32
              (by omega) (by omega))
        have hK5 := hAt 5 (by decide) (by decide) (by decide)
        have hK3 := hAt 3 (by decide) (by decide) (by decide)
        exact absurd (hK3.symm.trans (hEq.symm.trans hK5)) hNe35⟩
  have hSeedLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)).toNat := by
    have hB0 := hb 0 (by decide)
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), h8]
    omega
  have hSeedEnd : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)).toNat + 32 < 2 ^ 64 := by
    have hB0 := hb 0 (by decide)
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), h8]
    omega
  have hDisj53 : accKey s3 (accPtr ACC_MEM_LO specs 5) ≠ accKey s3 (accPtr ACC_MEM_LO specs 3) →
      spansDisjoint (accPtr ACC_MEM_LO specs 5) 253 (accPtr ACC_MEM_LO specs 3) 253 := fun _ => by
    have hD := slot_disj_other hv (i := 5) (j := 3) (by omega) (by omega) (by decide)
    have hB5 := hb 5 (by decide)
    have hB3 := hb 3 (by decide)
    have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have h253 : (253 : UInt64).toNat = 253 := rfl
    unfold spansDisjoint
    rcases hD with hl | hr
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hPol : CpiPolicyAgave (bytesToPubkey s3.callerProgramId) s3.cpiHandler := by
    change CpiPolicyAgave (bytesToPubkey (pubkeyToBytes pid)) defaultCpiHandler
    rw [bytesToPubkey_pubkeyToBytes]
    exact defaultCpiHandler_satisfies_cpiPolicyAgave pid
  have hRoom : MathSpecs.StackRoom s3 449 := ⟨by change 449 ≤ STACK_MEM_HI.toNat
                                                 decide,
                                              by change STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
                                                 decide⟩
  obtain ⟨out, _, _, _, _, _, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec
    hPol hRoom hGeo hSeedLo hSeedEnd hDisj53 hRun
  have hS3NN : s3.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 109) =
      cs.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 109) := by
    have hB5 := hb 5 (by decide)
    have h109 : (109 : UInt64).toNat = 109 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have hP109 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 109).toNat =
        (accPtr ACC_MEM_LO specs 5).toNat + 197 := by
      rw [u64_add_toNat_noWrap (by omega), hD5, h109]
    exact readU32_eq_of_memEqRange (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 109)
      (by omega) fun x hx => by
      unfold inSpan at hx
      exact hKeep 5 (by decide) (by decide) (by decide) x (by omega) (by omega)
  have hCsNN : cs.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 109) =
      byteArrayReadU32 (c.acctOrEmpty (metas[5]'(by omega)).key).data 109 := by
    have hEq : cs.mem = (serializeTx c metas sg ix pid).mem :=
      serializeTxWithCpi_mem c metas sg ix pid defaultCpiHandler
    have hRd := serializeTx_slot_readU32 c metas sg ix pid hB (j := 5) (by omega) (hNd 5)
      (off := 109) (by rw [hVPre]
                       decide)
    exact (congrArg (fun m => memReadU32 m _) hEq).trans hRd
  intro vPost hvPost hVPostSz
  have hPostRd := commitTx_slot_readU32 c metas sg cs' (j := 5) (by omega) rfl (hNd 5) hW5 hvPost
    109 (by omega) (by
      have hB5 := hb 5 (by decide)
      have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
      dsimp only [specs] at hD5 hB5 ⊢
      omega)
  exact hPostRd.trans ((congrArg (fun p => cs'.readU32 (AccountView.dataPtr
    (accPtr ACC_MEM_LO specs 5) + p)) (rfl : UInt64.ofNat 109 = 109)).trans
    (out.srcNative.trans (hS3NN.trans hCsNN)))

#print axioms handleWithdrawBuffer_vault_nn

end Percolator.Verify.TypedAuthenticVaultNn

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticVaultNn."
