import Percolator.Verify.TypedAuthenticCoreReplayPrims

/-!
Exact replay of all four compiled Core pool handlers (`handleDepositInsurance`,
`handleDepositBuffer`, `handleWithdrawInsurance`, `handleWithdrawBuffer`) from a marshaled
CPI callee state (`cpiBaselineMem = some calMem`) to a top-level `serializeTx` state.
-/
namespace Percolator.Verify.TypedAuthenticCoreReplay

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedAuthenticCoreReplayPrims

private theorem vr_reqNonDup (a : AccountView) (e : UInt64) :
    VaultReplaySafe (AccountView.requireNonDup a e) := by
  unfold AccountView.requireNonDup
  exact vr_bind (vr_rawLoadU8 _) fun _ => vr_require _ _

private theorem vr_reqSigner (a : AccountView) : VaultReplaySafe (AccountView.requireSigner a) := by
  unfold AccountView.requireSigner AccountView.isSigner
  exact vr_bind (vr_bind (vr_rawLoadU8 _) fun _ => vr_pure _) fun _ => vr_require _ _

private theorem vr_reqWritable (a : AccountView) : VaultReplaySafe (AccountView.requireWritable a) := by
  unfold AccountView.requireWritable AccountView.isWritable
  exact vr_bind (vr_bind (vr_rawLoadU8 _) fun _ => vr_pure _) fun _ => vr_require _ _

private theorem vr_reqKeyEq (p1 p2 : Ptr) (e : UInt64) : VaultReplaySafe (requireKeyEq p1 p2 e) := by
  unfold requireKeyEq
  exact vr_bind (vr_pubkeyEq _ _) fun _ => vr_require _ _

private theorem vr_reqKeyNe (p1 p2 : Ptr) (e : UInt64) : VaultReplaySafe (requireKeyNe p1 p2 e) := by
  unfold requireKeyNe
  exact vr_bind (vr_pubkeyEq _ _) fun _ => vr_require _ _

private theorem vr_nextCursor (a : AccountView) : VaultReplaySafe (AccountView.nextCursor a) := by
  unfold AccountView.nextCursor
  exact vr_bind (vr_rawLoadU8 _) fun d => vr_ite ((d == ABI.nonDupMarker) = true)
    (vr_bind (vr_rawLoadU64 _) fun _ => vr_pure _) (vr_pure _)

private theorem vr_skipAccs_aux : ∀ k (cur : AccountView) (n : UInt64), n.toNat = k →
    VaultReplaySafe (Input.skipAccounts cur n)
  | 0, cur, n, hk => by
    have h0 : n = 0 := UInt64.toNat_inj.mp hk
    subst h0
    rw [Input.skipAccounts]
    simp only [↓reduceDIte]
    exact vr_pure _
  | k + 1, cur, n, hk => by
    have hNz : ¬ n = 0 := fun h => by simp [h] at hk
    rw [Input.skipAccounts]
    simp only [hNz, ↓reduceDIte]
    exact vr_bind (vr_nextCursor _) fun nxt =>
      vr_skipAccs_aux k nxt (n - 1) (by
        have h1Nat : (1 : UInt64).toNat = 1 := rfl
        have h1 : (1 : UInt64).toNat ≤ n.toNat := by omega
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)]
        omega)

private theorem vr_unpack7 (input : Ptr) : VaultReplaySafe (VaultTransferAccs.unpack input) := by
  unfold VaultTransferAccs.unpack unpack7 Input.parseStrict7 Input.parse7 Input.numAccounts Input.firstAccount
  simp only [bind_assoc, pure_bind]
  refine vr_bind (vr_rawLoadU64 _) fun n => ?_
  refine vr_bind (vr_require _ _) fun _ => ?_
  refine vr_bind (vr_nextCursor _) fun _ => ?_
  refine vr_bind (vr_nextCursor _) fun _ => ?_
  refine vr_bind (vr_nextCursor _) fun _ => ?_
  refine vr_bind (vr_nextCursor _) fun _ => ?_
  refine vr_bind (vr_nextCursor _) fun _ => ?_
  refine vr_bind (vr_nextCursor _) fun _ => ?_
  refine vr_bind (vr_nextCursor _) fun after6 => ?_
  refine vr_bind (vr_skipAccs_aux (n - 7).toNat after6 (n - 7) rfl) fun _ => ?_
  refine vr_bind (vr_rawLoadU64 _) fun _ => ?_
  refine vr_bind (vr_reqNonDup _ _) fun _ => ?_
  refine vr_bind (vr_reqNonDup _ _) fun _ => ?_
  refine vr_bind (vr_reqNonDup _ _) fun _ => ?_
  refine vr_bind (vr_reqNonDup _ _) fun _ => ?_
  refine vr_bind (vr_reqNonDup _ _) fun _ => ?_
  refine vr_bind (vr_reqNonDup _ _) fun _ => ?_
  refine vr_bind (vr_reqNonDup _ _) fun _ => vr_pure _

private theorem vr_ownedMagic (a : AccountView) (p sz : UInt64) (mag : UInt32) (e : UInt64) :
    VaultReplaySafe (checkOwnedMagic a p sz mag e) := by
  unfold checkOwnedMagic checkOwned checkMagic AccountView.dataLen AccountView.readDataU32
  simp only [bind_assoc]
  refine vr_bind (vr_reqKeyEq _ _ _) fun _ => ?_
  refine vr_bind (vr_rawLoadU64 _) fun _ => ?_
  refine vr_bind (vr_require _ _) fun _ => ?_
  refine vr_bind (vr_loadU32 _ _) fun _ => vr_require _ _

private theorem vr_checkTokenProg (t : AccountView) : VaultReplaySafe (Kernels.checkTokenProg t) := by
  unfold Kernels.checkTokenProg LeanSVM.Token2022.checkTokenOr2022ProgWithErr
  have hSpl (k : Ptr) : VaultReplaySafe (LeanSVM.Token2022.keyIsSplToken k) := by
    unfold LeanSVM.Token2022.keyIsSplToken
    exact vr_bind (vr_loadU64 _ _) fun _ => vr_bind (vr_loadU64 _ _) fun _ =>
      vr_bind (vr_loadU64 _ _) fun _ => vr_bind (vr_loadU64 _ _) fun _ => vr_pure _
  have h22 (k : Ptr) : VaultReplaySafe (LeanSVM.Token2022.keyIsToken2022 k) := by
    unfold LeanSVM.Token2022.keyIsToken2022
    exact vr_bind (vr_loadU64 _ _) fun _ => vr_bind (vr_loadU64 _ _) fun _ =>
      vr_bind (vr_loadU64 _ _) fun _ => vr_bind (vr_loadU64 _ _) fun _ => vr_pure _
  exact vr_bind (hSpl _) fun _ => vr_bind (h22 _) fun _ => vr_require _ _

private theorem vr_checkVaultMint (d : Ptr) (m v t : AccountView) :
    VaultReplaySafe (Kernels.checkDexVaultAndMint d m v t) := by
  unfold Kernels.checkDexVaultAndMint
  refine vr_bind (vr_reqNonDup _ _) fun _ => ?_
  refine vr_bind (vr_reqNonDup _ _) fun _ => ?_
  refine vr_bind (vr_reqNonDup _ _) fun _ => ?_
  refine vr_bind (vr_checkTokenProg _) fun _ => ?_
  refine vr_bind (vr_reqKeyEq _ _ _) fun _ => ?_
  refine vr_bind (vr_reqKeyEq _ _ _) fun _ => ?_
  refine vr_bind (vr_reqKeyEq _ _ _) fun _ => vr_reqKeyEq _ _ _

private theorem vr_add64 (p off v e : UInt64) : VaultReplaySafe (addU64AtErr p off v e) :=
  ⟨fun s1 s2 r t1 hEq hRun => by
    obtain ⟨hOv, hr, hNat, rfl⟩ := (addU64AtErr_ok_iff ..).mp hRun
    have hRd : s2.readU64 (p + off) = s1.readU64 (p + off) := by
      simp only [SvmState.readU64, SvmState.readU32, hEq.1]
    refine ⟨s2.writeU64 (p + off) r, (addU64AtErr_ok_iff ..).mpr ⟨hRd ▸ hOv, hRd ▸ hr, hRd ▸ hNat, rfl⟩,
      ?_, hEq.2.1, hEq.2.2.1, hEq.2.2.2.1, hEq.2.2.2.2.1, hEq.2.2.2.2.2.1, hEq.2.2.2.2.2.2.1,
      hEq.2.2.2.2.2.2.2⟩
    dsimp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
    rw [hEq.1]⟩

private theorem vr_sub64 (p off v e : UInt64) : VaultReplaySafe (subU64At p off v e) :=
  ⟨fun s1 s2 r t1 hEq hRun => by
    obtain ⟨hLe, hr, hNat, rfl⟩ := (subU64At_ok_iff ..).mp hRun
    have hRd : s2.readU64 (p + off) = s1.readU64 (p + off) := by
      simp only [SvmState.readU64, SvmState.readU32, hEq.1]
    refine ⟨s2.writeU64 (p + off) r, (subU64At_ok_iff ..).mpr ⟨hRd ▸ hLe, hRd ▸ hr, hRd ▸ hNat, rfl⟩,
      ?_, hEq.2.1, hEq.2.2.1, hEq.2.2.2.1, hEq.2.2.2.2.1, hEq.2.2.2.2.2.1, hEq.2.2.2.2.2.2.1,
      hEq.2.2.2.2.2.2.2⟩
    dsimp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
    rw [hEq.1]⟩

private theorem vr_xfer (tok src m dst auth amt : UInt64) (dec : UInt8) :
    VaultReplaySafe (CPI.tokenTransferChecked tok src m dst auth amt dec) := by
  unfold CPI.tokenTransferChecked
  refine vr_bind (vr_stackAlloc _) fun _ => vr_bind (vr_storeU64 ..) fun _ =>
    vr_bind (vr_storeU64 ..) fun _ => vr_bind (vr_storeU64 ..) fun _ =>
    vr_bind (vr_storeU64 ..) fun _ => vr_execXfer ..

private theorem vr_xferSigned (tok src m dst auth amt : UInt64) (dec : UInt8)
    (tag : UInt32) (kp : Ptr) (b : UInt8) :
    VaultReplaySafe (CPI.tokenTransferCheckedSigned tok src m dst auth amt dec tag kp b) := by
  unfold CPI.tokenTransferCheckedSigned
  refine vr_bind (vr_stackAlloc _) fun _ => vr_bind (vr_storeU64 ..) fun _ =>
    vr_bind (vr_storeU64 ..) fun _ => vr_bind (vr_storeU64 ..) fun _ =>
    vr_bind (vr_storeU64 ..) fun _ => vr_bind (vr_storeU32 ..) fun _ =>
    vr_bind (vr_storeU8 ..) fun _ => vr_bind (vr_storeU64 ..) fun _ =>
    vr_bind (vr_storeU64 ..) fun _ => vr_bind (vr_storeU64 ..) fun _ =>
    vr_bind (vr_storeU64 ..) fun _ => vr_bind (vr_storeU64 ..) fun _ =>
    vr_bind (vr_storeU64 ..) fun _ => vr_bind (vr_storeU64 ..) fun _ =>
    vr_bind (vr_storeU64 ..) fun _ => vr_execXfer ..

private theorem vr_pubkeyIsZero (p : Ptr) : VaultReplaySafe (Kernels.pubkeyIsZero p) := by
  unfold Kernels.pubkeyIsZero
  refine vr_bind (vr_loadU64 _ _) fun _ => vr_bind (vr_loadU64 _ _) fun _ =>
    vr_bind (vr_loadU64 _ _) fun _ => vr_bind (vr_loadU64 _ _) fun _ => vr_pure _

private theorem vr_deposit_op (isBuf : Bool) :
    VaultReplaySafe ((if isBuf then handleDepositBuffer else handleDepositInsurance) ACC_MEM_LO) := by
  cases isBuf with
  | false =>
    unfold handleDepositInsurance Market.get_status Dex.get_decimals Market.add_insurance
      Dex.add_totalInsurance Dex.add_vaultBalance
    refine vr_bind (vr_unpack7 _) fun _ => vr_bind (vr_require _ _) fun _ =>
      vr_bind (vr_reqSigner _) fun _ => vr_bind (vr_reqWritable _) fun _ =>
      vr_bind (vr_reqWritable _) fun _ => vr_bind (vr_reqWritable _) fun _ =>
      vr_bind (vr_reqWritable _) fun _ => vr_bind (vr_ownedMagic ..) fun _ =>
      vr_bind (vr_ownedMagic ..) fun _ => vr_bind (vr_reqKeyEq ..) fun _ =>
      vr_bind (vr_checkVaultMint ..) fun _ => vr_bind (vr_reqKeyNe ..) fun _ =>
      vr_bind (vr_loadU8 ..) fun _ => vr_bind (vr_require _ _) fun _ =>
      vr_bind (vr_loadU64 ..) fun _ => vr_bind (vr_require _ _) fun _ =>
      vr_bind (vr_loadU8 ..) fun _ => vr_bind (vr_xfer ..) fun _ =>
      vr_bind (vr_add64 ..) fun _ => vr_bind (vr_add64 ..) fun _ =>
      vr_bind (vr_add64 ..) fun _ => vr_pure _
  | true =>
    unfold handleDepositBuffer Market.get_status Dex.get_decimals Market.add_buffer
      Dex.add_totalBuffer Dex.add_vaultBalance
    refine vr_bind (vr_unpack7 _) fun _ => vr_bind (vr_require _ _) fun _ =>
      vr_bind (vr_reqSigner _) fun _ => vr_bind (vr_reqWritable _) fun _ =>
      vr_bind (vr_reqWritable _) fun _ => vr_bind (vr_reqWritable _) fun _ =>
      vr_bind (vr_reqWritable _) fun _ => vr_bind (vr_ownedMagic ..) fun _ =>
      vr_bind (vr_ownedMagic ..) fun _ => vr_bind (vr_reqKeyEq ..) fun _ =>
      vr_bind (vr_checkVaultMint ..) fun _ => vr_bind (vr_reqKeyNe ..) fun _ =>
      vr_bind (vr_loadU8 ..) fun _ => vr_bind (vr_require _ _) fun _ =>
      vr_bind (vr_loadU64 ..) fun _ => vr_bind (vr_require _ _) fun _ =>
      vr_bind (vr_loadU8 ..) fun _ => vr_bind (vr_xfer ..) fun _ =>
      vr_bind (vr_add64 ..) fun _ => vr_bind (vr_add64 ..) fun _ =>
      vr_bind (vr_add64 ..) fun _ => vr_pure _

private theorem vr_withdraw_op (isBuf : Bool) :
    VaultReplaySafe ((if isBuf then handleWithdrawBuffer else handleWithdrawInsurance) ACC_MEM_LO) := by
  cases isBuf with
  | false =>
    unfold handleWithdrawInsurance Market.get_insurance Dex.get_decimals Dex.get_vaultBump
      Market.sub_insurance Dex.sub_totalInsurance Dex.sub_vaultBalance
    refine vr_bind (vr_unpack7 _) fun _ => vr_bind (vr_require _ _) fun _ =>
      vr_bind (vr_reqSigner _) fun _ => vr_bind (vr_reqWritable _) fun _ =>
      vr_bind (vr_reqWritable _) fun _ => vr_bind (vr_reqWritable _) fun _ =>
      vr_bind (vr_reqWritable _) fun _ => vr_bind (vr_ownedMagic ..) fun _ =>
      vr_bind (vr_ownedMagic ..) fun _ => vr_bind (vr_reqKeyEq ..) fun _ =>
      vr_bind (vr_pubkeyIsZero _) fun _ => vr_bind (vr_require _ _) fun _ =>
      vr_bind (vr_reqKeyEq ..) fun _ => vr_bind (vr_checkVaultMint ..) fun _ =>
      vr_bind (vr_reqKeyNe ..) fun _ => vr_bind (vr_loadU64 ..) fun _ =>
      vr_bind (vr_require _ _) fun _ => vr_bind (vr_loadU64 ..) fun _ =>
      vr_bind (vr_require _ _) fun _ => vr_bind (vr_sub64 ..) fun _ =>
      vr_bind (vr_sub64 ..) fun _ => vr_bind (vr_sub64 ..) fun _ =>
      vr_bind (vr_loadU8 ..) fun _ => vr_bind (vr_loadU8 ..) fun _ => vr_xferSigned ..
  | true =>
    unfold handleWithdrawBuffer Market.get_buffer Dex.get_decimals Dex.get_vaultBump
      Market.sub_buffer Dex.sub_totalBuffer Dex.sub_vaultBalance
    refine vr_bind (vr_unpack7 _) fun _ => vr_bind (vr_require _ _) fun _ =>
      vr_bind (vr_reqSigner _) fun _ => vr_bind (vr_reqWritable _) fun _ =>
      vr_bind (vr_reqWritable _) fun _ => vr_bind (vr_reqWritable _) fun _ =>
      vr_bind (vr_reqWritable _) fun _ => vr_bind (vr_ownedMagic ..) fun _ =>
      vr_bind (vr_ownedMagic ..) fun _ => vr_bind (vr_reqKeyEq ..) fun _ =>
      vr_bind (vr_pubkeyIsZero _) fun _ => vr_bind (vr_require _ _) fun _ =>
      vr_bind (vr_reqKeyEq ..) fun _ => vr_bind (vr_checkVaultMint ..) fun _ =>
      vr_bind (vr_reqKeyNe ..) fun _ => vr_bind (vr_loadU64 ..) fun _ =>
      vr_bind (vr_require _ _) fun _ => vr_bind (vr_loadU64 ..) fun _ =>
      vr_bind (vr_require _ _) fun _ => vr_bind (vr_sub64 ..) fun _ =>
      vr_bind (vr_sub64 ..) fun _ => vr_bind (vr_sub64 ..) fun _ =>
      vr_bind (vr_loadU8 ..) fun _ => vr_bind (vr_loadU8 ..) fun _ => vr_xferSigned ..

/-- Replay any of the four compiled Core pool handlers from a marshaled CPI callee state `s1`
to an equivalent `serializeTx` state `s2` (`cpiBaselineMem = none`), preserving exact `mem`. -/
theorem replay_core_pool_handler (isWithdraw isBuf : Bool) {s1 s2 t1 : SvmState}
    (hEq : CoreVaultStateEq s1 s2)
    (hRun : (if isWithdraw then (if isBuf then handleWithdrawBuffer else handleWithdrawInsurance)
      else (if isBuf then handleDepositBuffer else handleDepositInsurance)) ACC_MEM_LO s1 = .ok () t1) :
    ∃ t2, (if isWithdraw then (if isBuf then handleWithdrawBuffer else handleWithdrawInsurance)
      else (if isBuf then handleDepositBuffer else handleDepositInsurance)) ACC_MEM_LO s2 = .ok () t2 ∧
      t2.mem = t1.mem := by
  cases isWithdraw with
  | false =>
    obtain ⟨t2, h2, hEq2⟩ := (vr_deposit_op isBuf).replay _ _ _ _ hEq hRun
    exact ⟨t2, h2, hEq2.1.symm⟩
  | true =>
    obtain ⟨t2, h2, hEq2⟩ := (vr_withdraw_op isBuf).replay _ _ _ _ hEq hRun
    exact ⟨t2, h2, hEq2.1.symm⟩

#print axioms replay_core_pool_handler
end Percolator.Verify.TypedAuthenticCoreReplay
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticCoreReplay."
