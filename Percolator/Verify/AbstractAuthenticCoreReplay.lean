import Percolator.Verify.AbstractAuthenticCoreReplayPrims

/-!
Exact replay of all four compiled Core pool handlers (`handleDepositInsurance`,
`handleDepositBuffer`, `handleWithdrawInsurance`, `handleWithdrawBuffer`) from a marshaled
CPI callee state (`cpiBaselineMem = some calMem`) to a top-level `serializeTx` state.
-/
namespace Percolator.Verify.AbstractAuthenticCoreReplay

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.AbstractAuthenticCoreReplayPrims

theorem vr_reqNonDup (a : AccountView) (e : UInt64) :
    VaultReplaySafe (AccountView.requireNonDup a e) := by
  unfold AccountView.requireNonDup
  vr_auto []

theorem vr_reqSigner (a : AccountView) : VaultReplaySafe (AccountView.requireSigner a) := by
  unfold AccountView.requireSigner AccountView.isSigner
  vr_auto []

theorem vr_reqWritable (a : AccountView) : VaultReplaySafe (AccountView.requireWritable a) := by
  unfold AccountView.requireWritable AccountView.isWritable
  vr_auto []

theorem vr_reqKeyEq (p1 p2 : Ptr) (e : UInt64) : VaultReplaySafe (requireKeyEq p1 p2 e) := by
  unfold requireKeyEq
  vr_auto []

theorem vr_reqKeyNe (p1 p2 : Ptr) (e : UInt64) : VaultReplaySafe (requireKeyNe p1 p2 e) := by
  unfold requireKeyNe
  vr_auto []

theorem vr_nextCursor (a : AccountView) : VaultReplaySafe (AccountView.nextCursor a) := by
  unfold AccountView.nextCursor
  vr_auto []

theorem vr_skipAccs_aux : ∀ k (cur : AccountView) (n : UInt64), n.toNat = k →
    VaultReplaySafe (Input.skipAccounts cur n) := fun _ cur n hk => by
  clear hk
  fun_induction Input.skipAccounts cur n with
  | case1 => exact vr_pure _
  | case2 _ _ _ ih => exact vr_bind (vr_nextCursor _) ih

theorem vr_unpack7 (input : Ptr) : VaultReplaySafe (VaultTransferAccs.unpack input) := by
  unfold VaultTransferAccs.unpack unpack7 Input.parseStrict7 Input.parse7 Input.numAccounts Input.firstAccount
  vr_auto [vr_nextCursor _, vr_skipAccs_aux _ _ _ rfl, vr_reqNonDup _ _]

theorem vr_ownedMagic (a : AccountView) (p sz : UInt64) (mag : UInt32) (e : UInt64) :
    VaultReplaySafe (checkOwnedMagic a p sz mag e) := by
  unfold checkOwnedMagic checkOwned checkMagic AccountView.dataLen AccountView.readDataU32
  vr_auto [vr_reqKeyEq _ _ _]

theorem vr_checkTokenProg (t : AccountView) : VaultReplaySafe (Kernels.checkTokenProg t) := by
  unfold Kernels.checkTokenProg LeanSVM.Token2022.checkTokenOr2022ProgWithErr LeanSVM.Token2022.keyIsSplToken
    LeanSVM.Token2022.keyIsToken2022
  vr_auto []

theorem vr_checkVaultMint (d : Ptr) (m v t : AccountView) :
    VaultReplaySafe (Kernels.checkDexVaultAndMint d m v t) := by
  unfold Kernels.checkDexVaultAndMint
  vr_auto [vr_reqNonDup _ _, vr_checkTokenProg _, vr_reqKeyEq _ _ _]

theorem vr_add64 (p off v e : UInt64) : VaultReplaySafe (addU64AtErr p off v e) := by
  unfold addU64AtErr addU64At checkedAdd64
  vr_auto []

theorem vr_xfer (tok src m dst auth amt : UInt64) (dec : UInt8) :
    VaultReplaySafe (CPI.tokenTransferChecked tok src m dst auth amt dec) := by
  unfold CPI.tokenTransferChecked
  vr_auto []
  exact vr_execXfer ..

/-- Replay any of the four compiled Core pool handlers from a marshaled CPI callee state `s1`
to an equivalent `serializeTx` state `s2` (`cpiBaselineMem = none`), preserving exact `mem`. -/
theorem replay_core_pool_handler (isWithdraw isBuf : Bool) {s1 s2 t1 : SvmState}
    (hEq : CoreVaultStateEq s1 s2)
    (hRun : (if isWithdraw then (if isBuf then handleWithdrawBuffer else handleWithdrawInsurance)
      else (if isBuf then handleDepositBuffer else handleDepositInsurance)) ACC_MEM_LO s1 = .ok () t1) :
    ∃ t2, (if isWithdraw then (if isBuf then handleWithdrawBuffer else handleWithdrawInsurance)
      else (if isBuf then handleDepositBuffer else handleDepositInsurance)) ACC_MEM_LO s2 = .ok () t2 ∧
      t2.mem = t1.mem := by
  have h : VaultReplaySafe ((if isWithdraw then (if isBuf then handleWithdrawBuffer else
      handleWithdrawInsurance) else (if isBuf then handleDepositBuffer else handleDepositInsurance))
      ACC_MEM_LO) := by
    cases isWithdraw
    all_goals cases isBuf
    all_goals simp only [handleDepositInsurance, handleDepositBuffer, handleWithdrawInsurance,
      handleWithdrawBuffer, Market.get_status, Market.get_insurance, Market.get_buffer, Dex.get_decimals,
      Dex.get_vaultBump, Market.add_insurance, Market.add_buffer, Market.sub_insurance, Market.sub_buffer,
      Dex.add_totalInsurance, Dex.add_totalBuffer, Dex.sub_totalInsurance, Dex.sub_totalBuffer,
      Dex.add_vaultBalance, Dex.sub_vaultBalance, subU64At, checkedSub64, Kernels.pubkeyIsZero,
      CPI.tokenTransferCheckedSigned, Bool.false_eq_true, ↓reduceIte]
    all_goals vr_auto [vr_unpack7 _, vr_reqSigner _, vr_reqWritable _, vr_ownedMagic .., vr_reqKeyEq ..,
      vr_reqKeyNe .., vr_checkVaultMint .., vr_add64 .., vr_xfer ..]
    all_goals exact vr_execXfer ..
  exact (h.replay _ _ _ _ hEq hRun).imp fun _ h2 => ⟨h2.1, h2.2.1.symm⟩

end Percolator.Verify.AbstractAuthenticCoreReplay
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticCoreReplay."
