import Percolator.Verify.AbstractAuthenticLinkedCpiSpecs
import LeanSVM.Verify.Hygiene

/-!
Linked-CPI callee replay for Core Op 6 `DepositCollateral` (Issue #176).

`replay_core_depositCollateral` replays the compiled `handleDepositCollateral` from a marshaled CPI callee
state to the equivalent top-level `serializeTx` state with identical post-memory, and
`dispatch_depositCollateral` selects that handler from `Core.dispatch` on the opcode byte. They are the Op 6
counterparts of `AbstractAuthenticCoreReplay.replay_core_pool_handler` and
`AbstractAuthenticLinkedCpiSpecs.dispatch_pool_handler`. The `vr_*` step lemmas are local copies of the
private ones in `AbstractAuthenticCoreReplay`.
-/
namespace Percolator.Verify.AbstractLinkedCpi7Collateral

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.AbstractAuthenticCoreReplayPrims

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

private theorem vr_xfer (tok src m dst auth amt : UInt64) (dec : UInt8) :
    VaultReplaySafe (CPI.tokenTransferChecked tok src m dst auth amt dec) := by
  unfold CPI.tokenTransferChecked
  refine vr_bind (vr_stackAlloc _) fun _ => vr_bind (vr_storeU64 ..) fun _ =>
    vr_bind (vr_storeU64 ..) fun _ => vr_bind (vr_storeU64 ..) fun _ =>
    vr_bind (vr_storeU64 ..) fun _ => vr_execXfer ..

private theorem vr_depositCollateral : VaultReplaySafe (handleDepositCollateral ACC_MEM_LO) := by
  unfold handleDepositCollateral Dex.get_decimals Dex.add_vaultBalance Dex.add_totalCapital
    PortfolioHeader.add_capital
  refine vr_bind (vr_unpack7 _) fun _ => vr_bind (vr_require _ _) fun _ =>
    vr_bind (vr_reqSigner _) fun _ => vr_bind (vr_reqWritable _) fun _ =>
    vr_bind (vr_reqWritable _) fun _ => vr_bind (vr_ownedMagic ..) fun _ =>
    vr_bind (vr_ownedMagic ..) fun _ => vr_bind (vr_reqKeyEq ..) fun _ =>
    vr_bind (vr_checkVaultMint ..) fun _ => vr_bind (vr_reqKeyNe ..) fun _ =>
    vr_bind (vr_loadU64 ..) fun _ => vr_bind (vr_require _ _) fun _ =>
    vr_bind (vr_loadU8 ..) fun _ => vr_bind (vr_xfer ..) fun _ =>
    vr_bind (vr_add64 ..) fun _ => vr_bind (vr_add64 ..) fun _ =>
    vr_bind (vr_add64 ..) fun _ => vr_pure _

/-- Replay the compiled Core `handleDepositCollateral` from a marshaled CPI callee state `s1` to an equivalent
    `serializeTx` state `s2`, with identical post-memory. -/
theorem replay_core_depositCollateral {s1 s2 t1 : SvmState} (hEq : CoreVaultStateEq s1 s2)
    (hRun : handleDepositCollateral ACC_MEM_LO s1 = .ok () t1) :
    ∃ t2, handleDepositCollateral ACC_MEM_LO s2 = .ok () t2 ∧ t2.mem = t1.mem := by
  obtain ⟨t2, h2, hEq2⟩ := vr_depositCollateral.replay _ _ _ _ hEq hRun
  exact ⟨t2, h2, hEq2.1.symm⟩

/-- On a valid 9-byte-instruction input whose opcode byte is `DepositCollateral`, `Core.dispatch` is
    `handleDepositCollateral`. -/
theorem dispatch_depositCollateral {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9)
    (hOp : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.depositCollateral)
    (hDisp : Core.dispatch ACC_MEM_LO cs = .ok () cs') :
    handleDepositCollateral ACC_MEM_LO cs = .ok () cs' := by
  unfold Core.dispatch at hDisp
  obtain ⟨⟨n, first, ixS, pid⟩, s1, hP, hRest⟩ := (bind_ok_iff ..).mp hDisp
  rw [hv.parseIxOnly_valid] at hP
  cases hP
  obtain ⟨_, s2, hReq, hRest2⟩ := (bind_ok_iff ..).mp hRest
  cases hReq
  obtain ⟨op, s3, hLd, hRest3⟩ := (bind_ok_iff ..).mp hRest2
  unfold loadU8 rawLoadU8 SvmState.readU8 at hLd
  rw [u64_add_0] at hLd
  cases hLd
  rw [hOp] at hRest3
  exact by simpa [IxOp.depositCollateral, IxOp.initDex, IxOp.createMarket, IxOp.updateOracle,
    IxOp.initPortfolio] using hRest3

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpi7Collateral."
end Percolator.Verify.AbstractLinkedCpi7Collateral
