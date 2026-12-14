import Percolator.Verify.TypedVaultLpWitnessFixture

/-!
Closed, non-vacuous compiled witnesses for Issue #150:
1. `VaultLpStep.vaultRequestWithdraw` executing compiled `PercolatorVault.dispatch` Op 5
   (`handleRequestWithdrawVault`) with WRITABLE `sampleVaultKey`, WRITABLE `sampleUser2RecKey`,
   and WRITABLE `sampleLpPflKey`, preserving `sampleOtherRecKey` (`shares = 400000`,
   `pending = 50000`), `VaultLiveAt`, and **derived** `NavPerShareNonDecreasing`.
2. Tightened `VaultLpStep.coreDispatchNonOwner` (satisfying `hNoLpMatcherFill`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpRequestWitness

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultLpHistory
open Percolator.Verify.TypedVaultLpWitnessFixture

/-! ### 1. Closed Compiled Op 5 (`vaultRequestWithdraw`) Witness -/

/-- 304-byte live `PercolatorVault` with consistent `totalPendingShares = 50000`
(`sampleOtherRecAcct` `50000` + `sampleUser2RecFreshAcct` `0`) and `pdaBump = 253`. -/
def sampleVaultReqData : ByteArray :=
  wWord (MAGIC_PVAULT.toUInt64 ||| ((253 : UInt64) <<< 32) ||| ((1 : UInt64) <<< 40)) ++
    wPub concreteTypedWorld.progId ++ wPub concreteTypedWorld.dexKey ++ wPub sampleLpPflKey ++
    wZeros 32 ++ wWord 0 ++ wWord 0 ++ wWord 1000000 ++ wWord 0 ++
    wPub sampleMatcherProgId ++ wWord 1 ++ wZeros 56 ++
    wWord 0 ++ wWord 1000000 ++ wWord 0 ++ wWord 0 ++ wWord 50000

def sampleVaultReqAcct : ChainAcct :=
  wAcct sampleVaultKey sampleVaultProgId 2000000 sampleVaultReqData

/-- 152-byte receipt for `sampleUser2Key` with `shares = 400000` and `pendingWithdrawShares = 0`
(ready for `RequestWithdrawVault` Op 5). -/
def sampleUser2RecFreshData : ByteArray :=
  wWord MAGIC_PVREC.toUInt64 ++ wPub sampleVaultKey ++ wPub sampleUser2Key ++
    wWord 400000 ++ wWord 0 ++ wWord 0 ++ wZeros 56

def sampleUser2RecFreshAcct : ChainAcct :=
  wAcct sampleUser2RecKey sampleVaultProgId 500000 sampleUser2RecFreshData

def sampleReqAccts : List ChainAcct :=
  [sampleLpPflAcct, sampleVaultReqAcct, sampleOtherRecAcct, sampleUser2RecFreshAcct, sampleDexAcct,
    sampleUser2Acct, sampleUser2TokAcct, sampleMintAcct, sampleDexVaultAcct, sampleVaultAuthAcct,
    sampleTokProgAcct, sampleCoreProgAcct, sampleAmmCtxAcct, samplePayerAcct]

def sampleDbReq : AccountDb where
  slot := 10
  accts := fun k => sampleReqAccts.find? (fun a => a.key == k)
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

private theorem sampleReqAccts_stride_all :
    sampleReqAccts.all
      (fun x => decide (x.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true := by
  decide +kernel

private theorem sampleDbReq_stride_bound (k : Pubkey) :
    (sampleDbReq.acctOrEmpty k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  unfold Chain.acctOrEmpty sampleDbReq
  dsimp only
  cases h : sampleReqAccts.find? (fun a => a.key == k) with
  | none =>
    dsimp only
    decide
  | some a =>
    exact of_decide_eq_true
      (List.all_eq_true.mp sampleReqAccts_stride_all a (List.mem_of_find?_eq_some h))

theorem sampleReq_pfl_lk : sampleDbReq.accts sampleLpPflKey = some sampleLpPflAcct := by
  change sampleReqAccts.find? (fun a => a.key == sampleLpPflKey) = some sampleLpPflAcct
  unfold sampleReqAccts
  apply List.find?_cons_of_pos
  decide +kernel

theorem sampleReq_vault_lk : sampleDbReq.accts sampleVaultKey = some sampleVaultReqAcct := by
  change sampleReqAccts.find? (fun a => a.key == sampleVaultKey) = some sampleVaultReqAcct
  unfold sampleReqAccts
  rw [List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel

theorem sampleReq_otherRec_lk : sampleDbReq.accts sampleOtherRecKey = some sampleOtherRecAcct := by
  change sampleReqAccts.find? (fun a => a.key == sampleOtherRecKey) = some sampleOtherRecAcct
  unfold sampleReqAccts
  rw [List.find?_cons_of_neg (by decide +kernel), List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel

theorem sampleReq_pfl_open :
    OpenPortfolioAt sampleVaultLpConfig.w.progId sampleVaultLpConfig.w.dexKey
      sampleVaultLpConfig.vaultAuthPda sampleDbReq sampleVaultLpConfig.lpPflKey :=
  ⟨sampleLpPflAcct, sampleReq_pfl_lk, ⟨rfl, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩

theorem sampleReq_vault_live :
    VaultLiveAt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey sampleDbReq := by
  have hTot : vaultTotalShares sampleDbReq sampleVaultKey = 1000000 := by
    unfold vaultTotalShares Chain.acctOrEmpty
    rw [sampleReq_vault_lk]
    decide +kernel
  exact ⟨⟨sampleVaultReqAcct, sampleReq_vault_lk, rfl, by decide +kernel, by decide +kernel⟩,
    hTot.symm ▸ (by decide)⟩

theorem sampleReq_rec_protected :
    ProtectedVaultReceipt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey
      sampleOtherRecKey sampleOtherLpOwner sampleDbReq :=
  ⟨⟨sampleOtherRecAcct, sampleReq_otherRec_lk, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel⟩, ⟨sampleOtherRecAcct, sampleReq_otherRec_lk, by decide +kernel, by decide +kernel⟩⟩

/-- Op 5 (`RequestWithdrawVault`) with WRITABLE `sampleVaultKey`, WRITABLE `sampleUser2RecKey`,
and WRITABLE `sampleLpPflKey`, requesting `reqShares = 50000` (total pending `50000 → 100000`). -/
def reqMetas : List TxAccMeta :=
  [⟨sampleVaultKey, true⟩, ⟨sampleUser2RecKey, true⟩, ⟨sampleUser2Key, false⟩,
   ⟨sampleLpPflKey, true⟩, ⟨concreteTypedWorld.progId, false⟩]
def reqSigners : List Pubkey := [sampleUser2Key]
def reqIx : ByteArray := ByteArray.mk #[5] ++ wWord 50000

private theorem req_bounds : AgaveTxBounds sampleDbReq reqMetas reqSigners reqIx :=
  ⟨by decide, fun m _ => sampleDbReq_stride_bound m.key, by decide +kernel⟩

private theorem req_dispatch_ok :
    ∃ t, PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi sampleDbReq reqMetas reqSigners reqIx
        sampleVaultLpConfig.vaultProgId defaultCpiHandler) = .ok () t ∧
      vaultPendingOf (commitTx sampleDbReq reqMetas reqSigners t) sampleUser2RecKey = 50000 ∧
      vaultTotalPendingShares (commitTx sampleDbReq reqMetas reqSigners t) sampleVaultKey = 100000 := by
  have h : (match PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi sampleDbReq reqMetas reqSigners reqIx
        sampleVaultLpConfig.vaultProgId defaultCpiHandler) with
    | .ok () t =>
      (vaultPendingOf (commitTx sampleDbReq reqMetas reqSigners t) sampleUser2RecKey == 50000) &&
      (vaultTotalPendingShares (commitTx sampleDbReq reqMetas reqSigners t) sampleVaultKey == 100000)
    | .err _ _ => false) = true := by
    decide +kernel
  cases hRun : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi sampleDbReq reqMetas reqSigners reqIx
        sampleVaultLpConfig.vaultProgId defaultCpiHandler) with
  | err _ _ =>
    rw [hRun] at h
    cases h
  | ok u t =>
    cases u
    rw [hRun] at h
    rw [Bool.and_eq_true] at h
    exact ⟨t, rfl, beq_iff_eq.mp h.1, beq_iff_eq.mp h.2⟩

/-- Closed inhabitant of `VaultLpStep.vaultRequestWithdraw` executing compiled
`PercolatorVault.dispatch` Op 5 with WRITABLE `sampleVaultKey` and WRITABLE `sampleLpPflKey`,
raising `sampleUser2RecKey`'s pending shares from `0` to `50000` and vault-wide
`totalPendingShares` from `50000` to `100000` (impossible for `.tick`). -/
theorem witness_vaultRequestWithdraw_step :
    ∃ c', VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      sampleDbReq c' ∧
      vaultPendingOf c' sampleUser2RecKey = 50000 ∧
      vaultTotalPendingShares c' sampleVaultKey = 100000 := by
  obtain ⟨t, hRun, hPend50, hTotPend100⟩ := req_dispatch_ok
  exact ⟨commitTx sampleDbReq reqMetas reqSigners t,
    .vaultRequestWithdraw reqMetas reqSigners reqIx defaultCpiHandler t req_bounds
      (by decide) (by decide) (by decide) hRun, hPend50, hTotPend100⟩

/-- Closed 2-step `VaultLpHistory` (`vaultRequestWithdraw` Op 5 -> `tick`) instantiating headline
`vault_lp_history_rule_bounded_ni` with **derived** `NavPerShareNonDecreasing`, concrete committed
delta `vaultPendingOf cN sampleUser2RecKey = 50000` (was `0`) and consistent vault-wide
`vaultTotalPendingShares cN sampleVaultKey = 100000` (was `50000`), and verbatim preservation of
`sampleOtherRecKey` (`shares = 400000`, `pending = 50000`)! -/
theorem witness_history_requestWithdraw_headline :
    ∃ cN postPfl postRec,
      VaultLpHistory sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner true sampleDbReq cN ∧
      vaultPendingOf cN sampleUser2RecKey = 50000 ∧
      vaultTotalPendingShares cN sampleVaultKey = 100000 ∧
      cN.accts sampleLpPflKey = some postPfl ∧
      NavPerShareNonDecreasing (VaultRealizedEquity sampleLpPflAcct) (VaultRealizedEquity postPfl)
        (vaultTotalShares sampleDbReq sampleVaultKey) (vaultTotalShares cN sampleVaultKey) ∧
      VaultLiveAt sampleVaultProgId sampleVaultKey cN ∧
      cN.accts sampleOtherRecKey = some postRec ∧
      vaultSharesOf cN sampleOtherRecKey = 400000 ∧
      vaultPendingOf cN sampleOtherRecKey = 50000 := by
  obtain ⟨cReq, sReq, hPendU2, hTotPend⟩ := witness_vaultRequestWithdraw_step
  have hHist : VaultLpHistory sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner true
      sampleDbReq cReq :=
    .snocCapital (.snocCapital (.refl true sampleDbReq) sReq) (.tick (Nat.le_refl _) rfl)
  obtain ⟨⟨postPfl, hPfl, _, _, hNav⟩, hLive, ⟨postRec, hRec, _, _, _, hSh, hPend⟩⟩ :=
    vault_lp_history_rule_bounded_ni hHist sampleReq_pfl_open sampleReq_pfl_lk
      sampleReq_vault_live sampleReq_rec_protected sampleReq_otherRec_lk
  have hSh0 : vaultSharesOf sampleDbReq sampleOtherRecKey = 400000 := by
    unfold vaultSharesOf Chain.acctOrEmpty
    rw [sampleReq_otherRec_lk]
    decide +kernel
  have hPend0 : vaultPendingOf sampleDbReq sampleOtherRecKey = 50000 := by
    unfold vaultPendingOf Chain.acctOrEmpty
    rw [sampleReq_otherRec_lk]
    decide +kernel
  exact ⟨cReq, postPfl, postRec, hHist, hPendU2, hTotPend, hPfl, hNav rfl, hLive, hRec,
    hSh.trans hSh0, hPend.trans hPend0⟩

/-! ### 2. Closed Witness for Tightened `VaultLpStep.coreDispatchNonOwner` -/

/-- Closed inhabitant of tightened `VaultLpStep.coreDispatchNonOwner` (with `hNoLpMatcherFill`). -/
theorem witness_coreDispatchNonOwner_step :
    ∃ c', VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .marketOrTakeover
      sampleDb0 c' :=
  ⟨executeChainTxnWithCpi sampleDb0 sampleVaultLpConfig.w.progId Core.dispatch [] [] .empty defaultCpiHandler,
    .coreDispatchNonOwner [] [] .empty defaultCpiHandler
      ⟨by decide, fun _ h => False.elim (List.not_mem_nil h), by decide +kernel⟩
      (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _)
      (Or.inl (by decide)) (fun h => by cases h)
      (fun _ h => False.elim (List.not_mem_nil h)) (fun _ h => False.elim (List.not_mem_nil h))⟩

#print axioms witness_vaultRequestWithdraw_step
#print axioms witness_history_requestWithdraw_headline
#print axioms witness_coreDispatchNonOwner_step

end Percolator.Verify.TypedVaultLpRequestWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpRequestWitness."
