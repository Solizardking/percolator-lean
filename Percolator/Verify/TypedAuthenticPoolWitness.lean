import Percolator.Verify.TypedAuthenticPoolWitnessMarshal
import Percolator.Verify.TypedAuthenticInterleavedPoolHistory

/-!
Concrete non-vacuity witness closing Astra 6.3 P2 (Issue #133):
1. Instantiates `ModuleEnv concreteTypedWorld witTracking` (`witEnv`) on `concreteTypedWorld`
   with distinct off-curve PDAs (`witInsPool ≠ witBufPool ≠ concreteTypedWorld.vaultKey`).
2. Starts at the exact funded boundary `dex.vaultBalance = 4000 = vault.splAmount` (`witChain0`,
   `witChain0_inv`, `witSnap0`).
3. Executes a genuine 100-unit insurance deposit through compiled `InsuranceModule.dispatch`
   on `serializeLinkedCoreTx` under `AuthenticCpi` (invoking compiled `Core.dispatch` which in
   turn executes an authentic SPL Token `transferChecked` CPI moving 100 tokens from `witUserTokKey`
   to `concreteTypedWorld.vaultKey`).
4. Lifts the committed transaction into a 1-step `Type`-valued `InterleavedPoolTrace` and applies
   `interleaved_agave_module_pool_nav`, proving:
   - `concreteTypedWorld.Inv witChain1` (genuine preservation at the funded boundary!),
   - exact post-commit balances (`dex.vaultBalance = 4100`, `vault.splAmount = 4100`,
     `userTok.splAmount = 900`, `mkt.insurance = 600`, `insPool.totalShares = 600`),
   - exact step-for-step projected log (`log.length = 1`, `log.map ... = [(witChain0, witChain1)]`),
     `InsPoolTrace`, `BufferTrace`, `sN.nav.Good`, and pre-resolution NAV monotonicity.
-/
namespace Percolator.Verify.TypedAuthenticPoolWitness

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedBufferExitLiveness Percolator.Verify.TypedCoreLiveOpsDischarge
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticInterleavedPoolHistory
open Percolator.Verify.TypedAuthenticPoolWitnessSetup Percolator.Verify.TypedAuthenticPoolWitnessCore
open Percolator.Verify.TypedAuthenticPoolWitnessMod Percolator.Verify.TypedAuthenticPoolWitnessMarshal

private theorem wit_commit_readU64 (post : SvmState) (j : Nat) (k : Pubkey) (len off : Nat)
    (val : UInt64) (hj : j < witMetas.length) (hw : metaIsWritable witMetas k = true)
    (hkj : (witMetas[j]'hj).key = k)
    (hNd : (witSpecs[j]'(by
      simp only [witSpecs, witMetas, List.length_cons, List.length_nil] at hj ⊢
      exact hj)).isDup = false)
    (hLen : post.readU64 (witA j + ABI.accDataLenOffset) = UInt64.ofNat len)
    (hLenN : (UInt64.ofNat len).toNat = len)
    (hOff : off + 8 ≤ len) (hNW : (dataPtr (witA j)).toNat + off + 8 ≤ 2 ^ 64)
    (hVal : post.readU64 (dataPtr (witA j) + UInt64.ofNat off) = val) :
    ∃ acct, (commitTx witChain0 witMetas [witUserKey] post).accts k = some acct ∧
      byteArrayReadU64 acct.data off = val := by
  have hNd' : ((txAccSpecs witChain0 witMetas [witUserKey])[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false := by
    simp only [witSpecs_eq]
    exact hNd
  have hAt := commitTx_writable_at_slot witChain0 witMetas [witUserKey] post hw hj hkj hNd'
  refine ⟨_, hAt, ?_⟩
  unfold readChainAcctFromSlot
  simp only [witSpecs_eq]
  change byteArrayReadU64 (readByteArray post (dataPtr (witA j))
    (post.readU64 (witA j + ABI.accDataLenOffset)).toNat) off = val
  rw [hLen, hLenN, byteArrayReadU64_readByteArray post (dataPtr (witA j)) len off hOff hNW, hVal]

/-- Concrete non-vacuity witness on `concreteTypedWorld`:
    instantiates `ModuleEnv`, starts at exact funded boundary `dex.vaultBalance = 4000 = vault.splAmount`,
    executes a compiled 100-unit `InsuranceModule.dispatch` deposit in `.committed` CPI mode with
    authentic Core + SPL Token transfer, and proves `w.Inv`, NAV projection, and all 5 post-commit
    balances (`dex.vaultBalance = 4100`, `vault.splAmount = 4100`, `userTok.splAmount = 900`,
    `mkt.insurance = 600`, `insPool.totalShares = 600`). -/
theorem concrete_funded_deposit_witness :
    ∃ (post : SvmState),
      let witChain1 := commitTx witChain0 witMetas [witUserKey] post
      Nonempty (ModuleEnv concreteTypedWorld witTracking) ∧
      concreteTypedWorld.Inv witChain0 ∧
      InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedCoreTx concreteTypedWorld.progId witChain0 witMetas [witUserKey] witIx
          witTracking.moduleId witCpi) = .ok () post ∧
      concreteTypedWorld.Inv witChain1 ∧
      (∃ a, witChain1.accts concreteTypedWorld.dexKey = some a ∧
        (dexOf a).vaultBalance = 4100) ∧
      (∃ a, witChain1.accts concreteTypedWorld.vaultKey = some a ∧ a.splAmount = 4100) ∧
      (∃ a, witChain1.accts witUserTokKey = some a ∧ a.splAmount = 900) ∧
      (∃ a, witChain1.accts witMktKey = some a ∧ acctMktInsurance a = 600) ∧
      (∃ a, witChain1.accts witInsPool = some a ∧
        byteArrayReadU64 a.data InsPoolOff.totalShares.toNat = 600) ∧
      ∃ (log : List (Snapshot witTracking × Snapshot witTracking)) (sN : Snapshot witTracking),
        sN.chain = witChain1 ∧ log.length = 1 ∧
        log.map (fun e => (e.1.chain, e.2.chain)) = [(witChain0, witChain1)] ∧
        SnapLogContinuous witSnap0 sN log ∧
        InsPoolTrace witTracking.cap witSnap0.nav.insurance sN.nav.insurance ∧
        BufferTrace witSnap0.nav.buffer sN.nav.buffer ∧ sN.nav.Good := by
  obtain ⟨post, hDisp, hP3, hP7, hP5, hP4, hP0, hPL3, hPL7, hPL5, hPL4, hPL0⟩ := wit_dispatch_ok
  have hSign : ExtendedSignerOk concreteTypedWorld.isOffCurve concreteTypedWorld.allowedSigners
      concreteTypedWorld.allowedInboundPdas [witUserKey] := by
    intro k hk
    have hEq : k = witUserKey := List.mem_singleton.mp hk
    subst hEq
    have hAl : concreteTypedWorld.allowedSigners witUserKey := by
      unfold concreteTypedWorld
      decide
    exact Or.inl ⟨hAl, witUserKey_onCurve⟩
  have hLenIx : 1 ≤ witIx.size := by decide
  have hOpIx : byteArrayRead witIx 0 = 1 := by decide
  have hPool0 : witMetas.head?.map TxAccMeta.key = some witTracking.insPool := rfl
  let step : InterleavedPoolStep concreteTypedWorld witTracking witChain0
      (commitTx witChain0 witMetas [witUserKey] post) :=
    .insDeposit witMetas [witUserKey] witIx witCpi post witBounds rfl hLenIx hOpIx hPool0 hSign hDisp
  let tr : InterleavedPoolTrace concreteTypedWorld witTracking witChain0
      (commitTx witChain0 witMetas [witUserKey] post) :=
    .snoc (.refl witChain0) step
  have hDex0 : (mktOf witSnap0.nav.market).dex = concreteTypedWorld.dexKey := by
    unfold witSnap0 mktOf Market.readBytes
    simp only [witMktAcct, byteArrayReadPubkey_mkBytes]
    decide
  have hZero0 : ResolvedFrontedZero witSnap0.nav.market := by
    intro hRes
    have hAct : acctMktStatus witSnap0.nav.market = STATUS_ACTIVE := by
      unfold witSnap0 acctMktStatus
      simp only [witMktAcct, byteArrayRead_mkBytes]
      decide
    rw [hAct] at hRes
    exact absurd hRes (by decide)
  obtain ⟨log, sN, hChN, hInv1, hLogLen, hLogCh, hCont, hInsTr, hBufTr, hGoodN, -, -, -⟩ :=
    interleaved_agave_module_pool_nav tr witEnv witChain0_inv witSnap0 rfl hDex0 hZero0
      (by decide) (by decide)
  have hB3 := wit_commit_readU64 post 3 concreteTypedWorld.dexKey 136 Dex.vaultBalanceOff.toNat 4100
    (by decide) (by decide) rfl rfl hPL3 rfl (by decide) (by decide) hP3
  have hB7 := wit_commit_readU64 post 7 concreteTypedWorld.vaultKey 165 64 4100
    (by decide) (by decide) rfl rfl hPL7 rfl (by decide) (by decide) hP7
  have hB5 := wit_commit_readU64 post 5 witUserTokKey 165 64 900
    (by decide) (by decide) rfl rfl hPL5 rfl (by decide) (by decide) hP5
  have hB4 := wit_commit_readU64 post 4 witMktKey 464 Market.insuranceOff.toNat 600
    (by decide) (by decide) rfl rfl hPL4 rfl (by decide) (by decide) hP4
  have hB0 := wit_commit_readU64 post 0 witInsPool 168 InsPoolOff.totalShares.toNat 600
    (by decide) (by decide) rfl rfl hPL0 rfl (by decide) (by decide) hP0
  refine ⟨post, ⟨witEnv⟩, witChain0_inv, hDisp, hInv1, hB3, hB7, hB5, hB4, hB0,
    log, sN, hChN, hLogLen, hLogCh, hCont, hInsTr, hBufTr, hGoodN⟩

#print axioms concrete_funded_deposit_witness
end Percolator.Verify.TypedAuthenticPoolWitness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticPoolWitness."
