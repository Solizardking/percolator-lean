import Percolator.Verify.AbstractAuthenticPoolDispatch
import Percolator.Verify.AbstractAuthenticPoolInv
import LeanSVM.Verify.Hygiene
/-! # Funded-Boundary Deposit Witness (`concrete_funded_deposit_witness`, Astra 6.3 P2, Issue #133)

Non-vacuity of the interleaved pool history on `concreteTypedWorld`: `witEnv` instantiates `ModuleEnv` with
distinct off-curve PDAs, `witChain0` sits at the exact funded boundary `dex.vaultBalance = 4000 =
vault.splAmount`, and the compiled 100-unit `InsuranceModule.dispatch` deposit of `wit_dispatch_ok` (linked Core
`DepositInsurance` with its nested SPL `TransferChecked`) is lifted into a 1-step `InterleavedPoolTrace` whose
committed balances are read back with `AbstractLinkedCpiTx.commit_readU64`. -/
namespace Percolator.Verify.AbstractAuthenticPoolWitness

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedBufferExitLiveness Percolator.Verify.TypedCoreLiveOpsDischarge
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticInterleavedPoolHistory Percolator.Verify.AbstractLinkedCpiTx
open Percolator.Verify.AbstractAuthenticPoolSetup Percolator.Verify.AbstractAuthenticPoolInv
open Percolator.Verify.AbstractAuthenticPoolRun Percolator.Verify.AbstractAuthenticPoolDispatch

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
  have hB3 := commit_readU64 witSpecs_eq post 3 concreteTypedWorld.dexKey 136 Dex.vaultBalanceOff.toNat 4100
    hPL3 hP3 (by decide) (by decide) rfl rfl (by decide) (by decide) rfl
  have hB7 := commit_readU64 witSpecs_eq post 7 concreteTypedWorld.vaultKey 165 64 4100
    hPL7 hP7 (by decide) (by decide) rfl rfl (by decide) (by decide) rfl
  have hB5 := commit_readU64 witSpecs_eq post 5 witUserTokKey 165 64 900
    hPL5 hP5 (by decide) (by decide) rfl rfl (by decide) (by decide) rfl
  have hB4 := commit_readU64 witSpecs_eq post 4 witMktKey 464 Market.insuranceOff.toNat 600
    hPL4 hP4 (by decide) (by decide) rfl rfl (by decide) (by decide) rfl
  have hB0 := commit_readU64 witSpecs_eq post 0 witInsPool 168 InsPoolOff.totalShares.toNat 600
    hPL0 hP0 (by decide) (by decide) rfl rfl (by decide) (by decide) rfl
  refine ⟨post, ⟨witEnv⟩, witChain0_inv, hDisp, hInv1, hB3, hB7, hB5, hB4, hB0,
    log, sN, hChN, hLogLen, hLogCh, hCont, hInsTr, hBufTr, hGoodN⟩

end Percolator.Verify.AbstractAuthenticPoolWitness
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticPoolWitness."
