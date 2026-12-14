import Percolator.Verify.TypedVaultQueueLiveStepProof
import Percolator.Verify.TypedVaultLpOracleAmmWitness
import LeanSVM.Verify.Hygiene

/-!
Real compiled live-AMM Core trade witness (`CompiledVaultLiveQueueStep.coreOracleAmmFill`)
executing `handleTradeWithMatcher` + Agave-marshaling `oracleAmmCpiHandler` +
`OracleAmmMatcher.handleOracleAmmQuote` on `sampleDbAmm → c'`, closing a 100,000-unit LP
short leg (`rawBasis: 100000 → 0`) and extracting `LegitimateTradingLoss` (with
`OracleAmmLpFillCert`) via `TypedVaultLpStepProof3.step_coreOracleAmmFill_ni`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueLiveAmmWitness

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedVaultQueueLiveStep
open Percolator.Verify.TypedVaultQueueLiveStepProof

private theorem core_dispatch_op23_of_handle {s post : SvmState} {n : UInt64}
    {accPtr ixPtr ixLen progPtr : Ptr}
    (hParse : Input.parseIxOnly ACC_MEM_LO s = .ok (n, accPtr, ⟨ixPtr, ixLen⟩, progPtr) s)
    (hLen : ixLen ≥ 1)
    (hOp : s.readU8 ixPtr = IxOp.tradeWithMatcher)
    (hRun : handleTradeWithMatcher ACC_MEM_LO s = .ok () post) :
    Core.dispatch ACC_MEM_LO s = .ok () post := by
  unfold Core.dispatch
  simp only [Bind.bind, SolanaM.bind, hParse, SolanaM.require, hLen, decide_true, ↓reduceIte,
    SolanaM.pure, loadU8, rawLoadU8, u64_add_0, hOp]
  exact hRun

/-- **Real Compiled Live-AMM Trade Witness (`compiled_vault_live_amm_trade_witness`):**
Executes compiled `Core.dispatch` Op 23 (`handleTradeWithMatcher`) + Agave-marshaling
`oracleAmmCpiHandler` + `OracleAmmMatcher.handleOracleAmmQuote` on `sampleDbAmm → c'`,
instantiates `CompiledVaultLiveQueueStep.coreOracleAmmFill`, mutates LP short leg
`rawBasis: 100000 → 0`, and extracts `LegitimateTradingLoss` (with `OracleAmmLpFillCert`). -/
theorem compiled_vault_live_amm_trade_witness :
    ∃ (c' : Chain) (post : SvmState) (lossDelta : Nat),
      CompiledVaultLiveQueueStep TypedVaultLpWitnessFixture.sampleVaultLpConfig
        TypedVaultLpWitnessFixture.sampleOtherRecKey TypedVaultLpWitnessFixture.sampleOtherLpOwner
        TypedVaultLpOracleAmmFixture.sampleDbAmm c' lossDelta ∧
      Core.dispatch ACC_MEM_LO TypedVaultLpOracleAmmFixture.ammS0 = .ok () post ∧
      c' = commitTx TypedVaultLpOracleAmmFixture.sampleDbAmm
        TypedVaultLpOracleAmmFixture.ammMetas TypedVaultLpOracleAmmFixture.ammSigners post ∧
      LegitimateTradingLoss TypedVaultLpWitnessFixture.sampleVaultLpConfig
        TypedVaultLpOracleAmmFixture.sampleDbAmm c' := by
  obtain ⟨post, hRun, _⟩ := TypedVaultLpOracleAmmStep3.amm_core_run_ok
  let cfg := TypedVaultLpWitnessFixture.sampleVaultLpConfig
  let c0 := TypedVaultLpOracleAmmFixture.sampleDbAmm
  let metas := TypedVaultLpOracleAmmFixture.ammMetas
  let sg := TypedVaultLpOracleAmmFixture.ammSigners
  let ix := TypedVaultLpOracleAmmFixture.ammIx
  let b : TxSlotBundle c0 metas sg ix cfg.w.progId 6 :=
    { hB := TypedVaultLpOracleAmmFixture.amm_bounds, hLen := by decide, nonDup := fun _ => true,
      hNonDup := fun i _ => by
        have hMem := List.getElem_mem (l := txAccSpecs c0 metas sg) (n := i.val)
          (by rw [txAccSpecs_length]
              exact Nat.lt_of_lt_of_le i.isLt (by decide))
        simpa using List.all_eq_true.mp TypedVaultLpOracleAmmFixture.amm_nonDup_all _ hMem }
  have hVRO : metas.all (fun m => !m.isWritable || m.key != cfg.vaultKey) = true := by decide
  have hRRO : metas.all (fun m => !m.isWritable ||
      m.key != TypedVaultLpWitnessFixture.sampleOtherRecKey) = true := by decide
  have hStep : CompiledVaultLiveQueueStep cfg TypedVaultLpWitnessFixture.sampleOtherRecKey
      TypedVaultLpWitnessFixture.sampleOtherLpOwner c0 (commitTx c0 metas sg post)
      (vaultCapNav c0 cfg.lpPflKey - vaultCapNav (commitTx c0 metas sg post) cfg.lpPflKey) :=
    .coreOracleAmmFill metas sg ix post (by decide) TypedVaultLpOracleAmmFixture.amm_bounds b
      rfl rfl
      (fun va hva => by
        cases Option.some.inj (hva.symm.trans TypedVaultLpOracleAmmFixture.amm_vault_lk)
        decide +kernel)
      (by decide +kernel) hRun
      (fun m hm hw => by
        have h1 := List.all_eq_true.mp hVRO m hm
        rw [hw] at h1
        change m.key ≠ cfg.vaultKey
        simpa using h1)
      (fun m hm hw => by
        have h1 := List.all_eq_true.mp hRRO m hm
        rw [hw] at h1
        change m.key ≠ TypedVaultLpWitnessFixture.sampleOtherRecKey
        simpa using h1)
  have hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c0 cfg.lpPflKey :=
    ⟨TypedVaultLpOracleAmmFixture.ammLpPflAcct, TypedVaultLpOracleAmmFixture.amm_pfl_lk,
      ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  have hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c0 := by
    have hTot : vaultTotalShares c0 cfg.vaultKey = 1000000 := by
      change (byteArrayReadU64 (TypedVaultLpOracleAmmFixture.sampleDbAmm.acctOrEmpty
        TypedVaultLpWitnessFixture.sampleVaultKey).data PvOff.totalShares.toNat).toNat = 1000000
      unfold Chain.acctOrEmpty
      rw [TypedVaultLpOracleAmmFixture.amm_vault_lk]
      decide +kernel
    exact ⟨⟨TypedVaultLpWitnessFixture.sampleVaultAcct, TypedVaultLpOracleAmmFixture.amm_vault_lk,
      rfl, by decide +kernel, by decide +kernel⟩, hTot.symm ▸ by decide⟩
  have hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey
      TypedVaultLpWitnessFixture.sampleOtherRecKey TypedVaultLpWitnessFixture.sampleOtherLpOwner c0 :=
    ⟨⟨TypedVaultLpWitnessFixture.sampleOtherRecAcct, TypedVaultLpOracleAmmFixture.amm_otherRec_lk,
      rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      ⟨TypedVaultLpWitnessFixture.sampleOtherRecAcct, TypedVaultLpOracleAmmFixture.amm_otherRec_lk,
        by decide +kernel, by decide +kernel⟩⟩
  obtain ⟨⟨postPfl, hP', _, hDelta⟩, _, _⟩ :=
    TypedVaultLpStepProof3.step_coreOracleAmmFill_ni (by decide)
      TypedVaultLpOracleAmmFixture.amm_bounds b rfl rfl
      (fun va hva => by
        cases Option.some.inj (hva.symm.trans TypedVaultLpOracleAmmFixture.amm_vault_lk)
        decide +kernel)
      (by decide +kernel) hRun
      (fun m hm hw => by
        have h1 := List.all_eq_true.mp hVRO m hm
        rw [hw] at h1
        change m.key ≠ cfg.vaultKey
        simpa using h1)
      (fun m hm hw => by
        have h1 := List.all_eq_true.mp hRRO m hm
        rw [hw] at h1
        change m.key ≠ TypedVaultLpWitnessFixture.sampleOtherRecKey
        simpa using h1)
      hOpen TypedVaultLpOracleAmmFixture.amm_pfl_lk hLive hRec
      TypedVaultLpOracleAmmFixture.amm_otherRec_lk
  have hv := serializeTxWithCpi_valid_input_of_bounds c0 metas sg ix cfg.w.progId
    (TypedVaultLpOracleAmmHandler.oracleAmmCpiHandler cfg.allowedMatcherProg c0.slot c0.unixTimestamp)
    TypedVaultLpOracleAmmFixture.amm_bounds
  have hOp : (serializeTxWithCpi c0 metas sg ix cfg.w.progId
      (TypedVaultLpOracleAmmHandler.oracleAmmCpiHandler cfg.allowedMatcherProg c0.slot c0.unixTimestamp)).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c0 metas sg) + 8) = IxOp.tradeWithMatcher := by
    have hRd := ChainLiveness.serializeTx_ix_readU8 c0 metas sg ix cfg.w.progId
      TypedVaultLpOracleAmmFixture.amm_bounds 0 (by decide)
    have hMem := serializeTxWithCpi_mem c0 metas sg ix cfg.w.progId
      (TypedVaultLpOracleAmmHandler.oracleAmmCpiHandler cfg.allowedMatcherProg c0.slot c0.unixTimestamp)
    have hByte : byteArrayRead ix 0 = IxOp.tradeWithMatcher := by decide
    simpa only [SvmState.readU8, hMem, show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hByte] using hRd
  have hCoreDisp : Core.dispatch ACC_MEM_LO TypedVaultLpOracleAmmFixture.ammS0 = .ok () post :=
    core_dispatch_op23_of_handle hv.parseIxOnly_valid (by decide) hOp hRun
  exact ⟨commitTx c0 metas sg post, post, _, hStep, hCoreDisp, rfl,
    Or.inl ⟨TypedVaultLpOracleAmmFixture.ammLpPflAcct, postPfl,
      TypedVaultLpOracleAmmFixture.amm_pfl_lk, hP', hDelta⟩⟩

#print axioms compiled_vault_live_amm_trade_witness

end Percolator.Verify.TypedVaultQueueLiveAmmWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueLiveAmmWitness."
