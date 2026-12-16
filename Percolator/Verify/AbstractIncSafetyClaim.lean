import Percolator.Verify.AbstractIncSafetySteps
import Percolator.Verify.AbstractIncClaimExists

/-!
# Concrete `ClaimEpoch` (Op 3) Execution via `AbstractIncClaimExists`

Bridges `witnessChain4` to `AbstractIncClaimExists.inc_dispatch_claimEpoch_exists` over authentic
`defaultCpiHandler` SPL Token v1 `MintTo` CPI, producing the final post-claim chain `c5`,
`CompiledIncTrace witnessIncCfg witnessIncChain0 c5`, and exact `epochMintCap`, `totalMinted`,
`epoch`, and `splMintSupply` readbacks (`500`).
-/

namespace Percolator.Verify.AbstractIncSafetyClaim

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDispatchStep
open Percolator.Verify.TypedIncWitnessFixture
open Percolator.Verify.AbstractIncSafetyData Percolator.Verify.AbstractIncSafetySteps
open Percolator.Verify.AbstractIncClaimLayout Percolator.Verify.AbstractIncClaimExists

/-- `IncPoolCfg` view of `witnessIncCfg` for epoch `0` on `witnessIncTarget` / `witnessIncPool0`. -/
def witnessPoolCfg : IncPoolCfg where
  incProg := witnessIncProg
  cfgKey := witnessIncCfgKey
  targetKey := witnessIncTarget
  poolKey := witnessIncPool0
  mintKey := witnessIncMint
  incAuthKey := witnessIncAuth
  epoch := 0
  bump := 255

theorem witnessPoolCfg_wf : witnessPoolCfg.WellFormed :=
  ⟨by decide, by decide, witnessIncCfg_wf.canonicalPda, ⟨255, witnessIncPool0_pda⟩⟩

private theorem w4_cfgLive : AbstractIncClaimLayout.IncCfgLive witnessPoolCfg witnessChain4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem w4_poolLive : AbstractIncClaimLayout.IncPoolLive witnessPoolCfg witnessChain4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem w4_chkLive :
    AbstractIncClaimLayout.IncChkLive witnessPoolCfg witnessIncChk witnessIncOwner witnessChain4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem w4_mintLive : AbstractIncClaimLayout.IncMintLive witnessPoolCfg witnessChain4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

private theorem w4_destLive :
    AbstractIncClaimLayout.IncDestTokenLive witnessPoolCfg witnessIncDestTok witnessChain4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem w4_dist :
    ClaimKeysDistinct witnessPoolCfg witnessIncChk witnessIncOwner witnessIncDestTok := by
  unfold ClaimKeysDistinct
  decide

private theorem w4_sz : ClaimSizeBounds witnessPoolCfg witnessIncOwner witnessChain4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Concrete `ClaimEpoch` Step (`witnessChain4 → cFinal`)**:
    Executes compiled `IncentivesModule.dispatch` Op 3 with authentic `defaultCpiHandler` `MintTo`
    CPI, producing `CompiledIncTrace` from `witnessIncChain0` and exact `500` readbacks. -/
theorem step5_claimEpoch :
    ∃ cFinal : Chain,
      CompiledIncTrace witnessIncCfg witnessIncChain0 cFinal ∧
      IncCfgLive witnessIncCfg cFinal ∧
      IncPoolsSafe witnessIncCfg cFinal ∧
      IncPoolLive witnessIncCfg witnessIncPool0 cFinal ∧
      (incPoolRecord cFinal witnessIncPool0).epochMintCap = 500 ∧
      (incPoolRecord cFinal witnessIncPool0).totalMinted = 500 ∧
      (incPoolRecord cFinal witnessIncPool0).epoch = 0 ∧
      (TypedIncSafetyDefs.splMintSupply cFinal witnessIncCfg.mintKey).toNat = 500 := by
  obtain ⟨sPost, _, hDisp, _, hPayNat, _, hPool, hSup, _, _, _⟩ :=
    inc_dispatch_claimEpoch_exists witnessPoolCfg_wf w4_cfgLive w4_poolLive w4_chkLive w4_mintLive
      w4_destLive w4_dist w4_sz (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  let metas := claimMetas witnessPoolCfg witnessIncChk witnessIncOwner witnessIncDestTok
  let cFinal := commitTx witnessChain4 metas [witnessIncOwner] sPost
  have hB : AgaveTxBounds witnessChain4 metas [witnessIncOwner] claimIx :=
    claimBounds w4_cfgLive w4_poolLive w4_chkLive w4_mintLive w4_destLive w4_sz
  have hNotSig : witnessIncCfg.incAuthKey ∉ ([witnessIncOwner] : List Pubkey) := by decide
  have hStep : CompiledIncStep witnessIncCfg witnessChain4 cFinal :=
    CompiledIncStep.incDispatch hB hNotSig (fun _ hNe => absurd rfl hNe) hDisp
  have hTr : CompiledIncTrace witnessIncCfg witnessIncChain0 cFinal :=
    CompiledIncTrace.step witnessInc_trace_c4 hStep
  obtain ⟨hCL4, hPS4, -⟩ := compiled_inc_trace_mint_cap_and_supply witnessIncCfg_wf witnessInc_trace_c4
  obtain ⟨hCL, hPS, hFrozen, -⟩ := step_preserves_state witnessIncCfg_wf hCL4 hPS4 hStep
  have hL4 : IncPoolLive witnessIncCfg witnessIncPool0 witnessChain4 :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hLive : IncPoolLive witnessIncCfg witnessIncPool0 cFinal := (hFrozen witnessIncPool0 hL4).1
  have hPreRec : incPoolRecord witnessChain4 witnessIncPool0 =
      { magic := INC_POOL_MAGIC, cfg := witnessIncCfgKey, epoch := 0, epochMintCap := 500,
        totalScore := 1000, totalMinted := 0, target := witnessIncTarget } := by
    decide +kernel
  have hPay500 : UInt64.ofNat ((chkRecord witnessChain4 witnessIncChk).epochScore.toNat *
      (poolRecord witnessChain4 witnessPoolCfg.poolKey).epochMintCap.toNat /
      (poolRecord witnessChain4 witnessPoolCfg.poolKey).totalScore.toNat) = 500 := by
    decide +kernel
  have hPool' : incPoolRecord cFinal witnessIncPool0 =
      { incPoolRecord witnessChain4 witnessIncPool0 with
        totalMinted := (incPoolRecord witnessChain4 witnessIncPool0).totalMinted + 500 } := by
    rw [hPay500] at hPool
    exact hPool
  have hCap5 : (incPoolRecord cFinal witnessIncPool0).epochMintCap = 500 := by
    rw [hPool', hPreRec]
  have hMnt5 : (incPoolRecord cFinal witnessIncPool0).totalMinted = 500 := by
    rw [hPool', hPreRec]
    decide
  have hEp5 : (incPoolRecord cFinal witnessIncPool0).epoch = 0 := by
    rw [hPool', hPreRec]
  have hSup0 : (AbstractIncClaimLayout.splMintSupply witnessChain4 witnessPoolCfg.mintKey).toNat = 0 := by
    decide +kernel
  have hPayNat500 : (UInt64.ofNat ((chkRecord witnessChain4 witnessIncChk).epochScore.toNat *
      (poolRecord witnessChain4 witnessPoolCfg.poolKey).epochMintCap.toNat /
      (poolRecord witnessChain4 witnessPoolCfg.poolKey).totalScore.toNat)).toNat = 500 := by
    rw [hPay500]
    rfl
  have hSup5 : (TypedIncSafetyDefs.splMintSupply cFinal witnessIncCfg.mintKey).toNat = 500 := by
    change (AbstractIncClaimLayout.splMintSupply cFinal witnessPoolCfg.mintKey).toNat = 500
    rw [hSup, hSup0, hPayNat500]
  exact ⟨cFinal, hTr, hCL, hPS, hLive, hCap5, hMnt5, hEp5, hSup5⟩

end Percolator.Verify.AbstractIncSafetyClaim

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncSafetyClaim."
