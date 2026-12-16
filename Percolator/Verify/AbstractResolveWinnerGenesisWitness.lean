import Percolator.Verify.AbstractResolveWinnerClaim
import Percolator.Verify.AbstractResolveDebtWitSetup
import Percolator.Verify.AbstractResolveDebtWitnessEndC

/-!
# Zero-Debt Genesis-Level Non-Vacuity Witness for Issue #166

Instantiates `genesis_dispatch_resolveMarket_winner_haircut_le_trace_debt` and
`genesis_resolveMarket_claimTrace_winner_haircut_bound` directly on a real compiled
`Core.dispatch` trace from clean `InitDex` genesis (`wC0`, `CleanGenesis` + `InitDexStep` +
`DebtChainTrace` through `CreateMarket`, `DepositInsurance 2000`, `InitPortfolio` W/L,
`DepositCollateral` 800/720, `tick` to slot 102, Op 14 `StartWindDown`, and Op 16
`ResolveMarket`), proving non-vacuity of the genesis-level theorem hypotheses with
`traceTotalDebt = 0`, `traceUncoveredDebt = 0`, `traceSatDebt = 0`,
`resolvedNum = totalPosPnl`, and `insFronted = 0`.
-/

namespace Percolator.Verify.AbstractResolveWinnerGenesisWitness

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.Verify.ChainLiveness
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractGenesisReachable
open Percolator.Verify.AbstractResolveFrontedDebt Percolator.Verify.AbstractResolveDebtBase
open Percolator.Verify.AbstractResolveDebtSteps Percolator.Verify.AbstractResolveDebtTrace
open Percolator.Verify.AbstractResolveDebtTraceNoSat
open Percolator.Verify.AbstractResolveWinnerHaircut Percolator.Verify.AbstractResolveWinnerClaim
open Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.AbstractResolveDebtWitFix Percolator.Verify.AbstractResolveDebtWitKit
open Percolator.Verify.AbstractResolveDebtWitSetup Percolator.Verify.AbstractResolveDebtWitnessEndC

private abbrev wResMetas : List TxAccMeta := resolveMetas wDex wMkt
private abbrev wResIx : ByteArray := resolveIx

/-- Genesis-level zero-debt non-vacuity witness instantiating BOTH
`genesis_dispatch_resolveMarket_winner_haircut_le_trace_debt` and
`genesis_resolveMarket_claimTrace_winner_haircut_bound` on a real 8-tx compiled `Core.dispatch`
trace from clean `InitDex` genesis (`wC0`) through Op 14 `StartWindDown` and Op 16
`ResolveMarket`, with `traceTotalDebt = 0`, `resolvedNum = totalPosPnl`, and `insFronted = 0`. -/
theorem concrete_genesis_zero_debt_resolve_witness :
    ∃ (c1 c9 : AccountDb) (log : List DebtStepRec) (t : SvmState)
      (b : Lifecycle.ResolveMarketAccs.Bundle c9 wResMetas [] wResIx wPid)
      (m mPost : ChainAcct),
      CleanGenesis wW wC0 wMint wPayer ∧
      InitDexStep wW wC0 [wPayer] wMint wPayer c1 ∧
      DebtChainTrace wW log c1 c9 ∧
      Core.dispatch ACC_MEM_LO (serializeTx c9 wResMetas [] wResIx wPid) = .ok () t ∧
      b.mktKey = wMkt ∧
      c9.accts wMkt = some m ∧
      (commitTx c9 wResMetas [] t).accts wMkt = some mPost ∧
      mktOf mPost = Market.read t b.mktData ∧
      traceTotalDebt log wMkt = 0 ∧
      traceUncoveredDebt log wMkt = 0 ∧
      traceSatDebt log wMkt = 0 ∧
      (Market.read t b.mktData).resolvedNum = (mktOf m).totalPosPnl ∧
      (Market.read t b.mktData).resolvedDen = (mktOf m).totalPosPnl ∧
      (Market.read t b.mktData).status = STATUS_RESOLVED ∧
      (Market.read t b.mktData).insFronted = 0 := by
  obtain ⟨c1, c7, log7, hInit, hTr7, hNo7, hU7, s7⟩ := wSetup_to_c7
  obtain ⟨d7, hd7, hd7O, hd7S, hd7M, -, -, -, -, -, -, -, -, -⟩ := s7.dex
  obtain ⟨m7, hm7, hm7O, hm7S, hm7R⟩ := s7.mkt
  obtain ⟨fW7, hfW7, -, -, -, hfW7L⟩ := s7.pflW
  obtain ⟨fL7, hfL7, -, -, -, hfL7L⟩ := s7.pflL
  have hFlat7 : ∀ pk pA, c7.accts pk = some pA → IsPflAcct wPid pA →
      ∀ j, j < 8 → portfolioLayout.readSlotBytes pA.data j = zeroLeg := fun pk pA ha hp => by
    rcases s7.onlyPfl pk pA ha hp with rfl | rfl
    · rw [hfW7] at ha
      cases ha
      exact hfW7L
    · rw [hfL7] at ha
      cases ha
      exact hfL7L
  let c8 : AccountDb := { c7 with slot := 102 }
  have hT8 := wStep_append hTr7 rfl rfl
    (DebtChainStep.tick (c := c7) (c' := c8) rfl) hNo7 (noSat_of_flat hFlat7) hU7 rfl
  have hB14 : AgaveTxBounds c8 (windDownMetas wMkt) [] windDownIx :=
    wBounds s7.db (by decide) (by decide) (by decide)
  obtain ⟨t14, hDisp14, ⟨m9, hm9, hm9O, hm9S, hm9R⟩, hCl14⟩ :=
    op14_startWindDown_constructive c8 wPid wMkt m7 hm7 hm7O hm7S
      (by
        rw [hm7R]
        decide)
      (by
        rw [hm7R]
        decide)
      (by
        rw [hm7R]
        change (1 : UInt64).toNat + (100 : UInt64).toNat < (102 : UInt64).toNat
        decide) hB14
  let c9 := commitTx c8 (windDownMetas wMkt) [] t14
  have hT9 := wStep_append hT8.1 rfl rfl
    (wLiveStep (o := .startWindDown) hB14 (by decide) (by decide) (by decide) (fun h => by cases h) hDisp14)
    hT8.2.1 (noSat_of_flat hFlat7) hT8.2.2 rfl
  have hDb9 : NonPayerBounded c9 := by
    intro k a hk ha
    by_cases hEq : k = wMkt
    · subst hEq
      rw [hm9] at ha
      cases ha
      rw [hm9S]
      decide
    · exact s7.db k a hk ((hCl14 k hEq).symm.trans ha)
  have hd9 : c9.accts wDex = some d7 := (hCl14 wDex (by decide)).trans hd7
  have hm9Val : Market.readBytes m9.data = { wMktInit with insurance := 2000, status := STATUS_WINDDOWN } := by
    rw [hm9R, hm7R]
  have hB16 : AgaveTxBounds c9 wResMetas [] wResIx :=
    wBounds hDb9 (by decide) (by decide) (by decide)
  obtain ⟨t16, hDisp16, _⟩ :=
    op16_resolveMarket_zero_pool_dispatch c9 wPid wDex wMkt d7 m9 (by decide) hd9 hm9 hd7O hm9O
      hd7S hm9S hd7M (hm9Val ▸ rfl) (hm9Val ▸ rfl) (hm9Val ▸ rfl) (hm9Val ▸ rfl) (hm9Val ▸ rfl)
      (hm9Val ▸ rfl) (hm9Val ▸ rfl) (hm9Val ▸ rfl) (hm9Val ▸ rfl) (hm9Val ▸ rfl) (hm9Val ▸ rfl)
      (hm9Val ▸ rfl) hB16
  have valid := serializeTx_valid_input_of_bounds c9 wResMetas [] wResIx wPid hB16
  have hParse := valid.parseIxOnly_valid
  have hLen : 1 ≤ (UInt64.ofNat wResIx.size).toNat := by decide
  have hOp : (serializeTx c9 wResMetas [] wResIx wPid).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c9 wResMetas []) + 8) = 16 := by
    have hb := ChainLiveness.serializeTx_ix_readU8 c9 wResMetas [] wResIx wPid hB16 0 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hb
    exact hb
  obtain ⟨b, _, m, mPost, _, _, hmB, hmPost, hReadPost, _, hZeroTot, _, hDen, _, _, hSt, hFr0, _, _⟩ :=
    genesis_dispatch_resolveMarket_winner_haircut_le_trace_debt wW wC0_cleanGenesis hInit hT9.1
      hB16 hParse hLen hOp hDisp16
  have hMkKey : b.mktKey = wMkt := rfl
  have hmEq : m = m9 := Option.some.inj ((hMkKey ▸ hmB).symm.trans hm9)
  subst m
  have hSatTot := (genesis_debtChainTrace_establishes_marketDebtHistory wW wC0_cleanGenesis hInit hT9.1).2.2
    hT9.2.1 wMkt
  have hTotZero : traceTotalDebt (log7 ++ [⟨.idle, c7, c8, [], ByteArray.empty⟩] ++
      [⟨.live .startWindDown, c8, c9, windDownMetas wMkt, windDownIx⟩]) wMkt = 0 :=
    hSatTot.2.trans hT9.2.2
  have hClaimBound := genesis_resolveMarket_claimTrace_winner_haircut_bound wW wC0_cleanGenesis hInit hT9.1
    hB16 hParse hLen hOp hDisp16 (ClaimResolvedTrace.refl (commitTx c9 wResMetas [] t16))
  have _ := hClaimBound
  have hResNumEq : (Market.read t16 b.mktData).resolvedNum = (mktOf m9).totalPosPnl :=
    (hZeroTot (by
      rw [hMkKey]
      exact hTotZero)).1
  exact ⟨c1, c9, _, t16, b, m9, mPost, wC0_cleanGenesis, hInit, hT9.1, hDisp16, hMkKey, hm9,
    hMkKey ▸ hmPost, hReadPost, hTotZero, hT9.2.2, hSatTot.1, hResNumEq,
    hDen, hSt, hFr0⟩

end Percolator.Verify.AbstractResolveWinnerGenesisWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveWinnerGenesisWitness."
