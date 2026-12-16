import Percolator.Verify.PureTradeCore
import Percolator.Verify.TypedCertifiedIndex
import Percolator.Verify.TypedCertifiedElfNonVacuity
import Percolator.Verify.AbstractSimpleSpecs
import Percolator.Verify.AbstractCompanionSuite
import Percolator.Verify.PromiseCoreWorld
import Percolator.Verify.PromiseCoreConservation
import Percolator.Verify.PromiseCoreCustodyNi
import Percolator.Verify.PromiseCoreFlatExit
import Percolator.Verify.PromiseCoreOutageWindDown
import Percolator.Verify.PromiseCoreLiqAndAdl
import Percolator.Verify.PromiseCoreMultiDex
import Percolator.Verify.PromiseCoreCompiledBridge
import Percolator.Verify.PromiseLpExitGame
import Percolator.Verify.PromiseVaultLp
import Percolator.Verify.PromiseInsuranceLp
import Percolator.Verify.PromiseGovernanceAndIncentives
import Percolator.Verify.PromiseRewardAndOracles
import Percolator.Verify.PromiseCrossProgram6
import Percolator.Verify.PromiseCoreBackwardSafety
import Percolator.Verify.PromiseCoreWindDownCranksFwd
import Percolator.Verify.PromiseCoreWindDownOpsFwd
import Percolator.Verify.PromiseCertifiedForward
import Percolator.Verify.PromiseToken2022Trace
import Percolator.Verify.PromiseLinkedCoreCpi
import Percolator.Verify.PromiseCompBackwardSafety
import Percolator.Verify.PromiseVaultWithdrawStack
import Percolator.Verify.PromiseGovIncRewardFwd
import Percolator.Verify.PromiseGovIncRewardFwdKit
import Percolator.Verify.PromiseCompanionFootprintsA
import Percolator.Verify.PromiseCompanionFootprintsB
import Percolator.Verify.PromiseInsuranceTxSpecs

/-!
# Executive Audit Index — High-Level User Promises (`percolator-lean`)

Single-page entry point for auditing the `< 40K` LOC verification stack. Every user-level
protocol promise is covered by a compact `< 295`-LOC `Promise*.lean` leaf built on top of
the Layer 0 compiled handler/kernel specs and Layer 1 certified-ELF bridges (`TypedCertified*`).

1. **Core Safety & Conservation** (`PromiseCoreWorld`, `PromiseCoreConservation`):
   5-bucket conservation, vault debit restriction, frozen rules and authorities, genesis solvency.
2. **Custody & Non-Interference** (`PromiseCoreCustodyNi`, `PromiseCoreFlatExit`):
   owner-scoped non-interference, owner-signature withdrawal, model flat-cash exit
   including during oracle outage, hostile sibling-market `lockedMm` isolation.
3. **Outage, Liquidation, Multi-DEX & Grounding** (`PromiseCoreOutageWindDown`,
   `PromiseCoreLiqAndAdl`, `PromiseCoreMultiDex`, `PromiseCoreCompiledBridge`):
   permissionless wind-down exit game, K=4 censorship window (`m ≤ 200` bps), compiled
   healthy-position liquidation immunity, waterfall conservation, multi-DEX parallel composition,
   loader freeze preservation, and `AbsRel` compiled-handler summaries.
4. **Vault & Insurance LP Promises** (`PromiseLpExitGame`, `PromiseVaultLp`, `PromiseInsuranceLp`):
   no-dilution share ledgers, 10%/20% hysteresis & dust-burn exit gate, compiled takeover guard,
   over-fronted/wind-down deposit block, delayed-exit request cap, and progress/value exit games.
5. **Companions & 6-Program Composition** (`PromiseGovernanceAndIncentives`,
   `PromiseRewardAndOracles`, `PromiseCrossProgram6`):
   governance lock/vote/unlock, incentives issuance caps, reward conservation & Token-2022 guard,
   oracle/EWMA clamps, matcher/OCO/AMM risk caps, and 6-program Rely-Guarantee global safety.
6. **Certified ELF Bridges** (`TypedCertifiedIndex`, `TypedCertifiedElfNonVacuity`):
   all 12 `--certify` ELF targets (`CheckedArtifact` + `FullCursorReplayCertificate` /
   `FullReplayCertificate`) with zero legacy byte-tower dependencies.
7. **Compiled `#200` / `#176` leaves** (partial: each file header lists what it does not prove):
   backward safety read from one successful run (`PromiseCoreBackwardSafety`, `PromiseCompBackwardSafety`
   with its stack kit `PromiseVaultWithdrawStack`), forward existence of Core Ops 14, 16 (only with
   `totalPosPnl ≠ 0`) and 19 and of the Governance `UnlockVoteCoins` exit (`PromiseCoreWindDownCranksFwd`,
   `PromiseCoreWindDownOpsFwd`, `PromiseGovIncRewardFwd` with `PromiseGovIncRewardFwdKit`), handler-success
   lifts to a certified ELF (`PromiseCertifiedForward`), Token-2022 custody traces relative to
   `Token2022HandlerPres` (`PromiseToken2022Trace`), the linked Core CPI run (`PromiseLinkedCoreCpi`), and the
   `LimitMatcher` write footprint (`PromiseCompanionFootprintsA`, `PromiseCompanionFootprintsB`).
8. **Serialized-transaction Insurance specs, `#201`** (`PromiseInsuranceTxSpecs`): no `accCallerWritable` premise.
-/

set_option autoImplicit false

namespace Percolator.Verify.PromiseMasterIndex

open Percolator.Verify.AbstractRelyGuarantee
open Percolator.Verify.PromiseCoreWorld
open Percolator.Verify.PromiseCoreFlatExit
open Percolator.Verify.PromiseCrossProgram6

/-- Master non-vacuity witness confirming Core outage exit, Vault LP ledger, and
    6-program Rely-Guarantee composition are all simultaneously inhabited. -/
theorem master_promise_layers_inhabited :
    (∃ w w' u m, CoreTrace GenesisCoreWorld w ∧
      (∃ mk, w.markets m = some mk ∧ ¬ w.Fresh mk) ∧
      FullExit u w w' ∧ w'.paidOut u = 100) ∧
    (∃ sₙ, Star (MultiModuleStep (percolator6 7 9 2000)) genesis sₙ ∧
      GlobalSafe 7 9 2000 sₙ ∧ sₙ.coreVault = 205 ∧ sₙ.vNav = 40 ∧
      sₙ.insurance = 75 ∧ sₙ.gEscrow = 10) ∧
    (AbstractWorld.AbstractTrace PromiseVaultLp.VaultStep
      ⟨1_000, 2_000, 0, 0⟩ ⟨1_200, 2_400, 500, 300⟩) :=
  ⟨by
      obtain ⟨w, w', h1, h2, h3, h4⟩ := outage_exit_witness
      exact ⟨w, w', _, _, h1, h2, h3, h4⟩,
    by
      obtain ⟨sₙ, hTr, hSafe, h1, _, h3, _, h5, _, _, _, _, h9, _, _⟩ := percolator6_trace_witness
      exact ⟨sₙ, hTr, hSafe, h1, h3, h5, h9⟩,
    PromiseVaultLp.vault_ledger_witness⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseMasterIndex."

end Percolator.Verify.PromiseMasterIndex
