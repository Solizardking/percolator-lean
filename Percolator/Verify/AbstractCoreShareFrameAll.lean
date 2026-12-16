/-
  Percolator.Verify.AbstractCoreShareFrameAll
  Every compiled Core step preserves the companion share projection (Issue #176).

  `compiledCore21_sharesFrame` assembles the per-opcode derived frames of `AbstractCoreShareFrameVault`
  (Ops 6, 7, 8, 9, 21, 24, 25), `AbstractCoreShareFrameSimple` (Ops 0, 1, 2, 3, 14, 16, 22),
  `AbstractCoreShareFrameMaint` (Ops 13, 15) and `AbstractCoreShareFrameTrade` (Ops 10, 11, 12, 17, 23) over
  all 21 constructors of `CompiledCore21Step`. Its premises are static: Core and the token programs are not
  tracked (`CoreSep`), and no tracked program succeeds as a matcher callee (`MatcherPreservesModule`). No
  per-step share-frame premise is used.
-/
import Percolator.Verify.AbstractCore21TierA
import Percolator.Verify.AbstractCoreShareFrameVault
import Percolator.Verify.AbstractCoreShareFrameMaint
import Percolator.Verify.AbstractCoreShareFrameTrade
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreShareFrameAll

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCompShares
open Percolator.Verify.TypedCoreMatcherHelpers Percolator.Verify.AbstractCore21TierA
open Percolator.Verify.AbstractCoreShareFrame Percolator.Verify.AbstractCoreShareFrameVault
open Percolator.Verify.AbstractCoreShareFrameSimple Percolator.Verify.AbstractCoreShareFrameMaint
open Percolator.Verify.AbstractCoreShareFrameTrade

/-- **Derived share frame of every compiled Core step** (all 21 opcodes). -/
theorem compiledCore21_sharesFrame {coreId dexKey : Pubkey} {hCpi : VerifyCpiHandler} {track : List Pubkey}
    {c c' : AccountDb} {w : AbstractWorld} (hSep : CoreSep coreId track)
    (hMod : ∀ q ∈ track, MatcherPreservesModule q hCpi) (hR : AbsRel coreId c w)
    (hStep : CompiledCore21Step coreId dexKey hCpi c c') : sharesOf track c' = sharesOf track c := by
  cases hStep with
  | core14 h14 _ =>
    cases h14 with
    | core9 h9 =>
      cases h9 with
      | core hc =>
        cases hc with
        | op6 hV hB hPol hNe22 hRun =>
          exact vaultOps_sharesFrame .depositCollateral (by simp) hSep hR (lift_single_vault_spl hR hV) hB hPol
            hNe22 hRun
        | op7 hV hB hPol hNe22 hRun =>
          exact vaultOps_sharesFrame .withdrawCollateral (by simp) hSep hR (lift_single_vault_spl hR hV) hB hPol
            hNe22 hRun
        | op16 hB hRun => exact resolveMarket_sharesFrame hSep.1 hB hRun
        | op17 hB hRun => exact claimResolved_sharesFrame hSep hR hB hRun
      | pool hp =>
        cases hp with
        | op8 hV hB hPol hNe22 hRun =>
          exact vaultOps_sharesFrame .depositInsurance (by simp) hSep hR (lift_single_vault_spl hR hV) hB hPol
            hNe22 hRun
        | op9 hV hB hPol hNe22 hRun =>
          exact vaultOps_sharesFrame .withdrawInsurance (by simp) hSep hR (lift_single_vault_spl hR hV) hB hPol
            hNe22 hRun
        | op24 hV hB hPol hNe22 hRun =>
          exact vaultOps_sharesFrame .depositBuffer (by simp) hSep hR (lift_single_vault_spl hR hV) hB hPol
            hNe22 hRun
        | op25 hV hB hPol hNe22 hRun =>
          exact vaultOps_sharesFrame .withdrawBuffer (by simp) hSep hR (lift_single_vault_spl hR hV) hB hPol
            hNe22 hRun
        | op14 hB hRun => exact startWindDown_sharesFrame hSep.1 hB hRun
    | admin ha =>
      cases ha with
      | op0 hB hRun => exact initDex_sharesFrame hSep hB hRun
      | op1 hB hRun => exact createMarket_sharesFrame hSep.1 hB hRun
      | op2 hB hRun => exact initPortfolio_sharesFrame hSep.1 hB hRun
      | op3 hB hRun => exact updateOracle_sharesFrame hSep.1 hB hRun
      | op21 hV hB hPol hNe22 hRun =>
        exact vaultOps_sharesFrame .claimReward (by simp) hSep hR (lift_single_vault_spl hR hV) hB hPol hNe22 hRun
  | maint hm =>
    cases hm with
    | op22 hB hRun => exact setPortfolioMatcher_sharesFrame hSep.1 hB hRun
    | op15 hB hRun => exact closeAccount_sharesFrame hSep.1 hB hRun
    | op13 hB hRun => exact clearDeadLeg_sharesFrame hSep.1 hB hRun
  | trade ht _ =>
    cases ht with
    | op10 hB hRun => exact refreshLeg_sharesFrame hSep hR hB hRun
    | op11 hB hRun => exact trade_sharesFrame hSep hR hB hRun
    | op12 hV hB hPol hRun => exact liquidate_sharesFrame hSep hR (lift_single_vault_spl hR hV) hB hPol hRun
    | op23 hB hPol hRun => exact tradeWithMatcher_sharesFrame hSep hMod hR hB hPol hRun

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreShareFrameAll."
end Percolator.Verify.AbstractCoreShareFrameAll
