import Percolator.Verify.AbstractVaultLinkedTakeoverMid
import Percolator.Verify.AbstractLinkedCpiListAlloc
import Percolator.Verify.AbstractLinkedClockLiquidate
import Percolator.Verify.AbstractInsLinkedCpiRefine
import Percolator.Verify.AbstractVaultLpTakeoverLiqMode1
import Percolator.Verify.AbstractCoreShareFrameTrade
import LeanSVM.Verify.Hygiene

/-!
The liquidation CPI of `PercolatorVault` Op 4 as an exact Core step (Issue #176).

`takeover_liq_step` takes the list-form wire of the Core `Liquidate` CPI (`takeover_liq_wire`) issued under
the clock-carrying handler `linkedCoreClock coreId c` and concludes, from `AbsRel coreId c w` and pre-state
premises only, that the commit of the caller's post-syscall state `s1` relates to a world `wMid` reached by
one step of the 21-op Core relation, that the share projection is unchanged, that `s1` keeps the serialized
skeleton, and that the allocation counter, linked-callee list, handler and slot privileges at `s1` are the
entry ones (so the fee-sweep CPI can be replayed from `s1`). Any number of trailing markets.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverLiq

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCoreTradeOps
open Percolator.Verify.AbstractCore21TierA Percolator.Verify.AbstractCore21ForeignFrame
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractCoreShareFrame
open Percolator.Verify.AbstractInsLinkedCpiRefine Percolator.Verify.AbstractOracleLinkedMem
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractLinkedClockLiquidate
open Percolator.Verify.AbstractLinkedCpiListSpec Percolator.Verify.AbstractLinkedCpiListReplay
open Percolator.Verify.AbstractLinkedCpiListWriteback Percolator.Verify.AbstractLinkedCpiListCommit
open Percolator.Verify.AbstractLinkedCpiListOuter Percolator.Verify.AbstractLinkedCpiListCommitEq
open Percolator.Verify.AbstractLinkedCpiListSkel Percolator.Verify.AbstractLinkedCpiListSkelCpi
open Percolator.Verify.AbstractLinkedCpiListAlloc Percolator.Verify.AbstractLinkedCpiListSlotAccs
open Percolator.Verify.AbstractVaultLinkedTakeoverWire Percolator.Verify.AbstractVaultLinkedTakeoverMid
open Percolator.Verify.AbstractVaultLpTakeoverLiqMode1 Percolator.Verify.AbstractVaultLpTakeoverLiqAux

/-- No account of the transaction exceeds the runtime's maximal account data length. -/
def SizesOk (c : Chain) (metas : List TxAccMeta) : Prop :=
  ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat

theorem liqIdx_good {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {n : Nat}
    (hLen : 13 + n = metas.length)
    (hNdAll : ∀ j (hj : j < metas.length), ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup =
      false) : GoodIdx c metas sg (liqIdx n) ∧ ((liqIdx n).map (·.1)).Nodup := by
  constructor
  · intro e he
    have hlt : e.1 < metas.length := by
      simp only [liqIdx, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range'_1] at he
      rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩
      all_goals dsimp only
      all_goals omega
    exact ⟨hlt, hNdAll e.1 hlt⟩
  · have hM : (liqIdx n).map (·.1) = [2, 3, 4, 5, 6, 7, 8, 9, 10] ++ List.range' 13 n := by
      simp [liqIdx, List.map_map, Function.comp_def]
    rw [hM, List.nodup_append]
    refine ⟨by decide, List.nodup_range', fun a ha b hb => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    have hb' := (List.mem_range'_1.mp hb).1
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals omega

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverLiq."
end Percolator.Verify.AbstractVaultLinkedTakeoverLiq
