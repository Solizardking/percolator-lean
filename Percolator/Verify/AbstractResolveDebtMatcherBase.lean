import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtTradeOp
import Percolator.Verify.AbstractMarketSumsLaw
/-!
# Op 23 (`tradeWithMatcher`): step-free helpers of the settle-loop debt proof (Issue #171)

Index arithmetic and the transport of `MktDebtOk` across a trade on a different market (the step-free
helpers of the former `AbstractResolveDebtMatcherBase`).
-/
namespace Percolator.Verify.AbstractResolveDebtMatcherBase
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition AbstractTradeWire3 AbstractMarketSumsT1 AbstractMarketSumsT3
open AbstractMarketSumsT4 TypedChainSums AbstractMarketSumsTransport TxCommitFrame Classical
open AbstractPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtClaim AbstractResolveDebtDust AbstractResolveDebtT2E
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeCoreA AbstractResolveDebtNettedTop
open AbstractResolveDebtTradeOp
/-- `UInt64.ofNat j` of a leg index stays below 8. -/
theorem ofNat_lt8_t4 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact hj

/-- `MktDebtOk` of market `mk` survives a step that only touches legs of a different market. -/
theorem mktDebtOk_of_otherMktEq {mk : Pubkey} {M : Market} {pT pL : Ptr} {ext : List Leg}
    {u : Nat} {s t : SvmState} {mkOther : Pubkey} (hne : mk ≠ mkOther)
    (hT : OtherMktEq mkOther s t pT) (hL : OtherMktEq mkOther s t pL)
    (hOk : MktDebtOk M (svmPflLegs mk s pT ++ svmPflLegs mk s pL ++ ext) u) :
    MktDebtOk M (svmPflLegs mk t pT ++ svmPflLegs mk t pL ++ ext) u := by
  have h1 := hT mk M hne
  have h2 := hL mk M hne
  apply mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ hOk
  · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
    have a := h1.1
    have b := h2.1
    unfold sideRaw PureChainInvariants.sumBy at a b
    rw [a, b]
  · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
    have a := h1.2.1
    have b := h2.2.1
    unfold sideRaw PureChainInvariants.sumBy at a b
    rw [a, b]
  · simp only [unrealLong, sideUnreal_append]
    have a : sideUnreal SIDE_LONG M.kLong.toNat (svmPflLegs mk t pT) =
        sideUnreal SIDE_LONG M.kLong.toNat (svmPflLegs mk s pT) := h1.2.2.1
    have b : sideUnreal SIDE_LONG M.kLong.toNat (svmPflLegs mk t pL) =
        sideUnreal SIDE_LONG M.kLong.toNat (svmPflLegs mk s pL) := h2.2.2.1
    rw [a, b]
  · simp only [unrealShort, sideUnreal_append]
    have a : sideUnreal SIDE_SHORT M.kShort.toNat (svmPflLegs mk t pT) =
        sideUnreal SIDE_SHORT M.kShort.toNat (svmPflLegs mk s pT) := h1.2.2.2.1
    have b : sideUnreal SIDE_SHORT M.kShort.toNat (svmPflLegs mk t pL) =
        sideUnreal SIDE_SHORT M.kShort.toNat (svmPflLegs mk s pL) := h2.2.2.2.1
    rw [a, b]

/-- An element of a list of naturals is at most the sum of the list. -/
theorem list_le_sum_of_mem {xs : List Nat} {x : Nat} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hr
    · omega
    · have := ih hr
      omega

end Percolator.Verify.AbstractResolveDebtMatcherBase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtMatcherBase."
