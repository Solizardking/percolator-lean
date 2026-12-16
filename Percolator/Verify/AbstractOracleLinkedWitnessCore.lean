import Percolator.Verify.AbstractOracleLinkedWitnessPre
import LeanSVM.Verify.Hygiene

/-!
Core callee run of the oracle crank fixture (Issue #176).

`cs` is the marshaled Core entry state of the 2-account `UpdateOracle` CPI (market writable, authority PDA
signer, 18-byte instruction `[4, 1000500, 0, 0]`), and `u` is the closed post-state of the clock-carrying
dispatcher `coreDispatchClock c0` on it: the kernel runs the compiled `Core.dispatch` at slot 100.
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractOracleLinkedWitnessCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.Core
open Percolator.Verify.AbstractCpiWitnessKit Percolator.Verify.AbstractLinkedCoreClock
open Percolator.Verify.AbstractOracleLinkedWitnessPre

def ixCore : ByteArray :=
  ByteArray.mk #[IxOp.updateOracle] ++ wWord 1000500 ++ ByteArray.mk #[0] ++ wWord 0
def cSpecs : List SerializedAccSpec :=
  [mkS mktKey coreKey false true 464, mkS pdaKey systemProgId true false 0]
def cDpairs : List (List BufPiece × Nat × SerializedAccSpec) := [(mktPre, 464, cSpecs[0]), ([], 0, cSpecs[1])]
/-- The market after the crank: mark 1.000500 at slot 100, both K indices moved by the 500-unit step. -/
def mktPost : List BufPiece :=
  mktPieces 1000500 100 (Percolator.K_ZERO + 500 * K_SCALE) (Percolator.K_ZERO - 500 * K_SCALE) PREM_ZERO
def cPostDpairs : List (List BufPiece × Nat × SerializedAccSpec) := [(mktPost, 464, cSpecs[0]), ([], 0, cSpecs[1])]
/-- Marshaled Core entry state and its post-state, as closed terms. -/
def cs : SvmState := calleeFast coreKey cSpecs cDpairs ixCore defaultCpiHandler 0
def u : SvmState := stepPost (coreDispatchClock c0 ACC_MEM_LO cs)
theorem core_ok : coreDispatchClock c0 ACC_MEM_LO cs = .ok () u := of_stepOkVal (by decide +kernel)
theorem core_diff : cpiDirectDiffValid (u.cpiBaselineMem.getD cs.mem) u.mem (pubkeyToBytes coreKey)
    (cpiBaselineSlotsOf cSpecs) = true := by decide +kernel
theorem core_regions : regionsOk u.mem (slotRegions cSpecs cPostDpairs) = true := by decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedWitnessCore."
end Percolator.Verify.AbstractOracleLinkedWitnessCore
