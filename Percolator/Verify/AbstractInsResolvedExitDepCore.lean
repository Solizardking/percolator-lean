import Percolator.Verify.AbstractInsResolvedExitFixture
import Percolator.Verify.AbstractCpiWitnessKit
import LeanSVM.Verify.Hygiene
/-! # Concrete Stage 2b: Core Callee Run of `DepositInsurance(1000)` on the Marshaled Fast State (Issue #163)

`Core.dispatch` (including its nested SPL `TransferChecked`) is evaluated by the kernel on the piece-backed
callee state `s2Cs`.  `s2Core_regions` certifies the post-state account slots against their expected pieces. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsResolvedExitDepCore
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.Core
open Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.AbstractInsResolvedExitFixture
open Percolator.Verify.AbstractCpiWitnessKit

def rIxCoreDep : ByteArray := ByteArray.mk #[IxOp.depositInsurance] ++ WitnessAuto.wWord 1000
def s2cSpecs : List SerializedAccSpec :=
  [mkSpec fDexKey fCoreProg false true false 136, mkSpec fMktKey fCoreProg false true false 464,
   mkSpec fOwnerB systemProgId true false false 0, mkSpec fSrcB splTokenProgId false true false 165,
   mkSpec fMintKey splTokenProgId false false false 82, mkSpec fVaultKey splTokenProgId false true false 165,
   mkSpec splTokenProgId systemProgId false false true 0]
def s2cDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rDexPieces 4520 1520 3000, 136, s2cSpecs[0]), (rMkt0Pieces, 464, s2cSpecs[1]), ([], 0, s2cSpecs[2]),
   (rTokPieces fOwnerB 5000, 165, s2cSpecs[3]), (rMintPieces, 82, s2cSpecs[4]),
   (rTokPieces fVaultKey 4520, 165, s2cSpecs[5]), ([], 0, s2cSpecs[6])]
def s2cPostDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rDexPieces 5520 1520 4000, 136, s2cSpecs[0]), (rMkt2Pieces, 464, s2cSpecs[1]), ([], 0, s2cSpecs[2]),
   (rTokPieces fOwnerB 4000, 165, s2cSpecs[3]), (rMintPieces, 82, s2cSpecs[4]),
   (rTokPieces fVaultKey 5520, 165, s2cSpecs[5]), ([], 0, s2cSpecs[6])]
/-- Marshaled Core entry state and its post-state, as closed terms. -/
def s2Cs : SvmState := calleeFast fCoreProg s2cSpecs s2cDpairs rIxCoreDep defaultCpiHandler 0
def s2U : SvmState := stepPost (Core.dispatch ACC_MEM_LO s2Cs)
theorem s2Core_ok : Core.dispatch ACC_MEM_LO s2Cs = .ok () s2U := of_stepOkVal (by decide +kernel)
theorem s2Core_diff : cpiDirectDiffValid (s2U.cpiBaselineMem.getD s2Cs.mem) s2U.mem (pubkeyToBytes fCoreProg)
    (cpiBaselineSlotsOf s2cSpecs) = true := by decide +kernel
theorem s2Core_regions : regionsOk s2U.mem (slotRegions s2cSpecs s2cPostDpairs) = true := by decide +kernel
end Percolator.Verify.AbstractInsResolvedExitDepCore
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsResolvedExitDepCore."
