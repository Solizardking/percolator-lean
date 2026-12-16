import Percolator.Verify.AbstractVaultLinkedTakeoverWitPre
import LeanSVM.Verify.Hygiene

/-!
Callee side of the liquidation CPI of the linked `PercolatorVault` Op 4 witness (Issue #176).

The syscall state `sP1` invokes Core Op 12 `Liquidate` in takeover mode on nine accounts, with the vault
authority PDA as signer. `core1_ok` is the kernel run of the compiled Core dispatcher with the caller's Clock
on the piece-backed callee state `cs1`, ending in `cu1`, and `core1_diff` its direct-diff validity. The
callee post-memory is never overlaid: every declaration that reads it re-runs the callee in the kernel, so
the witness reads only the few words it needs.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverWitCpi1

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractCpiWitnessKit Percolator.Verify.AbstractLinkedCoreClock
open Percolator.Verify.AbstractVaultLinkedTakeoverWitFix

def cIx1 : ByteArray := ByteArray.mk #[IxOp.liquidate, 1] ++ wWord 0
def cSpecs1 : List SerializedAccSpec :=
  [mkS pkDex pkCore false true 136, mkS pkMarket pkCore false true 464, mkS pkVictim pkCore false true 976,
   mkS pkFee splTokenProgId false true 165, mkS pkMint splTokenProgId false false 82,
   mkS pkTv splTokenProgId false true 165, mkS splTokenProgId systemProgId false false 0,
   mkS pkPortfolio pkCore false true 976, mkS pkAuth systemProgId true false 0]
/-- Callee slot contents for DEX, victim, fee account, DEX token vault and vault portfolio pieces. -/
def cDp (dP cP fP tP pP : List BufPiece) : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(dP, 136, cSpecs1[0]), (mktP, 464, cSpecs1[1]), (cP, 976, cSpecs1[2]), (fP, 165, cSpecs1[3]),
   (mintP, 82, cSpecs1[4]), (tP, 165, cSpecs1[5]), ([], 0, cSpecs1[6]), (pP, 976, cSpecs1[7]),
   ([], 0, cSpecs1[8])]
def cDpairs1 : List (List BufPiece × Nat × SerializedAccSpec) :=
  cDp (dexP pkTv 10040000) vicPre (tokP pkAuth 0) (tokP pkTv 10040000) pflPre
def cs1 : SvmState := calleeFast pkCore cSpecs1 cDpairs1 cIx1 defaultCpiHandler 0
def cu1 : SvmState := stepPost (coreDispatchClock c0 ACC_MEM_LO cs1)
theorem core1_ok : coreDispatchClock c0 ACC_MEM_LO cs1 = .ok () cu1 := of_stepOkVal (r := ()) (by decide +kernel)
theorem core1_diff :
    cpiDirectDiffValid (cu1.cpiBaselineMem.getD cs1.mem) cu1.mem (pubkeyToBytes pkCore)
      (cpiBaselineSlotsOf cSpecs1) = true := by
  decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverWitCpi1."
end Percolator.Verify.AbstractVaultLinkedTakeoverWitCpi1
