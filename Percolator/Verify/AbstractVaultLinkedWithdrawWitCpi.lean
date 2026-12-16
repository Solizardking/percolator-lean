import Percolator.Verify.AbstractVaultLinkedWithdrawFixture
import LeanSVM.Verify.Hygiene

/-!
Linked CPI step of the `PercolatorVault` Op 3 witness (Issue #176).

The syscall state `sPreW` of `AbstractVaultLinkedWithdrawFixture` invokes Core Op 7 `WithdrawCollateral` for
500 units with the vault-authority PDA as signer. `cpiW_bundle` is the kit's `CpiStepBundle` for it under the
clock-carrying callee `coreDispatchClock cw`: the caller guards and marshal agree with the piece-backed callee
state `csW`, the compiled Core handler and its nested PDA-signed SPL transfer succeed on it (`coreW_ok`), and
Agave's committed-writeback guards hold.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawWitCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.PercolatorVault LeanSVM.CPI
open Percolator.Verify.AbstractCpiWitnessKit
open Percolator.Verify.AbstractVaultDepositPre (vaultPieces recPieces tokPieces mintPieces vaultKey recKey depositorKey
  tokenKey dexKey pflKey mintKey percKey vaultProgId)
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractVaultLinkedWithdrawFixture

def wBuf : Ptr := 12884900560
def wInfos : Ptr := 12884900840
def wSeeds : Ptr := 12884901752
theorem sPreW_ok : stageW percW dexW pflW authW destW mintW dvW tokProgW IxOp.withdrawCollateral 500
    vaultW.keyPtr 0 sT = .ok (wBuf, wInfos, wSeeds) sPreW :=
  of_stepOkVal (r := (wBuf, wInfos, wSeeds)) (by decide +kernel)
theorem sPreW_alloc : sPreW.txDataAllocated = 0 := by decide +kernel
theorem sPreW_handler :
    sPreW.cpiHandler = calleeLinkedProgramCpiHandler percKey (coreDispatchClock cw) defaultCpiHandler := by
  cpi_kernel_rfl

def recPost : List BufPiece :=
  [.u32 MAGIC_PVREC, .zeros 4, .pub vaultKey, .pub depositorKey, .word 1500, .word 100,
   .zeros 16, .word 100, .zeros 16, .word 1000, .word 100000, .word 150]
def postPreDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  (vaultPieces 1500 2000, 304, specs[0]) :: (recPost, 152, specs[1]) :: dpairs.drop 2
def cIx : ByteArray := ByteArray.mk #[IxOp.withdrawCollateral] ++ wWord 500
def cSpecs : List SerializedAccSpec :=
  [mkS dexKey percKey false true 136, mkS pflKey percKey false true 976, mkS authKey systemProgId true false 0,
   mkS tokenKey splTokenProgId false true 165, mkS mintKey splTokenProgId false false 82,
   mkS dvKey splTokenProgId false true 165, mkS splTokenProgId systemProgId false false 0]
def cDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(dexP 2000 2000, 136, cSpecs[0]), (pflP 2000, 976, cSpecs[1]), ([], 0, cSpecs[2]),
   (tokPieces depositorKey 0, 165, cSpecs[3]), (mintPieces, 82, cSpecs[4]), (tokPieces dvKey 2000, 165, cSpecs[5]),
   ([], 0, cSpecs[6])]
def cPostDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(dexP 1500 1500, 136, cSpecs[0]), (pflP 1500, 976, cSpecs[1]), ([], 0, cSpecs[2]),
   (tokPieces depositorKey 500, 165, cSpecs[3]), (mintPieces, 82, cSpecs[4]), (tokPieces dvKey 1500, 165, cSpecs[5]),
   ([], 0, cSpecs[6])]
def csW : SvmState := calleeFast percKey cSpecs cDpairs cIx defaultCpiHandler 0
def cuW : SvmState := stepPost (coreDispatchClock cw ACC_MEM_LO csW)
theorem coreW_ok : coreDispatchClock cw ACC_MEM_LO csW = .ok () cuW := of_stepOkVal (r := ()) (by decide +kernel)
theorem coreW_diff :
    cpiDirectDiffValid (cuW.cpiBaselineMem.getD csW.mem) cuW.mem (pubkeyToBytes percKey)
      (cpiBaselineSlotsOf cSpecs) = true := by
  decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawWitCpi."
end Percolator.Verify.AbstractVaultLinkedWithdrawWitCpi
