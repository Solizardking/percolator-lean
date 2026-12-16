import Percolator.Verify.AbstractAuthenticPoolSetup
import Percolator.Verify.AbstractLinkedCpiTx
import LeanSVM.Verify.Hygiene
/-! # Funded-Boundary Deposit: Compiled Linked Run (`wit_dispatch_ok`, Issue #133)

The 100-unit `InsuranceModule` Op 1 deposit on `witInitState`, instantiated from `AbstractLinkedCpiTx`: the
caller prefix and the Core `DepositInsurance` callee (with its nested SPL `TransferChecked`) are evaluated by the
kernel on piece-backed states, and one `CpiStepBundle` ties them to the linked `sysInvokeSignedC`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractAuthenticPoolRun
open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.WitnessAuto LeanSVM.Verify.AgaveAuto AccountView
open Percolator Percolator.Core Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractCpiWitnessKit Percolator.Verify.AbstractLinkedCpiTx
open Percolator.Verify.AbstractAuthenticPoolSetup

abbrev witA (k : Nat) : AccountView := accPtr ACC_MEM_LO witSpecs k
def witBuf : Ptr := STACK_MEM_HI - 656
def witInfos : Ptr := STACK_MEM_HI - 504

def pDex (vaultBal totIns : UInt64) : List BufPiece :=
  [.u32 MAGIC_DEX, .u8 2, .u8 255, .u8 6, .u8 0, .pub witMintKey, .pub concreteTypedWorld.vaultKey, .word 2,
   .word 0, .word vaultBal, .word 3000, .word totIns, .zeros 16, .word 500]
def pMkt (ins : UInt64) : List BufPiece :=
  [.u32 MAGIC_MARKET, .u8 STATUS_ACTIVE, .u8 0, .u16 5000, .word 1, .pub concreteTypedWorld.dexKey, .zeros 136,
   .word ins, .zeros 176, .pub witInsPool, .word 500, .pub witBufPool, .zeros 24]
def pPool (totShares : UInt64) : List BufPiece :=
  [.u32 MAGIC_INS_POOL, .u8 255, .u8 0, .zeros 10, .word totShares, .pub concreteTypedWorld.progId,
   .pub concreteTypedWorld.dexKey, .pub witMktKey, .pub witMintKey, .zeros 8, .word 1]
def pRec (shares lastDep startSlot minShares : UInt64) : List BufPiece :=
  [.u32 MAGIC_INS_RECPT, .zeros 4, .word shares, .pub witInsPool, .pub witUserKey, .word lastDep, .zeros 16,
   .word startSlot, .zeros 16, .word minShares]
def pTok (owner : Pubkey) (amount : UInt64) : List BufPiece :=
  [.pub witMintKey, .pub owner, .word amount, .zeros 36, .u8 1, .zeros 56]
def pMint : List BufPiece := [.zeros 44, .u8 6, .u8 1, .zeros 36]

private def tailDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [([], 0, witSpecs[2]), (pDex 4000 500, 136, witSpecs[3]), (pMkt 500, 464, witSpecs[4]),
   (pTok witUserKey 1000, 165, witSpecs[5]), (pMint, 82, witSpecs[6]),
   (pTok concreteTypedWorld.vaultKey 4000, 165, witSpecs[7]), ([], 0, witSpecs[8]), ([], 0, witSpecs[9])]
def witDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  (pPool 500, 168, witSpecs[0]) :: (pRec 0 0 0 0, 136, witSpecs[1]) :: tailDpairs
def witPreDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  (pPool 600, 168, witSpecs[0]) :: (pRec 100 10 10 100, 136, witSpecs[1]) :: tailDpairs

/-- Piece-backed entry state of the deposit transaction. -/
def witFast : SvmState := fastSerializeLinkedTx witChain0 witSpecs witDpairs 10 (totalAccsBytes witSpecs) witIx
  witModId concreteTypedWorld.progId Core.dispatch defaultCpiHandler
private theorem wit_pieces : ∀ j : Fin 10,
    (witChain0.acctOrEmpty ((witMetas.zip witSpecs)[j.val]'(Nat.lt_of_lt_of_le j.isLt (by decide))).1.key).data =
      baOfPieces (witDpairs[j.val]'(Nat.lt_of_lt_of_le j.isLt (by decide))).1 ∧
    piecesLen (witDpairs[j.val]'(Nat.lt_of_lt_of_le j.isLt (by decide))).1 =
      (witDpairs[j.val]'(Nat.lt_of_lt_of_le j.isLt (by decide))).2.1 ∧
    ((witMetas.zip witSpecs)[j.val]'(Nat.lt_of_lt_of_le j.isLt (by decide))).2 =
      (witDpairs[j.val]'(Nat.lt_of_lt_of_le j.isLt (by decide))).2.2 := by decide +kernel
theorem wit_fast_eq : witInitState = witFast :=
  serializeLinkedTx_eq_fast witChain0 witMetas [witUserKey] witIx witModId concreteTypedWorld.progId
    Core.dispatch defaultCpiHandler witSpecs witDpairs 10 (totalAccsBytes witSpecs) witSpecs_eq (by decide)
    (fun j _ h2 => wit_pieces ⟨j, h2⟩) (by decide) rfl

/-- Caller state at the linked `sysInvokeSignedC`, as a closed term. -/
def witPre : SvmState := stepPost (depositPre 0 witFast)
theorem wit_pre_ok : depositPre 0 witFast = .ok (witBuf, witInfos, 100, 100, 600, 500) witPre :=
  of_stepOkVal (by decide +kernel)
theorem wit_pre_alloc : witPre.txDataAllocated = 0 := by decide +kernel
theorem wit_pre_handler :
    witPre.cpiHandler = calleeLinkedProgramCpiHandler concreteTypedWorld.progId Core.dispatch defaultCpiHandler := by
  cpi_kernel_rfl
/-- Overlay of `witPre`: the 560-byte CPI scratch buffer as a snapshot, the ten account slots from pieces. -/
def witRegions : List MemRegion := [snapRegion witPre.mem witBuf 560] ++ slotRegions witSpecs witPreDpairs
private theorem wit_slot_regions : regionsOk witPre.mem (slotRegions witSpecs witPreDpairs) = true := by
  decide +kernel
theorem wit_regions : regionsOk witPre.mem witRegions = true :=
  regionsOk_append (regionsOk_snap witPre.mem witBuf 560) wit_slot_regions

def witCoreIx : ByteArray := ByteArray.mk #[IxOp.depositInsurance] ++ WitnessAuto.wWord 100
def witCoreSpecs : List SerializedAccSpec :=
  [witSpecs[3], witSpecs[4], witSpecs[2], witSpecs[5], witSpecs[6], witSpecs[7], witSpecs[8]]
def witCoreDpairs (vaultBal totIns ins src : UInt64) : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(pDex vaultBal totIns, 136, witSpecs[3]), (pMkt ins, 464, witSpecs[4]), ([], 0, witSpecs[2]),
   (pTok witUserKey src, 165, witSpecs[5]), (pMint, 82, witSpecs[6]),
   (pTok concreteTypedWorld.vaultKey vaultBal, 165, witSpecs[7]), ([], 0, witSpecs[8])]
/-- Marshaled Core entry state and its post-state, as closed terms. -/
def witCs : SvmState := calleeFast concreteTypedWorld.progId witCoreSpecs (witCoreDpairs 4000 500 500 1000) witCoreIx
  defaultCpiHandler 0
def witU : SvmState := stepPost (Core.dispatch ACC_MEM_LO witCs)
theorem witCore_ok : Core.dispatch ACC_MEM_LO witCs = .ok () witU := of_stepOkVal (by decide +kernel)
theorem witCore_diff : cpiDirectDiffValid (witU.cpiBaselineMem.getD witCs.mem) witU.mem
    (pubkeyToBytes concreteTypedWorld.progId) (cpiBaselineSlotsOf witCoreSpecs) = true := by decide +kernel
theorem witCore_regions :
    regionsOk witU.mem (slotRegions witCoreSpecs (witCoreDpairs 4100 600 600 900)) = true := by decide +kernel

end Percolator.Verify.AbstractAuthenticPoolRun
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticPoolRun."
