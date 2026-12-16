import Percolator.Verify.AbstractInsResolvedExitFixture
import Percolator.Verify.AbstractAuthenticModuleDepositStage
import Percolator.Verify.AbstractCpiWitnessKit
import LeanSVM.Verify.Hygiene
/-! # Concrete Stage 2a: Caller Prefix of LP B `Deposit(1000)` up to the Linked Core CPI (Issue #163)

The prefix `s2PreProg` is evaluated by the kernel on the piece-backed `s2Fast`.  Its post-state `s2Pre` is a
closed term, and `s2_regions` certifies the overlay through which every later check reads it. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsResolvedExitDepPre
open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.WitnessAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitBridge
open Percolator.Verify.AbstractInsResolvedExitFixture Percolator.Verify.AbstractCpiWitnessKit
open Percolator.Verify.AbstractAuthenticModuleDepositStage

def s2CpiSetup (percProg : AccountView) (accs7Ptr : Ptr) (amount : UInt64)
    (op : UInt8 := IxOp.depositInsurance) : SolanaM (Ptr × Ptr) := do
  let dex ← loadU64 accs7Ptr 0
  let mkt ← loadU64 accs7Ptr 8
  let owner ← loadU64 accs7Ptr 16
  let srcTok ← loadU64 accs7Ptr 24
  let mint ← loadU64 accs7Ptr 32
  let vaultPda ← loadU64 accs7Ptr 40
  let tokProg ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 560
  storeU8 (buf + 544) 0 op
  storeU64 (buf + 544) 1 amount
  writeMetasList (buf + 40) [(dex, 1, 0), (mkt, 1, 0), (owner, 0, 1), (srcTok, 1, 0),
    (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
  writeInfosList (buf + 152) [dex, mkt, owner, srcTok, mint, vaultPda, tokProg]
  CPI.writeInstruction buf (AccountView.keyPtr percProg) (buf + 40) 7 (buf + 544) 9
  pure (buf, buf + 152)

theorem s2_cpiDep_eq_setup (percProg : AccountView) (accs7Ptr : Ptr) (amount : UInt64) (op : UInt8) :
    cpiDepositInsurance percProg accs7Ptr amount op =
      (s2CpiSetup percProg accs7Ptr amount op >>= fun bi =>
        sysInvokeSignedC bi.1 bi.2 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc) := by
  simp only [cpiDepositInsurance, s2CpiSetup, writeMetasList, writeInfosList, u64_add_assoc,
    UInt64.reduceAdd, bind_assoc, pure_bind]
def s2PreProg : SolanaM (Ptr × Ptr × UInt64 × UInt64 × UInt64 × UInt64) := do
  let r ← depPreInit 0 ACC_MEM_LO
  depInitReceipt r.1.receipt r.1.pool r.1.owner
  let accs7 ← depWrites r.1 r.2.2.1 r.2.2.2.1
  let (buf, infos) ← s2CpiSetup r.1.core accs7 r.2.1 (poolDepositOp 0)
  pure (buf, infos, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)
def s2Specs : List SerializedAccSpec :=
  [mkSpec fInsPool fModProg false true false 168, mkSpec fRecB fModProg false true false 136,
   mkSpec fOwnerB systemProgId true false false 0, mkSpec fDexKey fCoreProg false true false 136,
   mkSpec fMktKey fCoreProg false true false 464, mkSpec fSrcB splTokenProgId false true false 165,
   mkSpec fMintKey splTokenProgId false false false 82, mkSpec fVaultKey splTokenProgId false true false 165,
   mkSpec splTokenProgId systemProgId false false true 0, mkSpec fCoreProg systemProgId false false true 0]
private def s2TailDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [([], 0, mkSpec fOwnerB systemProgId true false false 0),
   (rDexPieces 4520 1520 3000, 136, mkSpec fDexKey fCoreProg false true false 136),
   (rMkt0Pieces, 464, mkSpec fMktKey fCoreProg false true false 464),
   (rTokPieces fOwnerB 5000, 165, mkSpec fSrcB splTokenProgId false true false 165),
   (rMintPieces, 82, mkSpec fMintKey splTokenProgId false false false 82),
   (rTokPieces fVaultKey 4520, 165, mkSpec fVaultKey splTokenProgId false true false 165),
   ([], 0, mkSpec splTokenProgId systemProgId false false true 0),
   ([], 0, mkSpec fCoreProg systemProgId false false true 0)]
def s2Dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  (rPoolPieces 0 1 3000, 168, mkSpec fInsPool fModProg false true false 168) ::
  (rRecB0Pieces, 136, mkSpec fRecB fModProg false true false 136) :: s2TailDpairs
def s2PostPreDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  (rPoolPieces 0 1 4000, 168, mkSpec fInsPool fModProg false true false 168) ::
  (rRecBDepPieces, 136, mkSpec fRecB fModProg false true false 136) :: s2TailDpairs
def s2Fast : SvmState := fastSerializeLinkedTx rChain1 s2Specs s2Dpairs 10 (totalAccsBytes s2Specs) rIxDep
  fModProg fCoreProg Core.dispatch defaultCpiHandler
theorem s2_fast_eq :
    serializeLinkedInsTx rChain1 rMetasDep rSgDep rIxDep fModProg fCoreProg = s2Fast := by
  apply serializeLinkedTx_eq_fast rChain1 rMetasDep rSgDep rIxDep fModProg fCoreProg Core.dispatch
    defaultCpiHandler s2Specs s2Dpairs 10 (totalAccsBytes s2Specs) (by decide +kernel) (by decide) ?_ (by decide) rfl
  intro j _ _
  match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => exact ⟨rfl, rfl, rfl⟩
abbrev s2A (k : Nat) : AccountView := accPtr ACC_MEM_LO s2Specs k
def s2Buf : Ptr := STACK_MEM_HI - 656
def s2Infos : Ptr := STACK_MEM_HI - 504
theorem s2_handleDepositK_eq : handleDepositK 0 ACC_MEM_LO s2Fast = (s2PreProg >>= fun x =>
    sysInvokeSignedC x.1 x.2.1 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc >>= fun _ =>
      log64 EVT_INS_DEPOSIT x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) s2Fast := by
  rw [handleDepositK_eq_stages]
  simp only [s2PreProg, s2_cpiDep_eq_setup, bind_assoc, pure_bind]
/-- Caller state at the linked `sysInvokeSignedC`, as a closed term. -/
def s2Pre : SvmState := stepPost (s2PreProg s2Fast)
theorem s2_pre_ok : s2PreProg s2Fast = .ok (s2Buf, s2Infos, 1000, 1000, 4000, 3000) s2Pre :=
  of_stepOkVal (by decide +kernel)
theorem s2_pre_alloc : s2Pre.txDataAllocated = 0 := by decide +kernel
theorem s2_pre_handler :
    s2Pre.cpiHandler = calleeLinkedProgramCpiHandler fCoreProg Core.dispatch defaultCpiHandler := by
  cpi_kernel_rfl
/-- Overlay of `s2Pre`: the 560-byte CPI scratch buffer as a snapshot, the ten account slots from pieces. -/
def s2Regions : List MemRegion := [snapRegion s2Pre.mem s2Buf 560] ++ slotRegions s2Specs s2PostPreDpairs
private theorem s2_slot_regions : regionsOk s2Pre.mem (slotRegions s2Specs s2PostPreDpairs) = true := by
  decide +kernel
theorem s2_regions : regionsOk s2Pre.mem s2Regions = true :=
  regionsOk_append (regionsOk_snap s2Pre.mem s2Buf 560) s2_slot_regions
end Percolator.Verify.AbstractInsResolvedExitDepPre
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsResolvedExitDepPre."
