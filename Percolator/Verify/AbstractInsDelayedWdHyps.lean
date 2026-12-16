import Percolator.Verify.AbstractInsPostResolveWitnessHyps
import Percolator.Verify.AbstractInsDelayedExitStepBCore
import LeanSVM.Verify.Hygiene
/-! # Delayed-Exit Fixture: LP A Final `Withdraw(400)` Hypotheses (`AbstractInsDelayedWdHyps`, Issues #148, #171)

`lpA_endToEndHyps`: the full `EndToEndPoolHyps 0` of LP A's post-delay withdraw on `fChain3 stSl`
(`stSl ∈ {0, 2900}`).  The serialized transaction is identified with a piece-backed fast state, the five flat
`WdP*` predicates of `AbstractInsPostResolveWitnessHyps` are checked by the kernel on it, and `mk_directHyps` /
`e2e_of_direct` assemble the bundle.  No slot geometry is derived by hand in this leaf. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsDelayedWdHyps
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WitnessAuto
open Percolator Percolator.Core Percolator.InsuranceModule Percolator.Verify.AbstractInsWithdrawExists
open Percolator.Verify.AbstractCoreCpiDischarge Percolator.Verify.AbstractInsDelayedBridge
open Percolator.Verify.AbstractInsDelayedFixture Percolator.Verify.AbstractInsDelayedStepsA
open Percolator.Verify.AbstractInsResolvedExitFixture (fastSerializeLinkedInsTx
  fastSerializeMem_eq_serializeLinkedInsTx)
open Percolator.Verify.AbstractInsDelayedExitStepBCore Percolator.Verify.AbstractInsPostResolveWitnessHyps
local notation "dPtr" => AccountView.dataPtr
theorem fRecAReq_fields {stSl : UInt64} (hSt : stSl = 0 ∨ stSl = 2900) :
    let d := fRecAReqData stSl
    d.size = 136 ∧
    byteArrayReadU32 d InsRecOff.magic.toNat = MAGIC_INS_RECPT ∧
    byteArrayReadPubkey d InsRecOff.pool.toNat = fInsPool ∧
    byteArrayReadPubkey d InsRecOff.owner.toNat = fOwnerA ∧
    byteArrayReadU64 d InsRecOff.shares.toNat = 400 ∧
    byteArrayReadU64 d InsRecOff.pendingWithdrawShares.toNat = 400 ∧
    byteArrayReadU64 d InsRecOff.withdrawUnlockSlot.toNat = 5700 ∧
    byteArrayReadU64 d InsRecOff.exitCapPayout.toNat = 800 := by
  rcases hSt with rfl | rfl
  · decide +kernel
  · decide +kernel
private def aSpecs : List SerializedAccSpec := [mkSpec fInsPool fModProg false true false 168,
  mkSpec fRecA fModProg false true false 136, mkSpec fOwnerA systemProgId true false false 0,
  mkSpec fDexKey fCoreProg false true false 136, mkSpec fMktKey fCoreProg false true false 464,
  mkSpec fDestA splTokenProgId false true false 165, mkSpec fMintKey splTokenProgId false false false 82,
  mkSpec fVaultKey splTokenProgId false true false 165, mkSpec splTokenProgId systemProgId false false false 0,
  mkSpec fCoreProg systemProgId false false false 0]
private def aRecP (stSl : UInt64) : List BufPiece := [.u32 MAGIC_INS_RECPT, .u32 0, .word 400, .pub fInsPool,
  .pub fOwnerA, .word 0, .word 400, .word 5700, .word stSl, .word 2900, .word 800, .word 400]
private def aDp (stSl : UInt64) : List (List BufPiece × Nat × SerializedAccSpec) := [(bPoolP 1900, 168, aSpecs[0]),
  (aRecP stSl, 136, aSpecs[1]), ([], 0, aSpecs[2]), (bDexP 5800 3800, 136, aSpecs[3]), (bMktP 3800, 464, aSpecs[4]),
  (bTokP fOwnerA 100, 165, aSpecs[5]), (bMintP, 82, aSpecs[6]), (bTokP fVaultKey 9800, 165, aSpecs[7]),
  ([], 0, aSpecs[8]), ([], 0, aSpecs[9])]
private def aFast (stSl : UInt64) : SvmState :=
  fastSerializeLinkedInsTx (fChain3 stSl) aSpecs (aDp stSl) 10 (totalAccsBytes aSpecs) fIxW fModProg fCoreProg
private abbrev aV : Nat → Ptr := accPtr ACC_MEM_LO aSpecs
private abbrev aIx : Ptr := afterAccsPtr ACC_MEM_LO aSpecs + 8
/-- The scalar reads of the fast state that the payout and the exported conjuncts depend on. -/
private abbrev AReads (s : SvmState) : Prop :=
  s.readU8 (aIx + 0) = 2 ∧ s.readU8 (dPtr (aV 0) + InsPoolOff.poolKind) = 0 ∧ s.readU64 (aIx + 1) = 400 ∧
  s.readU64 (dPtr (aV 0) + InsPoolOff.withdrawDelaySlots) = 2800 ∧
  s.readU64 (dPtr (aV 1) + InsRecOff.exitCapPayout) = 800 ∧ splBalance s (aV 7) = 9800 ∧
  s.readU64 (dPtr (aV 0) + InsPoolOff.totalShares) = 1900 ∧
  s.readU64 (dPtr (aV 1) + InsRecOff.pendingWithdrawShares) = 400
/-- `lpA_endToEndHyps` at one `stSl`, from the kernel checks on its fast state. -/
private theorem lpA_of_checks {stSl : UInt64} (hB : AgaveTxBounds (fChain3 stSl) fMetasW fSgW fIxW)
    (hSp : txAccSpecs (fChain3 stSl) fMetasW fSgW = aSpecs)
    (hD : (List.finRange 10).all (fun j => ((fChain3 stSl).acctOrEmpty fMetasW[j.val].key).data.data ==
      (baOfPieces ((aDp stSl)[j.val]'j.isLt).1).data) = true)
    (h1 : WdP1 (aFast stSl) aSpecs 3800) (h2a : WdP2a (aFast stSl) aSpecs) (h2b1 : WdP2b1 (aFast stSl) aSpecs 800)
    (h2b2 : WdP2b2 (aFast stSl) aSpecs 800) (hM : WdMProp (aFast stSl) aSpecs) (hR : AReads (aFast stSl)) :
    let sW := serializeLinkedInsTx (fChain3 stSl) fMetasW fSgW fIxW fModProg fCoreProg
    let specs := txAccSpecs (fChain3 stSl) fMetasW fSgW
    let v := accPtr ACC_MEM_LO specs
    let ixS : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
    let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + 9
    EndToEndPoolHyps 0 sW ACC_MEM_LO 10 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
      (v 9) pid ixS 3800 ∧
    sW.readU8 (ixS.ptr + 0) = 2 ∧
    sW.readU8 (AccountView.dataPtr (v 0) + InsPoolOff.poolKind) = 0 ∧
    sW.readU64 (ixS.ptr + 1) = 400 ∧
    sW.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.withdrawDelaySlots) = 2800 ∧
    sW.readU64 (AccountView.dataPtr (v 1) + InsRecOff.exitCapPayout) = 800 ∧
    wdPayNat sW ixS (AccountView.dataPtr (v 0)) (AccountView.dataPtr (v 1)) 3800 = 800 ∧
    splBalance sW (v 7) = 9800 := by
  have hFast : serializeLinkedInsTx (fChain3 stSl) fMetasW fSgW fIxW fModProg fCoreProg = aFast stSl := by
    refine fastSerializeMem_eq_serializeLinkedInsTx _ _ _ _ _ _ aSpecs (aDp stSl) 10 (totalAccsBytes aSpecs) hSp
      rfl ?_ rfl rfl
    intro j _ hj'
    have hBy := congrArg ByteArray.mk (beq_iff_eq.mp (List.all_eq_true.mp hD ⟨j, hj'⟩ (List.mem_finRange _)))
    match j, hj' with | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ | 6,_ | 7,_ | 8,_ | 9,_ => exact ⟨hBy, rfl, rfl⟩
  have hMem : (aFast stSl).mem = (serializeTx (fChain3 stSl) fMetasW fSgW fIxW fModProg).mem := by
    change _ = (serializeLinkedInsTx (fChain3 stSl) fMetasW fSgW fIxW fModProg fCoreProg).mem
    rw [hFast]
  obtain ⟨hOp, hKind, hBurn, hDl, hCap, hVlt, hTot, hPend⟩ := hR
  have hPay : wdPayNat (aFast stSl) ⟨aIx, 9⟩ (dPtr (aV 0)) (dPtr (aV 1)) 3800 = 800 := by
    unfold wdPayNat
    rw [hBurn, hTot, hDl, hCap, hPend]
    decide
  have hDir := mk_directHyps 3800 800 hB rfl rfl hSp hMem (by decide +kernel) h1 h2a h2b1 h2b2 hM hPay rfl
  dsimp only
  rw [hSp, hFast]
  exact ⟨e2e_of_direct hDir (by decide), hOp, hKind, hBurn, hDl, hCap, hPay, hVlt⟩
private theorem a0_sp : txAccSpecs (fChain3 0) fMetasW fSgW = aSpecs := by decide +kernel
private theorem a0_d : (List.finRange 10).all (fun j => ((fChain3 0).acctOrEmpty fMetasW[j.val].key).data.data ==
    (baOfPieces ((aDp 0)[j.val]'j.isLt).1).data) = true := by decide +kernel
private theorem a0_1 : WdP1 (aFast 0) aSpecs 3800 := by decide +kernel
private theorem a0_2a : WdP2a (aFast 0) aSpecs := by decide +kernel
private theorem a0_2b1 : WdP2b1 (aFast 0) aSpecs 800 := by decide +kernel
private theorem a0_2b2 : WdP2b2 (aFast 0) aSpecs 800 := by decide +kernel
private theorem a0_m : WdMProp (aFast 0) aSpecs := ⟨by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
private theorem a0_r : AReads (aFast 0) := by decide +kernel
private theorem a1_sp : txAccSpecs (fChain3 2900) fMetasW fSgW = aSpecs := by decide +kernel
private theorem a1_d : (List.finRange 10).all (fun j => ((fChain3 2900).acctOrEmpty fMetasW[j.val].key).data.data ==
    (baOfPieces ((aDp 2900)[j.val]'j.isLt).1).data) = true := by decide +kernel
private theorem a1_1 : WdP1 (aFast 2900) aSpecs 3800 := by decide +kernel
private theorem a1_2a : WdP2a (aFast 2900) aSpecs := by decide +kernel
private theorem a1_2b1 : WdP2b1 (aFast 2900) aSpecs 800 := by decide +kernel
private theorem a1_2b2 : WdP2b2 (aFast 2900) aSpecs 800 := by decide +kernel
private theorem a1_m : WdMProp (aFast 2900) aSpecs := ⟨by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
private theorem a1_r : AReads (aFast 2900) := by decide +kernel
/-- Full `EndToEndPoolHyps 0` on LP A's post-delay `Withdraw(400)` transaction (`stSl ∈ {0, 2900}`). -/
theorem lpA_endToEndHyps {stSl : UInt64} (hSt : stSl = 0 ∨ stSl = 2900) :
    let sW := serializeLinkedInsTx (fChain3 stSl) fMetasW fSgW fIxW fModProg fCoreProg
    let specs := txAccSpecs (fChain3 stSl) fMetasW fSgW
    let v := accPtr ACC_MEM_LO specs
    let ixS : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
    let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + 9
    EndToEndPoolHyps 0 sW ACC_MEM_LO 10 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
      (v 9) pid ixS 3800 ∧
    sW.readU8 (ixS.ptr + 0) = 2 ∧
    sW.readU8 (AccountView.dataPtr (v 0) + InsPoolOff.poolKind) = 0 ∧
    sW.readU64 (ixS.ptr + 1) = 400 ∧
    sW.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.withdrawDelaySlots) = 2800 ∧
    sW.readU64 (AccountView.dataPtr (v 1) + InsRecOff.exitCapPayout) = 800 ∧
    wdPayNat sW ixS (AccountView.dataPtr (v 0)) (AccountView.dataPtr (v 1)) 3800 = 800 ∧
    splBalance sW (v 7) = 9800 := by
  rcases hSt with rfl | rfl
  · exact lpA_of_checks boundsW0 a0_sp a0_d a0_1 a0_2a a0_2b1 a0_2b2 a0_m a0_r
  · exact lpA_of_checks boundsW2900 a1_sp a1_d a1_1 a1_2a a1_2b1 a1_2b2 a1_m a1_r
end Percolator.Verify.AbstractInsDelayedWdHyps
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsDelayedWdHyps."
