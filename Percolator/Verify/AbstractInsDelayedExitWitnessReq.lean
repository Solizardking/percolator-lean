import Percolator.Verify.AbstractInsDelayedExitStepBCore
import Percolator.Verify.TypedCancelRequeue
import LeanSVM.Verify.Hygiene
/-! # Concrete Op 4 (`RequestWithdraw`) Hypotheses on `fChain0` & `fChainAfterCancel` (Issue #148) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsDelayedExitWitnessReq
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto LeanSVM.Verify.MathSpecs Percolator Percolator.InsuranceModule
open AbstractInsRequestCloseExists AbstractInsDelayedFixture TypedCancelRequeue AbstractCpiWitnessKit
  AbstractInsDelayedExitStepBCore AccountView
private def rRecAP (stSl : UInt64) : List BufPiece := [.u32 MAGIC_INS_RECPT, .u32 0, .word 400, .pub fInsPool,
  .pub fOwnerA, .word 0, .word 0, .word 0, .word stSl, .word 0, .word 0, .word 400]
private def rSpecs : List SerializedAccSpec := [mkSpec fInsPool fModProg false false false 168, mkSpec fRecA fModProg
  false true false 136, mkSpec fOwnerA systemProgId true false false 0, mkSpec fMktKey fCoreProg false false false 464]
private def rDpairs (stSl : UInt64) : List (List BufPiece × Nat × SerializedAccSpec) := [(bPoolP 2000, 168, rSpecs[0]),
  (rRecAP stSl, 136, rSpecs[1]), ([], 0, rSpecs[2]), (bMktP 4000, 464, rSpecs[3])]
private abbrev rChain (rA : ByteArray) : Chain := fChainOf 2900 rA fRecB0Data 4000 2000 4000 6000 5000 10000
private def rFast (rA : ByteArray) (stSl : UInt64) : SvmState :=
  fastSerializeTxWithCpi (rChain rA) rSpecs (rDpairs stSl) 4 (totalAccsBytes rSpecs) fIxR fModProg defaultCpiHandler
private abbrev rV : Nat → Ptr := accPtr ACC_MEM_LO rSpecs
private abbrev rIx : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO rSpecs + 8, 9⟩
private abbrev rPid : Ptr := afterAccsPtr ACC_MEM_LO rSpecs + 8 + 9
private def reqAllOk (s : SvmState) : Bool := let (d0, d1, d3) := (dataPtr (rV 0), dataPtr (rV 1), dataPtr (rV 3))
  validInputChk s rSpecs 9 && (s.readU8 (rV 1 + ABI.accIsWritableOffset) != 0) && (s.readU8 (rV 2 +
  ABI.accIsSignerOffset) != 0) && decide (readPubkey s (ownerPtr (rV 0)) = readPubkey s rPid) && (s.readU64 (rV 0 +
  ABI.accDataLenOffset) >= InsPoolOff.size) && (s.readU32 (d0 + InsPoolOff.magic) == MAGIC_INS_POOL) && decide
  (readPubkey s (ownerPtr (rV 1)) = readPubkey s rPid) && (s.readU64 (rV 1 + ABI.accDataLenOffset) == InsRecOff.size)
  && (s.readU32 (d1 + InsRecOff.magic) == MAGIC_INS_RECPT) && decide (readPubkey s (d1 + InsRecOff.pool) = readPubkey
  s (keyPtr (rV 0))) && decide (readPubkey s (d1 + InsRecOff.owner) = readPubkey s (keyPtr (rV 2))) && (s.readU64
  (rIx.ptr + 1) > 0) && (s.readU64 (d0 + InsPoolOff.withdrawDelaySlots) > 0) && decide (readPubkey s (keyPtr (rV 3)) =
  readPubkey s (d0 + InsPoolOff.market)) && (s.readU64 (d0 + InsPoolOff.totalShares) > 0) && (s.readU64 (rIx.ptr + 1)
  <= s.readU64 (d1 + InsRecOff.shares)) && decide ((s.readU64 (d3 + MktOff.insurance)).toNat + (s.readU64 (d3 +
  MktOff.insFronted)).toNat < 2 ^ 64) && decide ((s.readU64 (rIx.ptr + 1)).toNat * (reqNav s 0 (rV 0) (rV 3)).toNat /
  (s.readU64 (d0 + InsPoolOff.totalShares)).toNat < 2 ^ 64) && decide (s.slot.toNat + (s.readU64 (d0 +
  InsPoolOff.withdrawDelaySlots)).toNat < 2 ^ 64) && decide (49 ≤ s.stackSp.toNat) && decide (s.stackSp.toNat ≤
  STACK_MEM_HI.toNat) && decide (s.stackSp.toNat % 8 = 0) && decide (STACK_MEM_HI.toNat ≤ d1.toNat) && decide
  (d1.toNat + 136 < 2 ^ 64) && decide (STACK_MEM_HI.toNat ≤ (d0 + InsPoolOff.totalShares).toNat) && decide ((d0 +
  InsPoolOff.totalShares).toNat + 8 < 2 ^ 64) && decide ((d0 + InsPoolOff.totalShares).toNat + 8 ≤ d1.toNat ∨
  d1.toNat + 136 ≤ (d0 + InsPoolOff.totalShares).toNat) && (s.readU64 (d1 + InsRecOff.pendingWithdrawShares) == 0) &&
  reqLive s (rV 0) (rV 3) && (s.readU64 (rV 0 + ABI.accDataLenOffset) > InsPoolOff.poolKind) && (s.readU8 (d0 +
  InsPoolOff.poolKind) == 0) && (s.readU8 (rIx.ptr + 0) == 4) && (s.readU64 (rIx.ptr + 1) == 400) && (s.readU64 (d0 +
  InsPoolOff.withdrawDelaySlots) == 2800)
private theorem reqGoal_of (s : SvmState) (hOk : reqAllOk s = true) : InsReqPrep s 0 ACC_MEM_LO (rV 0) (rV 1) (rV 2)
    (rV 3) rIx rPid ∧ s.readU64 (dataPtr (rV 1) + InsRecOff.pendingWithdrawShares) = 0 ∧ reqLive s (rV 0) (rV 3) =
    true ∧ peekPoolKind ACC_MEM_LO s = .ok 0 s ∧ Input.parseIxOnly ACC_MEM_LO s = .ok (4, rV 0, rIx, rPid) s ∧ decide
    (rIx.len ≥ 1) = true ∧ s.readU8 (rIx.ptr + 0) = 4 ∧ s.readU64 (rIx.ptr + 1) = 400 ∧ s.readU64 (dataPtr (rV 0) +
    InsPoolOff.withdrawDelaySlots) = 2800 := by
  let decEq {p : Prop} [Decidable p] (h : decide p = true) : p = (true = true) :=
    propext ⟨fun _ => rfl, fun _ => of_decide_eq_true h⟩
  let od {p : Prop} [Decidable p] := @of_decide_eq_true p _
  let bq {α : Type} [BEq α] [LawfulBEq α] {a b : α} := (@beq_iff_eq α _ _ a b).mp
  simp only [reqAllOk, Bool.and_eq_true] at hOk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hV0, hWr⟩, hSg⟩, hOP⟩, hLP⟩, hMP⟩, hOR⟩, hLR⟩, hMR⟩, hPK⟩, hOK⟩, hRP⟩, hDP⟩,
    hMK⟩, hTP⟩, hRL⟩, hFN⟩, hFC⟩, hFU⟩, hRm1⟩, hRm2⟩, hAl⟩, hLR1⟩, hLR2⟩, hLT1⟩, hLT2⟩, hDj⟩, hPend⟩, hLive⟩, hPL⟩,
    hPK0⟩, hOp4⟩, hAmt⟩, hDl⟩ := hOk
  have hV : ValidSerializedInput s ACC_MEM_LO rSpecs 9 := valid_of_chk (by decide) (by decide) hV0
  have ⟨_, _, _, _, hSlots, _⟩ := hV
  have nd (k : Nat) (h : s.readU8 (rV k) = ABI.nonDupMarker) : AccountView.requireNonDup (rV k) PErr.aliasedAccounts
      s = .ok () s := by
    simp only [AccountView.requireNonDup, rawLoadU8, Bind.bind, SolanaM.bind, SolanaM.require, h, beq_self_eq_true,
      ↓reduceIte, SolanaM.pure]
  have hStr4 : Input.parseStrict4 ACC_MEM_LO PErr.aliasedAccounts s = .ok (rV 0, rV 1, rV 2, rV 3, rIx, rPid) s := by
    simp only [Input.parseStrict4, Bind.bind, SolanaM.bind, hV.parse4_valid (by decide), nd 0 (hSlots 0
      (by decide)).1, nd 1 (hSlots 1 (by decide)).1, nd 2 (hSlots 2 (by decide)).1, nd 3 (hSlots 3
      (by decide)).1, Pure.pure, SolanaM.pure]
  have hIx : Input.parseIxOnly ACC_MEM_LO s = .ok (4, rV 0, rIx, rPid) s := hV.parseIxOnly_valid
  have hPeek : peekPoolKind ACC_MEM_LO s = .ok 0 s := by
    unfold peekPoolKind
    simp only [Bind.bind, SolanaM.bind, hIx, AccountView.dataLen, rawLoadU64, show decide ((4 : UInt64) ≥ 1) = true by
      decide, hPL, Bool.true_and, ↓reduceIte, loadU8, rawLoadU8, bq hPK0]
  exact ⟨⟨hStr4, by decide, hWr, hSg, hOP, decEq hLP, hMP, hOR, hLR, hMR, hPK, hOK, decEq hRP, decEq hDP, hMK, decEq
    hTP, decEq hRL, fun _ _ => od hFN, od hFC, od hFU, ⟨od hRm1, od hRm2⟩, od hAl, ⟨od hLR1, od hLR2⟩, ⟨od hLT1, od
    hLT2⟩, od hDj⟩, bq hPend, hLive, hPeek, hIx, by decide, bq hOp4, bq hAmt, bq hDl⟩
private theorem rFast_eq {rA : ByteArray} {stSl : UInt64} (hSp : txAccSpecs (rChain rA) fMetasR fSgR = rSpecs) (hD :
    (List.finRange 4).all (fun j => ((rChain rA).acctOrEmpty (fMetasR[j.val]'j.isLt).key).data.data == (baOfPieces
    ((rDpairs stSl)[j.val]'j.isLt).1).data) = true) :
    serializeTxWithCpi (rChain rA) fMetasR fSgR fIxR fModProg defaultCpiHandler = rFast rA stSl := by
  rw [fastSerializeMem_eq_serializeTxWithCpi _ fMetasR fSgR fIxR fModProg defaultCpiHandler rSpecs (rDpairs stSl) 4
    (totalAccsBytes rSpecs) hSp (by simp [rSpecs, rDpairs, fMetasR]) (fun j _ hj' =>
      have hB := congrArg ByteArray.mk (beq_iff_eq.mp (List.all_eq_true.mp hD ⟨j, hj'⟩ (List.mem_finRange _)))
      match j, (by simpa [rDpairs] using hj' : j < 4) with | 0, _ | 1, _ | 2, _ | 3, _ => ⟨hB, rfl, rfl⟩)
    (by decide) rfl]
  rfl
private theorem rFast0_ok : reqAllOk (rFast fRecA0Data 0) = true := by decide +kernel
private theorem rFastC_ok : reqAllOk (rFast fRecACancData 2900) = true := by decide +kernel
private theorem rFast0_eq : txAccSpecs (rChain fRecA0Data) fMetasR fSgR = rSpecs ∧
    serializeTxWithCpi (rChain fRecA0Data) fMetasR fSgR fIxR fModProg defaultCpiHandler = rFast fRecA0Data 0 :=
  let h : txAccSpecs _ fMetasR fSgR = rSpecs := by decide +kernel
  ⟨h, rFast_eq h (by decide +kernel)⟩
private theorem rFastC_eq : txAccSpecs (rChain fRecACancData) fMetasR fSgR = rSpecs ∧
    serializeTxWithCpi (rChain fRecACancData) fMetasR fSgR fIxR fModProg defaultCpiHandler = rFast fRecACancData 2900 :=
  let h : txAccSpecs _ fMetasR fSgR = rSpecs := by decide +kernel
  ⟨h, rFast_eq h (by decide +kernel)⟩
/-- `InsReqPrep`, `pend0 = 0`, `reqLive`, `peekPoolKind`, and dispatch premises on `fChain0` & `fChainAfterCancel`. -/
theorem fChain_reqPrep {rA : ByteArray} (hR : rA = fRecA0Data ∨ rA = fRecACancData) :
    let c := fChainOf 2900 rA fRecB0Data 4000 2000 4000 6000 5000 10000
    let sR := serializeTxWithCpi c fMetasR fSgR fIxR fModProg defaultCpiHandler
    let specs := txAccSpecs c fMetasR fSgR
    let v := accPtr ACC_MEM_LO specs
    let ixS : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
    let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + 9
    InsReqPrep sR 0 ACC_MEM_LO (v 0) (v 1) (v 2) (v 3) ixS pid ∧ sR.readU64 (AccountView.dataPtr (v 1) +
    InsRecOff.pendingWithdrawShares) = 0 ∧ reqLive sR (v 0) (v 3) = true ∧ peekPoolKind ACC_MEM_LO sR = .ok 0 sR ∧
    Input.parseIxOnly ACC_MEM_LO sR = .ok (4, v 0, ixS, pid) sR ∧ decide (ixS.len ≥ 1) = true ∧ sR.readU8 (ixS.ptr +
    0) = 4 ∧ sR.readU64 (ixS.ptr + 1) = 400 ∧ sR.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.withdrawDelaySlots)
    = 2800 := by
  rcases hR with rfl | rfl
  · dsimp only
    rw [rFast0_eq.1, rFast0_eq.2]
    exact reqGoal_of (rFast fRecA0Data 0) rFast0_ok
  · dsimp only
    rw [rFastC_eq.1, rFastC_eq.2]
    exact reqGoal_of (rFast fRecACancData 2900) rFastC_ok
end Percolator.Verify.AbstractInsDelayedExitWitnessReq
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsDelayedExitWitnessReq."