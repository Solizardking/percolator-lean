import Percolator.Verify.AbstractBufDelayedFixture
import Percolator.Verify.AbstractInsDelayedExitStepBCore
import Percolator.Verify.TypedCancelRequeue
import LeanSVM.Verify.Hygiene
/-! # Buffer Fixture Piece Tables and Bob's Op 4 (`RequestWithdraw(400)`) Hypotheses (Issues #167, #171)

`qDexP` / `qMktP` / `qPoolP` / `qRecP` are the piece tables of the buffer (`kind = 1`) fixture accounts.
`bChain0_reqPrep` identifies the serialized `RequestWithdraw(400)` on `bChain0` with a piece-backed fast state and
reads every `ReqHyps` premise off it with one kernel check. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractBufDelayedReq
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto LeanSVM.Verify.MathSpecs Percolator Percolator.InsuranceModule
open AbstractInsRequestCloseExists AbstractInsDelayedFixture TypedCancelRequeue AbstractCpiWitnessKit AccountView
open AbstractBufDelayedFixture
open AbstractInsDelayedExitStepBCore (mkSpec validInputChk valid_of_chk)
def qDexP (vBal totBuf : UInt64) : List BufPiece := [.u32 MAGIC_DEX, .u8 2, .u8 255, .u8 6, .u8 0, .pub fMintKey,
  .pub fVaultKey, .word 10, .word 1, .word vBal, .word 0, .word 2000, .word 0, .word 0, .word totBuf]
def qMktP (buf : UInt64) : List BufPiece := [.u32 MAGIC_MARKET, .u8 0, .u8 0, .u16 2000, .word 7, .pub fDexKey,
  .zeros 136, .word 2000, .zeros 168, .word 0, .pub fInsPool, .word buf, .pub fBufPool, .zeros 24]
def qPoolP (totSh : UInt64) : List BufPiece := [.u32 MAGIC_INS_POOL, .u8 254, .u8 1, .zeros 2, .word 0, .word totSh,
  .pub fCoreProg, .pub fDexKey, .pub fMktKey, .pub fMintKey, .word 2800, .word 7]
def qRecP (owner : Pubkey) (sh pend unlock reqSl xCap minSh : UInt64) : List BufPiece := [.u32 MAGIC_INS_RECPT,
  .u32 0, .word sh, .pub fBufPool, .pub owner, .word 0, .word pend, .word unlock, .word 0, .word reqSl, .word xCap,
  .word minSh]
private def rSpecs : List SerializedAccSpec := [mkSpec fBufPool fModProg false false false 168, mkSpec fRecA fModProg
  false true false 136, mkSpec fOwnerA systemProgId true false false 0, mkSpec fMktKey fCoreProg false false false 464]
private def rDpairs : List (List BufPiece × Nat × SerializedAccSpec) := [(qPoolP 2000, 168, rSpecs[0]),
  (qRecP fOwnerA 400 0 0 0 0 400, 136, rSpecs[1]), ([], 0, rSpecs[2]), (qMktP 4000, 464, rSpecs[3])]
private def rFast : SvmState :=
  fastSerializeTxWithCpi bChain0 rSpecs rDpairs 4 (totalAccsBytes rSpecs) bIxR fModProg defaultCpiHandler
private abbrev rV : Nat → Ptr := accPtr ACC_MEM_LO rSpecs
private abbrev rIx : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO rSpecs + 8, 9⟩
private abbrev rPid : Ptr := afterAccsPtr ACC_MEM_LO rSpecs + 8 + 9
private def reqAllOk (s : SvmState) : Bool := let (d0, d1) := (dataPtr (rV 0), dataPtr (rV 1))
  validInputChk s rSpecs 9 && (s.readU8 (rV 1 + ABI.accIsWritableOffset) != 0) && (s.readU8 (rV 2 +
  ABI.accIsSignerOffset) != 0) && decide (readPubkey s (ownerPtr (rV 0)) = readPubkey s rPid) && (s.readU64 (rV 0 +
  ABI.accDataLenOffset) >= InsPoolOff.size) && (s.readU32 (d0 + InsPoolOff.magic) == MAGIC_INS_POOL) && decide
  (readPubkey s (ownerPtr (rV 1)) = readPubkey s rPid) && (s.readU64 (rV 1 + ABI.accDataLenOffset) == InsRecOff.size)
  && (s.readU32 (d1 + InsRecOff.magic) == MAGIC_INS_RECPT) && decide (readPubkey s (d1 + InsRecOff.pool) = readPubkey
  s (keyPtr (rV 0))) && decide (readPubkey s (d1 + InsRecOff.owner) = readPubkey s (keyPtr (rV 2))) && (s.readU64
  (rIx.ptr + 1) > 0) && (s.readU64 (d0 + InsPoolOff.withdrawDelaySlots) > 0) && decide (readPubkey s (keyPtr (rV 3)) =
  readPubkey s (d0 + InsPoolOff.market)) && (s.readU64 (d0 + InsPoolOff.totalShares) > 0) && (s.readU64 (rIx.ptr + 1)
  <= s.readU64 (d1 + InsRecOff.shares)) && decide ((s.readU64 (rIx.ptr + 1)).toNat * (reqNav s 1 (rV 0) (rV 3)).toNat /
  (s.readU64 (d0 + InsPoolOff.totalShares)).toNat < 2 ^ 64) && decide (s.slot.toNat + (s.readU64 (d0 +
  InsPoolOff.withdrawDelaySlots)).toNat < 2 ^ 64) && decide (49 ≤ s.stackSp.toNat) && decide (s.stackSp.toNat ≤
  STACK_MEM_HI.toNat) && decide (s.stackSp.toNat % 8 = 0) && decide (STACK_MEM_HI.toNat ≤ d1.toNat) && decide
  (d1.toNat + 136 < 2 ^ 64) && decide (STACK_MEM_HI.toNat ≤ (d0 + InsPoolOff.totalShares).toNat) && decide ((d0 +
  InsPoolOff.totalShares).toNat + 8 < 2 ^ 64) && decide ((d0 + InsPoolOff.totalShares).toNat + 8 ≤ d1.toNat ∨
  d1.toNat + 136 ≤ (d0 + InsPoolOff.totalShares).toNat) && (s.readU64 (d1 + InsRecOff.pendingWithdrawShares) == 0) &&
  reqLive s (rV 0) (rV 3) && (s.readU64 (rV 0 + ABI.accDataLenOffset) > InsPoolOff.poolKind) && (s.readU8 (d0 +
  InsPoolOff.poolKind) == 1) && (s.readU8 (rIx.ptr + 0) == 4) && (s.readU64 (rIx.ptr + 1) == 400) && (s.readU64 (d0 +
  InsPoolOff.withdrawDelaySlots) == 2800)
private theorem reqGoal_of (s : SvmState) (hOk : reqAllOk s = true) : ReqHyps s 1 ACC_MEM_LO (rV 0) (rV 1) (rV 2)
    (rV 3) rIx rPid ∧ reqLive s (rV 0) (rV 3) = true ∧ peekPoolKind ACC_MEM_LO s = .ok 1 s ∧
    Input.parseIxOnly ACC_MEM_LO s = .ok (4, rV 0, rIx, rPid) s ∧ decide (rIx.len ≥ 1) = true ∧
    s.readU8 (rIx.ptr + 0) = 4 ∧ s.readU64 (rIx.ptr + 1) = 400 ∧
    s.readU64 (dataPtr (rV 0) + InsPoolOff.withdrawDelaySlots) = 2800 := by
  let decEq {p : Prop} [Decidable p] (h : decide p = true) : p = (true = true) :=
    propext ⟨fun _ => rfl, fun _ => of_decide_eq_true h⟩
  let od {p : Prop} [Decidable p] := @of_decide_eq_true p _
  let bq {α : Type} [BEq α] [LawfulBEq α] {a b : α} := (@beq_iff_eq α _ _ a b).mp
  simp only [reqAllOk, Bool.and_eq_true] at hOk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hV0, hWr⟩, hSg⟩, hOP⟩, hLP⟩, hMP⟩, hOR⟩, hLR⟩, hMR⟩, hPK⟩, hOK⟩, hRP⟩, hDP⟩,
    hMK⟩, hTP⟩, hRL⟩, hFC⟩, hFU⟩, hRm1⟩, hRm2⟩, hAl⟩, hLR1⟩, hLR2⟩, hLT1⟩, hLT2⟩, hDj⟩, hPend⟩, hLive⟩, hPL⟩,
    hPK1⟩, hOp4⟩, hAmt⟩, hDl⟩ := hOk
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
  have hPeek : peekPoolKind ACC_MEM_LO s = .ok 1 s := by
    unfold peekPoolKind
    simp only [Bind.bind, SolanaM.bind, hIx, AccountView.dataLen, rawLoadU64, show decide ((4 : UInt64) ≥ 1) = true by
      decide, hPL, Bool.true_and, ↓reduceIte, loadU8, rawLoadU8, bq hPK1]
  have hPrep : InsReqPrep s 1 ACC_MEM_LO (rV 0) (rV 1) (rV 2) (rV 3) rIx rPid :=
    ⟨hStr4, by decide, hWr, hSg, hOP, decEq hLP, hMP, hOR, hLR, hMR, hPK, hOK, decEq hRP, decEq hDP, hMK, decEq hTP,
      decEq hRL, fun _ h => absurd h (by decide), od hFC, od hFU, ⟨od hRm1, od hRm2⟩, od hAl, ⟨od hLR1, od hLR2⟩,
      ⟨od hLT1, od hLT2⟩, od hDj⟩
  exact ⟨hPrep.toReqHyps (bq hPend), hLive, hPeek, hIx, by decide, bq hOp4, bq hAmt, bq hDl⟩
private theorem rFast_ok : reqAllOk rFast = true := by decide +kernel
private theorem rSpecs_eq : txAccSpecs bChain0 bMetasR bSgR = rSpecs := by decide +kernel
private theorem rFast_eq : serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler = rFast := by
  have hD : (List.finRange 4).all (fun j => (bChain0.acctOrEmpty (bMetasR[j.val]'j.isLt).key).data.data == (baOfPieces
    (rDpairs[j.val]'j.isLt).1).data) = true := by decide +kernel
  rw [fastSerializeMem_eq_serializeTxWithCpi _ bMetasR bSgR bIxR fModProg defaultCpiHandler rSpecs rDpairs 4
    (totalAccsBytes rSpecs) rSpecs_eq (by simp [rSpecs, rDpairs, bMetasR]) (fun j _ hj' =>
      have hB := congrArg ByteArray.mk (beq_iff_eq.mp (List.all_eq_true.mp hD ⟨j, hj'⟩ (List.mem_finRange _)))
      match j, (by simpa [rDpairs] using hj' : j < 4) with | 0, _ | 1, _ | 2, _ | 3, _ => ⟨hB, rfl, rfl⟩)
    (by decide) rfl]
  rfl
/-- `ReqHyps` (`kind = 1`), `reqLive`, `peekPoolKind` and the dispatch premises of Bob's `RequestWithdraw(400)`. -/
theorem bChain0_reqPrep :
    let sR := serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler
    let specs := txAccSpecs bChain0 bMetasR bSgR
    let v := accPtr ACC_MEM_LO specs
    let ixS : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
    let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + 9
    ReqHyps sR 1 ACC_MEM_LO (v 0) (v 1) (v 2) (v 3) ixS pid ∧ reqLive sR (v 0) (v 3) = true ∧
    peekPoolKind ACC_MEM_LO sR = .ok 1 sR ∧ Input.parseIxOnly ACC_MEM_LO sR = .ok (4, v 0, ixS, pid) sR ∧
    decide (ixS.len ≥ 1) = true ∧ sR.readU8 (ixS.ptr + 0) = 4 ∧ sR.readU64 (ixS.ptr + 1) = 400 ∧
    sR.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.withdrawDelaySlots) = 2800 := by
  dsimp only
  rw [rSpecs_eq, rFast_eq]
  exact reqGoal_of rFast rFast_ok
end Percolator.Verify.AbstractBufDelayedReq
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufDelayedReq."
