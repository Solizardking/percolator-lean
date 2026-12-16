/-
  Percolator.Verify.AbstractOpenOwnerTxRulesC — Clear-dead-leg compiled
  transaction rule extraction (`clearTransactionRules`).
-/
import Percolator.Verify.AbstractOpenOwnerTxRulesB
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerTxRulesC

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec LeanSVM.Math
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open AbstractCoreExactRules AbstractTradeWire1 AbstractTradeWire3 AbstractKernelInvPfl
open AbstractLiqMode1Base AbstractTradeAndLiqSpecs AbstractOpenOwnerTxRulesA

private theorem openFreshReadOnly {d m p ctx slot : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (low : 192 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : checkAllLegsFreshLoop p ctx slot 0 false s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 192 := by
  obtain ⟨frame, _⟩ := AbstractTradeAndLiqSpecs.freshLoop_frame (portfolio_frame pf.vp) ctx slot 0 false
    ⟨low, high⟩ run
  exact AccountFrameAuto.StepFrame.iff_symFrame.mp frame

local macro "peel " h:ident " with " v:rcasesPat st:ident run:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)

private def clearRunInput {α : Type} {f : SolanaM α} {s t : SvmState} {a : α}
    (_run : f s = .ok a t) : SvmState := s

/-- Shared leg-clear transition predicate parameterized over unpacked accounts and post-state. -/
abbrev ClearTxTail (mkt pfl : AccountView) (beforeClose beforeFlat afterSide beforeCount afterCount : SvmState)
    (i slot raw count : UInt64) (status side : UInt8) (post : SvmState) : Prop :=
  i.toNat < 8 ∧ (status = STATUS_ACTIVE ∨ status = STATUS_WINDDOWN) ∧ side ≠ SIDE_FLAT ∧ 0 < raw ∧
  closeSingleLegSide (AccountView.dataPtr mkt) (if side = SIDE_LONG then Market.oiLongOff else Market.oiShortOff)
    (if side = SIDE_LONG then Market.rawBasisLongOff else Market.rawBasisShortOff)
    (if side = SIDE_LONG then Market.adlLongOff else Market.adlShortOff)
    raw (status == STATUS_WINDDOWN) beforeClose = .ok () beforeFlat ∧
  Leg.set_side (legPtrAt (AccountView.dataPtr pfl) i) SIDE_FLAT beforeFlat = .ok () afterSide ∧
  Leg.set_rawBasis (legPtrAt (AccountView.dataPtr pfl) i) 0 afterSide = .ok () beforeCount ∧
  (Market.sub_activeLegs (AccountView.dataPtr mkt) 1) beforeCount = .ok count afterCount ∧
  count.toNat + 1 = (Market.read beforeCount (AccountView.dataPtr mkt)).activeLegs.toNat ∧ ∃ synced : SvmState,
  syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) i slot afterCount = .ok () synced ∧
  freeLegIfEmpty (AccountView.dataPtr pfl) i synced = .ok () post

/-- Shared wind-down clear rule body for `OpenPortfolioRuleDeltaWith.windDownClear`. -/
abbrev ClearTxRulesBody (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (cpi : VerifyCpiHandler) (post : SvmState) : Prop :=
  ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (prog : Ptr)
    (parsed beforeClose beforeFlat afterSide beforeCount afterCount : SvmState)
    (i slot raw count : UInt64) (status side : UInt8),
    DexMarketPortfolioAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) =
      .ok (dex, mkt, pfl, slice, prog) parsed ∧
    (∃ (beforeSettle settled : SvmState) (sf : UInt64),
      MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) beforeSettle (fun _ => False) ∧
      findLegLoop pfl.dataPtr (Market.read beforeSettle mkt.dataPtr).marketId 0 beforeSettle =
        .ok i beforeSettle ∧
      settleAndRefreshLeg dex.dataPtr mkt.dataPtr pfl.dataPtr i slot true beforeSettle = .ok sf settled ∧
      MemStackOr settled beforeClose (fun _ => False) ∧
      status = (Market.read beforeSettle mkt.dataPtr).status ∧
      side = (Leg.read beforeSettle (legPtrAt pfl.dataPtr i)).side ∧
      raw = (Leg.read beforeSettle (legPtrAt pfl.dataPtr i)).rawBasis) ∧
    ClearTxTail mkt pfl beforeClose beforeFlat afterSide beforeCount afterCount i slot raw count status side post

theorem clearTransactionRules
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {cpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post) :
    ∃ (u : DMPCtx c metas signers ix pid) (slice : LeanSVM.ByteSlice)
    (parsed beforeSettle settlePost beforeClose beforeFlat afterSide beforeCount afterCount : SvmState)
    (i slot raw count sf : UInt64) (status side : UInt8),
    DexMarketPortfolioAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) =
      .ok (u.b.slotPtr 0, u.b.slotPtr 1, u.b.slotPtr 2, slice, u.b.progIdPtr) parsed ∧
    MemStackOr (serializeTxWithCpi c metas signers ix pid cpi) beforeSettle (fun _ => False) ∧
    StackRoom beforeSettle 2000 ∧ StackRoom beforeClose 100 ∧
    findLegLoop (AccountView.dataPtr (u.b.slotPtr 2))
      (Market.read beforeSettle (AccountView.dataPtr (u.b.slotPtr 1))).marketId
      0 beforeSettle = .ok i beforeSettle ∧
    settleAndRefreshLeg (AccountView.dataPtr (u.b.slotPtr 0)) (AccountView.dataPtr (u.b.slotPtr 1))
      (AccountView.dataPtr (u.b.slotPtr 2)) i slot true beforeSettle = .ok sf settlePost ∧
    MemStackOr settlePost beforeClose (fun _ => False) ∧
    status = (Market.read beforeSettle (AccountView.dataPtr (u.b.slotPtr 1))).status ∧
    side = (Leg.read beforeSettle (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) i)).side ∧
    raw = (Leg.read beforeSettle (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) i)).rawBasis ∧
    ClearTxTail (u.b.slotPtr 1) (u.b.slotPtr 2)
      beforeClose beforeFlat afterSide beforeCount afterCount i slot raw count status side post := by
  unfold handleClearDeadLeg at run
  open_dmp_prefix
  svm_symexec h
  obtain ⟨slot, clockPost, clock, h⟩ := (bind_ok_iff ..).mp h
  have clockFrame := (o13_clock (room.mono (by omega)) clock).1
  svm_symexec h using [openFindLegReadOnly]
  have afterRoom : StackRoom clockPost₁ 2000 :=
    (findLegLoop_spec (h := hfindLegLoop)).1 ▸ (o13_clock (room.mono (by omega)) clock).2.room_after
      (need := 2000) (room.mono (by omega))
  have ⟨afterLow, afterHigh⟩ := afterRoom
  peel h with sf settled hSettle
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_1
  have settledRoom := (settle_keeps pf hi slot true (afterRoom.mono (by omega)) hSettle).2.room_after
    (need := 1900) (afterRoom.mono (by omega))
  have ⟨settledLow, settledHigh⟩ := settledRoom
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  case' inl =>
    svm_symexec h 3
    rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    all_goals svm_symexec h 8 using [openFreshReadOnly]
  all_goals svm_symexec +split h
  all_goals
    peel h with _ beforeFlat hClose
    peel h with _ afterSide hSetSide
    peel h with _ beforeCount hSetRaw
    peel h with count afterCount hCount
    peel h with _ synced hSync
    obtain ⟨hEnough, _, hCountNat, _⟩ := (subU64At_ok_iff ..).mp hCount
    let beforeClose := clearRunInput hClose
    refine ⟨u, slice,
      serializeTxWithCpi c metas signers ix pid cpi, clockPost₁, settled, beforeClose,
      beforeFlat, afterSide, beforeCount, afterCount, slotIdx, slot,
      clockPost₁.readU64 (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx + Leg.rawBasisOff), count, sf,
      (serializeTxWithCpi c metas signers ix pid cpi).readU8 (AccountView.dataPtr (u.b.slotPtr 1) + Market.statusOff),
      clockPost₁.readU8 (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx + Leg.sideOff),
      parse, ?_, afterRoom, ?_, ?_, hSettle, ?_, ?_, rfl, rfl,
      UInt64.lt_iff_toNat_lt.mp hreq_1, hreq, hreq_2.1, hreq_2.2,
      ?_, hSetSide, hSetRaw, hCount,
      (congrArg (· + 1) hCountNat).trans (Nat.sub_add_cancel hEnough), synced, hSync, h⟩
    · exact (findLegLoop_spec (h := hfindLegLoop)).1 ▸ clockFrame
    · dsimp only [beforeClose, clearRunInput]
      first
      | exact settledRoom.mono (by omega)
      | exact hstack.room_after (need := 100) (settledRoom.mono (by omega))
    · simpa only [Market.read, (findLegLoop_spec (h := hfindLegLoop)).1] using hfindLegLoop
    · dsimp only [beforeClose, clearRunInput]
      svm_frame_close
    · have marketSame := Market.read_eq_of_memStackOr vm clockFrame (fun _ _ bad => bad)
      simpa only [Market.read, TxSlotBundle.dataPtr, (findLegLoop_spec (h := hfindLegLoop)).1] using
        (congrArg Market.status marketSame).symm
    · dsimp only [beforeClose, clearRunInput]
      first
      | have sideLong : clockPost₁.readU8
            (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx + Leg.sideOff) = SIDE_LONG := by assumption
        simpa only [sideLong, ite_true] using hClose
      | have sideShort : ¬ clockPost₁.readU8
            (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx + Leg.sideOff) = SIDE_LONG := by assumption
        simpa only [sideShort, ite_false] using hClose

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerTxRulesC."
end Percolator.Verify.AbstractOpenOwnerTxRulesC
