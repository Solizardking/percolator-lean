/-
  Percolator.Verify.AbstractOpenOwnerSettle — Permissionless 3-account settlement and
  cleanup classification (`open_refresh_clear_claim_delta`) and `Core.dispatch` routing helper.
-/
import Percolator.Verify.AbstractOpenOwnerBandFrame
import Percolator.Verify.AbstractOpenOwnerTxRulesC
import Percolator.Verify.AbstractOpenOwnerDelta
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerSettle

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open AbstractCoreExactRules AbstractTradeWire1 AbstractTradeWire3 AbstractKernelInvPfl AgaveAuto TxCommitFrame
open AbstractOpenOwnerBase AbstractOpenOwnerKernelRules
open AbstractOpenOwnerTxRulesA AbstractOpenOwnerTxRulesB AbstractOpenOwnerTxRulesC
open AbstractOpenOwnerDelta AbstractOpenOwnerBandFrame

theorem openDispatchRun
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {cpi : VerifyCpiHandler} {post : SvmState} {op : LiveOp}
    (bounds : AgaveTxBounds c metas signers ix) (opcode : byteArrayRead ix 0 = op.code)
    (exec : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post) :
    op.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post := by
  obtain ⟨_, _, _, slice, _, _, parse, len, _, _⟩ := dispatch_ok_exists_op exec
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix pid cpi bounds
  have sliceEq : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8, UInt64.ofNat ix.size⟩ :=
    congrArg (fun t => t.2.2.1) (SvmStep.ok.inj (parse.symm.trans valid.parseIxOnly_valid)).1
  subst slice
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix pid bounds 0
    (Nat.lt_of_lt_of_le len (Nat.mod_le ..))
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read
  have code : (serializeTxWithCpi c metas signers ix pid cpi).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) = op.code := read.trans opcode
  have run := (dispatch_eq_route parse len).symm.trans exec
  rw [code] at run
  have routed : route op.code ACC_MEM_LO = op.handler ACC_MEM_LO := by
    cases op
    all_goals rfl
  exact routed ▸ run

private theorem openSettlementStoredOwner
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {post : SvmState} {cpi : VerifyCpiHandler} {op : LiveOp}
    (hOp : op ∈ [.refreshLeg, .clearDeadLeg, .claimResolved])
    (bounds : AgaveTxBounds c metas signers ix) (u : DMPCtx c metas signers ix w.progId)
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    (PortfolioHeader.read post (u.b.dataPtr 2)).owner =
      (PortfolioHeader.read u.b.sPre (u.b.dataPtr 2)).owner := by
  have hdrEq {v : DMPCtx c metas signers ix w.progId} {s t : SvmState} (fr : MemStackOr s t (fun _ => False)) :
      (PortfolioHeader.read t (v.b.dataPtr 2)).owner = (PortfolioHeader.read s (v.b.dataPtr 2)).owner :=
    congrArg PortfolioHeader.owner (PortfolioHeader.read_eq_of_memStackOr (v.pf.vp.mono (by decide)) fr
      (fun _ _ h => h))
  have s0Hdr (v : DMPCtx c metas signers ix w.progId) :
      (PortfolioHeader.read (serializeTxWithCpi c metas signers ix w.progId cpi) (v.b.dataPtr 2)).owner =
      (PortfolioHeader.read u.b.sPre (v.b.dataPtr 2)).owner :=
    congrArg PortfolioHeader.owner
      (dmp_hdr_mem (serializeTxWithCpi_mem c metas signers ix w.progId cpi) (v.b.dataPtr 2))
  rcases (show op = .refreshLeg ∨ op = .clearDeadLeg ∨ op = .claimResolved from by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hOp) with rfl | rfl | rfl
  · obtain ⟨v, _, _, _, _, i, _, _, _, hAfter, rAfter, _, _, hi, _, branch⟩ := refreshRulesCore bounds run
    have h0 := (hdrEq (v := v) hAfter).trans (s0Hdr v)
    rcases branch with ⟨_, _, _, hProbe, hMark, hStamp⟩ | ⟨_, _, _, hSettle, hFree⟩
    · exact ((congrArg PortfolioHeader.owner (refresh_probe_exact_tail v.pf hi hMark hStamp).1).trans
        (hdrEq (v := v) hProbe)).trans h0
    · exact ((congrArg PortfolioHeader.owner (freeLegIfEmpty_pres v.pf hi hFree).2.2.1).trans
        (openSettlementSettleOwner v.pf hi hSettle (rAfter.mono (by decide))).1).trans h0
  · obtain ⟨v, _, _, _, _, beforeClose, beforeFlat, _, _, afterCount, i, _, raw, _, _, status, side,
      _, hPre, rPre, rClose, _, hSettle, hBridge, _, _, _, hi, _, _, _, hClose, hSide, hRaw, hCnt,
      _, _, hSync, hFree⟩ := clearTransactionRules bounds run
    have h2 := (hdrEq (v := v) hBridge).trans
      ((openSettlementSettleOwner v.pf hi hSettle (rPre.mono (by decide))).1.trans
        ((hdrEq (v := v) hPre).trans (s0Hdr v)))
    have hCloseBoth : (PortfolioHeader.read beforeFlat (v.b.dataPtr 2)).owner =
        (PortfolioHeader.read beforeClose (v.b.dataPtr 2)).owner ∧ StackStep beforeClose beforeFlat 16 := by
      by_cases hl : side = SIDE_LONG
      all_goals
        simp only [hl, ↓reduceIte] at hClose
        first
        | exact ⟨congrArg PortfolioHeader.owner
              (closeSingleLegSide_id v.pf true raw (status == STATUS_WINDDOWN) (rClose.mono (by decide)) hClose).2.1,
            (closeSingleLegSide_frame v.pf true raw (status == STATUS_WINDDOWN) (rClose.mono (by decide)) hClose).2⟩
        | exact ⟨congrArg PortfolioHeader.owner
              (closeSingleLegSide_id v.pf false raw (status == STATUS_WINDDOWN) (rClose.mono (by decide)) hClose).2.1,
            (closeSingleLegSide_frame v.pf false raw (status == STATUS_WINDDOWN) (rClose.mono (by decide)) hClose).2⟩
    have f := v.pf.leg hi
    have c0 : Ctx beforeFlat beforeFlat (v.b.dataPtr 0) (v.b.dataPtr 1) (v.b.dataPtr 2)
        (legPtrAt (v.b.dataPtr 2) i) _ _ _ _ := Ctx.init
    obtain ⟨rs, ws⟩ := Leg.read_after_set_side _ _ _ _ f.vl hSide
    have c1 := c0.wL f (by decide) (by decide) (c0.rl ▸ rs) ws
    obtain ⟨rr, wr⟩ := Leg.read_after_set_rawBasis _ _ _ _ f.vl hRaw
    have c2 := c1.wL f (by decide) (by decide) (c1.rl ▸ rr) wr
    obtain ⟨rm, _, _, _, wm⟩ := Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm hCnt
    have c3 := c2.wM f (by decide) (by decide) (c2.rm ▸ rm) wm
    have spCnt : afterCount.stackSp = beforeFlat.stackSp :=
      (subU64At_sp hCnt).trans ((storeU64_sp hRaw).trans (storeU8_sp hSide))
    exact (congrArg PortfolioHeader.owner (freeLegIfEmpty_pres v.pf hi hFree).2.2.1).trans
      ((openSettlementSyncOwner v.pf hi hSync
        ((StackRoom.of_sp_eq (hCloseBoth.2.room_after (need := 84) rClose) spCnt).mono (by decide))).1.trans
        ((congrArg PortfolioHeader.owner c3.rh).trans (hCloseBoth.1.trans h2)))
  · obtain ⟨v, _, i, _, _, hi, _, _, _, _, _, beforeZero, _, _, hPayFrame, _, _, _, hCredit, _,
      hPosPnl, hFree, hSweep, _⟩ := claimRulesCore bounds run
    have f := v.pf.leg hi
    obtain ⟨rp, wp⟩ := Leg.read_after_set_posPnl _ _ _ _ f.vl hPosPnl
    have c1 := (Ctx.init (s := beforeZero) (d := v.b.dataPtr 0) (m := v.b.dataPtr 1)
      (p := v.b.dataPtr 2) (lp := legPtrAt (v.b.dataPtr 2) i)).wL f (by decide) (by decide) rp wp
    exact (congrArg PortfolioHeader.owner (sweepResolvedDust_id v.pf hSweep).2.1).trans
      ((congrArg PortfolioHeader.owner (freeLegIfEmpty_pres v.pf hi hFree).2.2.1).trans
        ((congrArg PortfolioHeader.owner c1.rh).trans
          ((resolvedClaimCredit_owner v.pf hCredit).trans ((hdrEq (v := v) hPayFrame).trans (s0Hdr v)))))

private theorem open_settlement_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler} {op : LiveOp} {allowMatcher : Bool}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (lookup : c.accts pKey = some pre)
    (hOp : op ∈ [.refreshLeg, .clearDeadLeg, .claimResolved]) (bounds : AgaveTxBounds c metas signers ix)
    (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDeltaWith allowMatcher pre after := by
  have scope : op = .refreshLeg ∨ op = .clearDeadLeg ∨ op = .claimResolved := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hOp
  obtain ⟨u, cert⟩ : ∃ u : DMPCtx c metas signers ix w.progId,
      TxCert (u.b.sPreCpi cpi) post (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
    rcases scope with rfl | rfl | rfl
    · exact handleRefreshLeg_cert w bounds run
    · obtain ⟨u, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w bounds run
      exact ⟨u, cert⟩
    · exact handleClaimResolved_cert w bounds run
  have frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ hit => dmp_foot_dirty u hit
  have ne0 : pKey ≠ u.b.key 0 := openPfl_ne_of_size hOpen u.hD (u.szD ▸ by decide)
  have ne1 : pKey ≠ u.b.key 1 := openPfl_ne_of_size hOpen u.hM (u.szM ▸ by decide)
  by_cases target : pKey = u.b.key 2
  · have victim : pre = u.b.acct 2 := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← target, lookup]
    have original := dmp_acct_eq u.b u.hP
    have rb := (readback_of_header ⟨u.hnd 2, u.wP⟩ (u.b.hdr_unchanged_of_inDirtyDataSlots frame (u.hnd 2))).1
    have size : (u.b.acct 2).data.size = portfolioLayout.totalSize.toNat := by
      rw [original, u.szP, portfolioLayout_totalSize]
    obtain ⟨header, _⟩ := rb.readArray portfolioLayout (Nat.le_of_eq size.symm)
    change pflOf _ = PortfolioHeader.read post (u.b.dataPtr 2) at header
    have before : pflOf pre = PortfolioHeader.read u.b.sPre (u.b.dataPtr 2) := by
      rw [victim, original]
      exact u.rdP
    have initH := dmp_hdr_mem (serializeTxWithCpi_mem c metas signers ix w.progId cpi) (u.b.dataPtr 2)
    have identity : PflIdentity pre ((commitTx c metas signers post).acctOrEmpty (u.b.key 2)) :=
      PflIdentity.ofReadback (rb.owner_eq.trans (congrArg ChainAcct.owner victim.symm))
        (rb.data_size_eq.trans (congrArg (fun a : ChainAcct => a.data.size) victim.symm))
        header before (cert.2.1.2.2.2.1.trans (congrArg PortfolioHeader.magic initH))
        (cert.2.1.2.2.2.2.trans (congrArg PortfolioHeader.dex initH)) (openSettlementStoredOwner hOp bounds u run)
    refine ⟨(commitTx c metas signers post).acctOrEmpty (u.b.key 2), target ▸ rb.lookup, ?_⟩
    rcases scope with rfl | rfl | rfl
    · exact .refreshSettlement u.b victim run rb.lookup (refreshTransactionRules bounds run) identity
    · obtain ⟨v, sl, parsed, beforeSettle, settled, beforeClose, beforeFlat, afterSide, beforeCount,
        afterCount, i, slot, raw, count, sf, status, side, unpack, startFrame, _, _, found, settle,
        bridge, statusEq, sideEq, rawEq, facts⟩ := clearTransactionRules bounds run
      exact .windDownClear u.b victim run rb.lookup
        ⟨v.b.slotPtr 0, v.b.slotPtr 1, v.b.slotPtr 2, sl, v.b.progIdPtr, parsed, beforeClose,
          beforeFlat, afterSide, beforeCount, afterCount, i, slot, raw, count, status, side, unpack,
          ⟨beforeSettle, settled, sf, startFrame, found, settle, bridge, statusEq, sideEq, rawEq⟩, facts⟩ identity
    · exact .resolvedClaim u.b victim run rb.lookup (claimTransactionRules bounds run) identity
  · have unchanged := u.b.commitTx_untouched_of_memStackOr rfl
        (frame.weaken (fun _ => u.b.inDirtyDataSlots_sub_inDirtySlots))
        (fun i _ same _ => by
          have casesI : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases casesI with rfl | rfl | rfl
          · exact ne0 same.symm
          · exact ne1 same.symm
          · exact target same.symm) (fun missing => by simp [lookup] at missing)
    exact ⟨pre, unchanged.trans lookup, .stutter rfl⟩

/-- Permissionless three-account settlement and cleanup obey their compiled open-portfolio rules. -/
theorem open_refresh_clear_claim_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler} {op : LiveOp} {allowMatcher : Bool}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre)
    (hOp : op ∈ [.refreshLeg, .clearDeadLeg, .claimResolved])
    (bounds : AgaveTxBounds c metas signers ix)
    (opcode : byteArrayRead ix 0 = op.code)
    (exec : Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDeltaWith allowMatcher pre after :=
  open_settlement_delta hOpen lookup hOp bounds (openDispatchRun bounds opcode exec)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerSettle."
end Percolator.Verify.AbstractOpenOwnerSettle
