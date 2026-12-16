import Percolator.Verify.AbstractRewardAccountVerifiedTrace

/-!
Trace-composed settlement and claim liveness theorems over `VerifiedRewardDbTrace`:
- `verifiedRewardDbTrace_settleEpoch_liveness_spl_burn`
- `verifiedRewardDbTrace_settleEpoch_liveness_wsol_sink`
- `verifiedRewardDbTrace_claimQuote_liveness`
-/
namespace Percolator.Verify.AbstractRewardAccountLiveness

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardCompiledTrace Percolator.Verify.AbstractRewardClaimTail
open Percolator.Verify.AbstractRewardSettleAndTrace Percolator.Verify.AbstractRewardTraceInv
open Percolator.Verify.AbstractRewardClaimExists
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountComplete Percolator.Verify.AbstractRewardAccountNativePost
open Percolator.Verify.AbstractRewardAccountBurnSettle Percolator.Verify.AbstractRewardAccountNativeSettle
open Percolator.Verify.AbstractRewardAccountVerifiedTrace

/-- Settlement request guards apart from the settled flag and overflow bounds derived from safety. -/
structure VerifiedSettleRequest (s : SvmState) (cfg ep esc tm tp : AccountView) : Prop where
  activePos : 0 < (s.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat
  epKey : decide (readPubkey s ep.keyPtr = readPubkey s (cfg.dataPtr + RewOff.activeEpochAcc)) = true
  slotGe : (s.readU64 (ep.dataPtr + EpochOff.endSlot)).toNat ≤ s.slot.toNat
  escKey : decide (readPubkey s esc.keyPtr = readPubkey s (cfg.dataPtr + RewOff.targetEscrow)) = true
  tmKey : decide (readPubkey s tm.keyPtr = readPubkey s (cfg.dataPtr + RewOff.targetMint)) = true
  tpKey : decide (readPubkey s tp.keyPtr = readPubkey s (cfg.dataPtr + RewOff.targetTokProg)) = true
  room : StackRoom s 520
  align : s.stackSp.toNat % 8 = 0
  virt3 : (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat + 3 < 2 ^ 64
  denomFit : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
    (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64

/-- Backing and epoch binding supply the missing runtime settlement obligations. -/
theorem complete_settleCore {authPda epKey : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {view : Pubkey → AccountView} {s : SvmState} {tm tp : AccountView}
    (inv : CompleteRewardDbInv authPda L c) (active : L.activeEpoch? = some epKey)
    (reads : RewardDbReadback L c view s)
    (request : VerifiedSettleRequest s (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm tp) :
    SettleCore s (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm tp := by
  have ha : (L.atViews view).activeEpoch = some (view epKey) := by
    simp only [RewardDbLayout.atViews, active, Option.map_some]
  have bounds := (inv.accounting.atViews reads).settle_bounds ha
  exact ⟨request.activePos, request.epKey,
    (reads.activeFlag epKey active).trans (inv.epochs.active epKey active).2.2.2.1,
    request.slotGe, request.escKey, request.tmKey, request.tpKey, request.room, request.align,
    request.virt3, request.denomFit, bounds.1, bounds.2.1⟩

/-- Trace-composed constructive settlement with spl burn and derived bucket bounds. -/
theorem verifiedRewardDbTrace_settleEpoch_liveness_spl_burn {authPda epKey : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {n : UInt64} {au tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (initial : CompleteRewardDbInv authPda L₀ c₀) (trace : VerifiedRewardDbTrace authPda L₀ c₀ L c)
    (active : L.activeEpoch? = some epKey) (reads : RewardDbReadback L c view (tx.serialize L c))
    (request : VerifiedSettleRequest (tx.serialize L c)
      (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm tp)
    (parse : parseIxOnly ACC_MEM_LO (tx.serialize L c) = .ok (n, (view L.cfgKey), ix, pid) (tx.serialize L c))
    (c1 : AccountView.nextCursor (view L.cfgKey) (tx.serialize L c) = .ok (view epKey) (tx.serialize L c))
    (c2 : AccountView.nextCursor (view epKey) (tx.serialize L c) = .ok au (tx.serialize L c))
    (c3 : AccountView.nextCursor au (tx.serialize L c) = .ok (view L.targetEscrowKey) (tx.serialize L c))
    (c4 : AccountView.nextCursor (view L.targetEscrowKey) (tx.serialize L c) = .ok tm (tx.serialize L c))
    (c5 : AccountView.nextCursor tm (tx.serialize L c) = .ok tp (tx.serialize L c))
    (guards : SettleGuards (tx.serialize L c) n (view L.cfgKey) (view epKey) au (view L.targetEscrowKey) tm tp pid)
    (geo : GeoS (view L.cfgKey) (view epKey) au (view L.targetEscrowKey) tm tp sink)
    (len : decide (ix.len ≥ 1) = true) (op : (tx.serialize L c).readU8 ix.ptr = 3)
    (mode : (tx.serialize L c).readU8 ((view L.cfgKey).dataPtr + RewOff.burnMode) = 0)
    (handler : (tx.serialize L c).cpiHandler = defaultCpiHandler)
    (staging : ∀ z : SvmState, StackRoom z 457 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = (tx.serialize L c).mem x) → TailMeta (tx.serialize L c) z →
      Nonempty (BurnSyscallStage z (view L.cfgKey) (view L.targetEscrowKey) tm tp au
        ((tx.serialize L c).readU64 ((view epKey).dataPtr + EpochOff.totalBids))
        ((tx.serialize L c).readU8 ((view L.cfgKey).dataPtr + RewOff.pdaBump)))) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post ∧
      SettlePost (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm sink (tx.serialize L c) post :=
  settleEpoch_dispatch_spl_burn parse c1 c2 c3 c4 c5 guards geo
    (complete_settleCore (verifiedRewardDbTrace_preserves_inv initial trace) active reads request)
    len op mode handler staging

/-- Trace-composed constructive settlement with wsol sink and derived bucket bounds. -/
theorem verifiedRewardDbTrace_settleEpoch_liveness_wsol_sink {authPda epKey : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {n : UInt64} {au tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (initial : CompleteRewardDbInv authPda L₀ c₀) (trace : VerifiedRewardDbTrace authPda L₀ c₀ L c)
    (active : L.activeEpoch? = some epKey) (reads : RewardDbReadback L c view (tx.serialize L c))
    (request : VerifiedSettleRequest (tx.serialize L c)
      (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm tp)
    (parse : parseIxOnly ACC_MEM_LO (tx.serialize L c) = .ok (n, (view L.cfgKey), ix, pid) (tx.serialize L c))
    (c1 : AccountView.nextCursor (view L.cfgKey) (tx.serialize L c) = .ok (view epKey) (tx.serialize L c))
    (c2 : AccountView.nextCursor (view epKey) (tx.serialize L c) = .ok au (tx.serialize L c))
    (c3 : AccountView.nextCursor au (tx.serialize L c) = .ok (view L.targetEscrowKey) (tx.serialize L c))
    (c4 : AccountView.nextCursor (view L.targetEscrowKey) (tx.serialize L c) = .ok tm (tx.serialize L c))
    (c5 : AccountView.nextCursor tm (tx.serialize L c) = .ok tp (tx.serialize L c))
    (guards : SettleGuards (tx.serialize L c) n (view L.cfgKey) (view epKey) au (view L.targetEscrowKey) tm tp pid)
    (geo : GeoS (view L.cfgKey) (view epKey) au (view L.targetEscrowKey) tm tp sink)
    (len : decide (ix.len ≥ 1) = true) (op : (tx.serialize L c).readU8 ix.ptr = 3)
    (positive : 0 < ((tx.serialize L c).readU64 ((view epKey).dataPtr + EpochOff.totalBids)).toNat)
    (mode : (tx.serialize L c).readU8 ((view L.cfgKey).dataPtr + RewOff.burnMode) ≠ 0)
    (native : (tx.serialize L c).readU32 ((view L.targetEscrowKey).dataPtr + 109) ≠ 0)
    (handler : (tx.serialize L c).cpiHandler = defaultCpiHandler)
    (staging : ∀ z : SvmState, StackRoom z 457 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = (tx.serialize L c).mem x) → TailMeta (tx.serialize L c) z →
      Nonempty (NativeSyscallStage (tx.serialize L c) z n (view L.cfgKey) (view epKey)
        (view L.targetEscrowKey) tm tp au sink
        ((tx.serialize L c).readU64 ((view epKey).dataPtr + EpochOff.totalBids))
        ((tx.serialize L c).readU8 ((view L.cfgKey).dataPtr + RewOff.pdaBump)))) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post ∧
      SettlePostNative (view L.cfgKey) (view epKey) (view L.targetEscrowKey) tm sink (tx.serialize L c) post :=
  settleEpoch_dispatch_wsol_sink parse c1 c2 c3 c4 c5 guards geo
    (complete_settleCore (verifiedRewardDbTrace_preserves_inv initial trace) active reads request)
    len op positive mode native handler staging

/-- The complete trace supplies claim counters and solvency to compiled claim execution. -/
theorem verifiedRewardDbTrace_claimQuote_liveness {authPda : Pubkey}
    {L₀ L : RewardDbLayout} {c₀ c : AccountDb} {tx : RewardDbTxn}
    {view : Pubkey → AccountView} {ep rc bd au dt qm tp : AccountView}
    {before after : List (AccountView × List AccountView)} {pre rest : List AccountView}
    (initial : CompleteRewardDbInv authPda L₀ c₀) (trace : VerifiedRewardDbTrace authPda L₀ c₀ L c)
    (reads : RewardDbReadback L c view (tx.serialize L c)) (cfgMeta : (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey)
    (inputs : CompiledClaimInput (tx.serialize L c) (L.atViews view) ep rc bd au dt qm tp before after pre rest) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post ∧
      tx.Succeeds L c (commitTx c tx.metas tx.signers post) ∧
      tx.execute L c = commitTx c tx.metas tx.signers post ∧
      ClaimPost (view L.cfgKey) ep rc bd (view L.quoteVaultKey) dt (tx.serialize L c) post :=
  (verifiedRewardDbTrace_preserves_inv initial trace).claimQuote_liveness reads cfgMeta inputs

end Percolator.Verify.AbstractRewardAccountLiveness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardAccountLiveness."
