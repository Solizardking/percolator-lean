import Percolator.Verify.TypedRewardCompiledTrace
import LeanSVM.Verify.DispatchFrameTactic
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.CpiStaging
/-!
Compiled start and bid execution decomposition. The start result reuses the public
resolved-market accounting theorem. The bid result exposes the actual measured transfer
and the two final accounting stores, independently of any accounting certificate.
-/
namespace Percolator.Verify.AbstractRewardFullTrace
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardModuleSpecs
open Percolator.Verify.AbstractRewardTraceInv
open Percolator.Verify.TypedRewardCompiledTrace
theorem compiled_start_tail_accounting (s s' : SvmState) (entryCfg : AccountView)
    (entry : DispatchAt ACC_MEM_LO s entryCfg 1)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () s') :
    ∃ (n : UInt64) (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg
        percProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (stTail : SvmState) (pulled : UInt64),
      let mktIsLive := decide (readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr percProg)) &&
        s.readU64 (mkt + ABI.accDataLenOffset) == MktOff.size &&
        s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET
      let mktStatus := if mktIsLive then s.readU8 (dataPtr mkt + MktOff.status) else 0
      let mktTerminal := !mktIsLive || mktStatus == STATUS_RESOLVED
      let availMkt := if mktIsLive then s.readU64 (dataPtr mkt + MktOff.rewardAccrued) else 0
      let totalPot := stTail.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
      let minBatch := stTail.readU64 (dataPtr cfg + RewOff.minBatchQuote)
      parseIxOnly ACC_MEM_LO s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok epochAcc s ∧ nextCursor epochAcc s = .ok dex s ∧
      nextCursor dex s = .ok mkt s ∧ nextCursor mkt s = .ok rewAuthPda s ∧
      nextCursor rewAuthPda s = .ok quoteMint s ∧ nextCursor quoteMint s = .ok dexVault s ∧
      nextCursor dexVault s = .ok quoteVault s ∧ nextCursor quoteVault s = .ok quoteTokProg s ∧
      nextCursor quoteTokProg s = .ok percProg s ∧
      (availMkt = 0 → stTail = s ∧ pulled = 0) ∧
      (0 < availMkt →
        pulled = stTail.readU64 (dataPtr quoteVault + 64) - s.readU64 (dataPtr quoteVault + 64)) ∧
      startEpochTail cfg epochAcc mktTerminal pulled stTail = .ok () s' ∧
      (StackRoom stTail 57 →
        ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat →
        ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat →
        (dataPtr cfg).toNat + 400 < 2 ^ 64 →
        (dataPtr epochAcc).toNat + 112 < 2 ^ 64 →
        spansDisjoint (dataPtr cfg) 400 (dataPtr epochAcc) 112 →
        (totalPot ≥ minBatch ∨ (mktTerminal = true ∧ 0 < totalPot)) ∧
        (totalPot < minBatch → mktTerminal = true ∧ 0 < totalPot) ∧
        s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = s'.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
        s'.readU64 (dataPtr cfg + RewOff.activeQuote) + s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) =
          totalPot ∧
        (mktTerminal = true ∧ (totalPot < minBatch ∨ totalPot = 1) →
          0 < totalPot ∧
          s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = totalPot ∧
          s'.readU64 (dataPtr cfg + RewOff.activeQuote) = totalPot ∧
          s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0 ∧
          s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧
          ∀ B : Nat, 0 < B →
            epochQuotePaidNat totalPot.toNat B 0 = totalPot.toNat ∧
            epochRolloverNat totalPot.toNat B 0 = 0)) := by
  exact rewardModule_startEpoch_resolved_submin_clears ACC_MEM_LO s s'
    ((compiled_start_iff entry).mp run)
/-- The runtime continuation after receipt initialization or receipt validation. -/
def bidCreditTail (cfg ep rc bidder src esc mint tok : AccountView) (amount epId : UInt64) :
    SolanaM Unit := do
  let preBal ← loadU64 esc.dataPtr 64
  let dec ← loadU8 cfg.dataPtr RewOff.targetDecimals
  tokenTransferChecked tok src mint esc bidder amount dec
  let postBal ← loadU64 esc.dataPtr 64
  let received ← checkedSub64 postBal preBal Err.arithmeticOverflow
  SolanaM.require (received > 0) PErr.invalidParams
  let newTot ← checkedAdd64 (← loadU64 ep.dataPtr EpochOff.totalBids) received
  let virt ← loadU64 ep.dataPtr EpochOff.virtBids
  let _ ← checkedAdd64 newTot virt
  let newRec ← checkedAdd64 (← loadU64 rc.dataPtr BidOff.amount) received
  storeU64 ep.dataPtr EpochOff.totalBids newTot
  storeU64 rc.dataPtr BidOff.amount newRec
  log64 EVT_SUBMIT_BID epId received newRec newTot
/-- Exact measured credit and final stores of the shared bid continuation. -/
theorem bidCreditTail_spec {s t : SvmState} {cfg ep rc bidder src esc mint tok : AccountView}
    {amount epId : UInt64}
    (run : bidCreditTail cfg ep rc bidder src esc mint tok amount epId s = .ok () t) :
    ∃ post : SvmState, ∃ received newTot newRec : UInt64,
      tokenTransferChecked tok src mint esc bidder amount
          (s.readU8 (cfg.dataPtr + RewOff.targetDecimals)) s = .ok () post ∧
      received.toNat = (splBalance post esc).toNat - (splBalance s esc).toNat ∧
      0 < received.toNat ∧
      newTot.toNat = (post.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat + received.toNat ∧
      newRec.toNat = (post.readU64 (rc.dataPtr + BidOff.amount)).toNat + received.toNat ∧
      newTot.toNat + (post.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64 ∧
      t.mem = ((post.writeU64 (ep.dataPtr + EpochOff.totalBids) newTot).writeU64
        (rc.dataPtr + BidOff.amount) newRec).mem := by
  unfold bidCreditTail at run
  svm_symexec run 2
  obtain ⟨value, post, transfer, run⟩ := SymExec.step_bind run
  cases value
  svm_symexec run
  let received := post.readU64 (esc.dataPtr + 64) - s.readU64 (esc.dataPtr + 64)
  exact ⟨post, received, post.readU64 (ep.dataPtr + EpochOff.totalBids) + received,
    post.readU64 (rc.dataPtr + BidOff.amount) + received,
    transfer, u64_sub_toNat_noWrap hsub, UInt64.lt_iff_toNat_lt.mp hreq,
    u64_add_toNat_noWrap hadd, u64_add_toNat_noWrap hadd_2, hadd_1, by rw [hlog_1, hpost₂, hpost₁]⟩
/-- Both compiled receipt branches credit the measured delta, with no fixed-transfer-amount assumption. -/
theorem compiled_bid_measured_credit {s t : SvmState} {cfg : AccountView}
    (entry : DispatchAt ACC_MEM_LO s cfg 2)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    ∃ (ep rc bidder src esc mint tok : AccountView) (amount : UInt64)
      (before post : SvmState) (received newTot newRec : UInt64),
      tokenTransferChecked tok src mint esc bidder amount
        (before.readU8 (cfg.dataPtr + RewOff.targetDecimals)) before = .ok () post ∧
      received.toNat = (splBalance post esc).toNat - (splBalance before esc).toNat ∧
      0 < received.toNat ∧
      newTot.toNat = (post.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat + received.toNat ∧
      newRec.toNat = (post.readU64 (rc.dataPtr + BidOff.amount)).toNat + received.toNat ∧
      newTot.toNat + (post.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64 ∧
      t.mem = ((post.writeU64 (ep.dataPtr + EpochOff.totalBids) newTot).writeU64
        (rc.dataPtr + BidOff.amount) newRec).mem := by
  have h := (compiled_bid_iff entry).mp run
  unfold handleSubmitBid checkRewardCfg checkEpochAcc at h
  simp only [bind_assoc] at h
  svm_symexec h
  cases entry.parse.symm.trans hparse
  obtain ⟨slot, z, clock, h⟩ := SymExec.step_bind h
  svm_symexec h
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · iterate 8 obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
    exact ⟨_, _, _, _, _, _, _, _, _, bidCreditTail_spec h⟩
  · iterate 9 obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
    exact ⟨_, _, _, _, _, _, _, _, _, bidCreditTail_spec h⟩
/-- The accounting projection uses the runtime epoch offsets, including the two claim counters. -/
svm_struct StartEpochWords where
  settled : u8 @ 4
  quotePot : u64 @ 48
  virtBids : u64 @ 56
  totalBids : u64 @ 64
  quotePaid : u64 @ 72
  claimedQuote : u64 @ 96
  claimedBids : u64 @ 104
/-- The exact suffix of `startEpochTail`, after its arithmetic and clock calls. -/
def startEpochStores (cfg ep : AccountView) (slot endSlot newId pot roll virt : UInt64) :
    SolanaM Unit := do
  zeroWords ep.dataPtr 0 (EpochOff.size >>> 3)
  storeU32 ep.dataPtr EpochOff.magic MAGIC_EPOCH
  storeU8 ep.dataPtr EpochOff.settled 0
  pubkeyCopy (ep.dataPtr + EpochOff.cfg) cfg.keyPtr
  storeU64 ep.dataPtr EpochOff.epochId newId
  storeU64 ep.dataPtr EpochOff.quotePot pot
  storeU64 ep.dataPtr EpochOff.virtBids virt
  storeU64 ep.dataPtr EpochOff.startSlot slot
  storeU64 ep.dataPtr EpochOff.endSlot endSlot
  pubkeyCopy (cfg.dataPtr + RewOff.activeEpochAcc) ep.keyPtr
  storeU64 cfg.dataPtr RewOff.activeEpochId newId
  storeU64 cfg.dataPtr RewOff.activeQuote pot
  storeU64 cfg.dataPtr RewOff.rolloverQuote roll
  log64 EVT_EPOCH_START newId pot virt endSlot
/-- Start writes establish all epoch counters and preserve the pending-claims bucket exactly. -/
theorem startEpochStores_accounting {s t : SvmState} {cfg ep : AccountView}
    {slot endSlot newId pot roll virt : UInt64}
    (cfgValid : SpanValid cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (separate : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112)
    (run : startEpochStores cfg ep slot endSlot newId pot roll virt s = .ok () t) :
    readEpoch t ep [] = ⟨pot.toNat, 0, virt.toNat, 0, 0, 0, []⟩ ∧
    t.readU8 (ep.dataPtr + EpochOff.settled) = 0 ∧
    t.readU64 (cfg.dataPtr + RewOff.activeQuote) = pot ∧
    t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) = roll ∧
    t.readU64 (cfg.dataPtr + RewOff.pendingClaims) = s.readU64 (cfg.dataPtr + RewOff.pendingClaims) := by
  unfold startEpochStores at run
  svm_symexec run
  have cleared := StartEpochWords.zeroWords_read ep.dataPtr epValid hzero
  have act := cfgValid.field_noWrap (off := RewOff.activeQuote) (w := 8) (by decide)
  have rollW := cfgValid.field_noWrap (off := RewOff.rolloverQuote) (w := 8) (by decide)
  have hts : ∀ p, t.readU64 p = s₁₃.readU64 p := fun _ => readU64_eq_of_mem_eq fun _ _ => congrFun hlog_1 _
  refine ⟨?_, by svm_pres_close, ?_, ?_, by svm_pres_close⟩
  · unfold readEpoch
    rw [show t.readU64 (ep.dataPtr + EpochOff.quotePot) = pot by svm_pres_close,
      show t.readU64 (ep.dataPtr + EpochOff.virtBids) = virt by svm_pres_close,
      show t.readU64 (ep.dataPtr + EpochOff.totalBids) = 0 from
        (by svm_pres_close : t.readU64 _ = s₁.readU64 _).trans (congrArg StartEpochWords.totalBids cleared),
      show t.readU64 (ep.dataPtr + EpochOff.quotePaid) = 0 from
        (by svm_pres_close : t.readU64 _ = s₁.readU64 _).trans (congrArg StartEpochWords.quotePaid cleared),
      show t.readU64 (ep.dataPtr + EpochOff.claimedQuote) = 0 from
        (by svm_pres_close : t.readU64 _ = s₁.readU64 _).trans (congrArg StartEpochWords.claimedQuote cleared),
      show t.readU64 (ep.dataPtr + EpochOff.claimedBids) = 0 from
        (by svm_pres_close : t.readU64 _ = s₁.readU64 _).trans (congrArg StartEpochWords.claimedBids cleared)]
    rfl
  · rw [hts, hs₁₃, readU64_writeU64_disjoint_span _ _ _ _ rollW.2.1 act.2.1 (by
        unfold spansDisjoint
        rw [act.1, rollW.1]
        simp only [RewOff.activeQuote, RewOff.rolloverQuote]
        svm_disjoint_ptrs),
      hs₁₂, SvmState.readU64_writeU64_same]
  · rw [hts, hs₁₃, SvmState.readU64_writeU64_same]
/-- The start suffix writes only its new epoch, its cfg, and runtime stack scratch. -/
theorem startEpochStores_frame {s t : SvmState} {cfg ep : AccountView}
    {slot endSlot newId pot roll virt : UInt64}
    (cfgValid : SpanValid cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (run : startEpochStores cfg ep slot endSlot newId pot roll virt s = .ok () t) :
    MemStackOr s t (fun x => inSpan cfg.dataPtr 400 x ∨ inSpan ep.dataPtr 112 x) := by
  unfold startEpochStores at run
  svm_symexec run
  svm_pres_close
/-- The actual start tail stores `min (rollover + pulled) cap`, including terminal dust. -/
theorem startEpochTail_capped_accounting {s t : SvmState} {cfg ep : AccountView}
    {terminal : Bool} {pulled : UInt64}
    (cfgValid : SpanValid cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (separate : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112)
    (run : startEpochTail cfg ep terminal pulled s = .ok () t) :
    let available := (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + pulled.toNat
    let total := s.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + pulled
    let dust := terminal && (total < s.readU64 (cfg.dataPtr + RewOff.minBatchQuote) || total == 1)
    ∃ (cap : UInt64) (afterCap : SvmState) (virt : UInt64),
      maxEpochPotU64 (s.readU64 (cfg.dataPtr + RewOff.reserveRateE6)) s = .ok cap afterCap ∧
      (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat =
        min available (if dust then available else cap.toNat) ∧
      (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
        available - (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat ∧
      readEpoch t ep [] =
        ⟨(t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat, 0, virt.toNat, 0, 0, 0, []⟩ ∧
      t.readU8 (ep.dataPtr + EpochOff.settled) = 0 := by
  unfold startEpochTail at run
  svm_symexec run
  obtain ⟨cap, afterCap, capRun, run⟩ := SymExec.step_bind run
  let total := s.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + pulled
  let dust := terminal && (total < s.readU64 (cfg.dataPtr + RewOff.minBatchQuote) || total == 1)
  let pot : UInt64 := if dust || total ≤ cap then total else cap
  have totalNat := u64_add_toNat_noWrap hadd
  have potNat : pot.toNat = min total.toNat (if dust then total.toNat else cap.toNat) := by
    grind [UInt64.le_iff_toNat_le]
  have rollNat := u64_sub_toNat_noWrap (a := total) (b := pot) (potNat ▸ Nat.min_le_left _ _)
  rcases (do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨_, run⟩
  all_goals
    obtain ⟨virt, _, _, run⟩ := SymExec.step_bind run
    iterate 5 obtain ⟨_, _, _, run⟩ := SymExec.step_bind run
    obtain ⟨epoch, flag, active, rollover, _⟩ :=
      startEpochStores_accounting (pot := pot) (roll := total - pot) cfgValid epValid separate run
    refine ⟨cap, afterCap, virt, capRun, ?_, ?_, active.symm ▸ epoch, flag⟩
    · simpa only [active, total, dust, totalNat] using potNat
    · simpa only [active, rollover, total, totalNat] using rollNat
/-- The cap calculation touches only stack scratch and spends at most eight bytes. -/
theorem maxEpochPot_frame {r cap : UInt64} {s t : SvmState}
    (room : StackRoom s 8) (run : maxEpochPotU64 r s = .ok cap t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  unfold maxEpochPotU64 at run
  split at run
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
    exact ⟨SymExec.SymFrame.refl _ _, StackStep.refl _ _⟩
  · dsimp only at run
    split at run
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
      exact ⟨SymExec.SymFrame.refl _ _, StackStep.refl _ _⟩
    · svm_symexec run
      exact ⟨hframe, hstack⟩
/-- Virtual-bid arithmetic touches only stack scratch and spends at most eight bytes. -/
theorem computeVirtBids_frame {q r v : UInt64} {s t : SvmState}
    (room : StackRoom s 8) (run : computeVirtBidsU64 q r s = .ok v t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  unfold computeVirtBidsU64 at run
  split at run
  all_goals
    svm_symexec run
    exact ⟨hframe, hstack⟩
/-- The compiled clock reader preserves account memory and spends forty stack bytes. -/
theorem getSlot_frame {s t : SvmState} {v : UInt64}
    (room : StackRoom s 41) (run : getSlot s = .ok v t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 40 := by
  unfold getSlot at run
  svm_symexec run
  exact ⟨hframe.weaken_below (by
    intro x hx
    left
    have hi := s.stackSp.toNat_lt
    have hx := (SymExec.WSpan.iff_inSpanNat (by omega)).mp hx
    exact Nat.lt_of_lt_of_le hx.2 (by omega)), hstack⟩
end Percolator.Verify.AbstractRewardFullTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardFullTrace."
