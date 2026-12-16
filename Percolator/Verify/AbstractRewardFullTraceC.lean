import Percolator.Verify.AbstractRewardFullTraceB
namespace Percolator.Verify.AbstractRewardFullTrace
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardTraceInv
open Percolator.Verify.TypedRewardCompiledTrace
/-- Address-only separation for every previously settled epoch and its remaining receipts. -/
structure StartStoreGeometry (l : Layout) (ep : AccountView) : Prop where
  data : ∀ p ∈ l.settledEpochs,
    EpochReadsOutside (stackOrRegion (fun x => inSpan l.cfg.dataPtr 400 x ∨ inSpan ep.dataPtr 112 x))
      p.1 p.2
  flags : ∀ p ∈ l.settledEpochs,
    ReadOutside (stackOrRegion (fun x => inSpan l.cfg.dataPtr 400 x ∨ inSpan ep.dataPtr 112 x))
      (p.1.dataPtr + EpochOff.settled) 1
private theorem settledFrame_of {s t : SvmState} {l : Layout} {W : Ptr → Prop}
    (data : ∀ p ∈ l.settledEpochs, EpochReadsOutside (stackOrRegion W) p.1 p.2)
    (flags : ∀ p ∈ l.settledEpochs, ReadOutside (stackOrRegion W) (p.1.dataPtr + EpochOff.settled) 1)
    (frame : MemStackOr s t W) : SettledFrame l s t :=
  ⟨fun p hp => (data p hp).epoch_eq frame,
    fun p hp => frame _ ((flags p hp).disjoint _ ⟨Nat.le_refl _, by omega⟩)⟩
/-- The start stores preserve every tracked settled epoch, without bounding their number. -/
theorem startEpochStores_settled_frame {s t : SvmState} {l : Layout} {ep : AccountView}
    {slot endSlot newId pot roll virt : UInt64}
    (cfgValid : SpanValid l.cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (geometry : StartStoreGeometry l ep)
    (run : startEpochStores l.cfg ep slot endSlot newId pot roll virt s = .ok () t) :
    SettledFrame l s t :=
  settledFrame_of geometry.data geometry.flags (startEpochStores_frame cfgValid epValid run)
/-- Address and layout prerequisites for start, independent of its accounting result. -/
structure CompiledStartInput (s : SvmState) (l : Layout)
    (ep dex mkt auth mint vault tok prog : AccountView) where
  entry : DispatchAt ACC_MEM_LO s l.cfg 1
  inactive : l.activeEpoch = none
  room : StackRoom s 745
  c1 : nextCursor l.cfg s = .ok ep s
  c2 : nextCursor ep s = .ok dex s
  c3 : nextCursor dex s = .ok mkt s
  c4 : nextCursor mkt s = .ok auth s
  c5 : nextCursor auth s = .ok mint s
  c6 : nextCursor mint s = .ok vault s
  c7 : nextCursor vault s = .ok l.quoteVault s
  c8 : nextCursor l.quoteVault s = .ok tok s
  c9 : nextCursor tok s = .ok prog s
  cfgValid : SpanValid l.cfg.dataPtr 400
  epValid : SpanValid ep.dataPtr 112
  separate : spansDisjoint l.cfg.dataPtr 400 ep.dataPtr 112
  stores : StartStoreGeometry l ep
  quote : ReadOutside
    (stackOrRegion (fun x => inSpan l.cfg.dataPtr 400 x ∨ inSpan ep.dataPtr 112 x))
    (l.quoteVault.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
  mems : ∀ a ∈ [dex, mkt, auth, mint, vault, l.quoteVault, tok], WireAuto.CpiBufAuto.inAccMem a 88
  limits : ∀ a ∈ [dex, mkt, auth, mint, vault, l.quoteVault, tok],
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  rollover : ReadOutside
    (stackOrRegion (rewardCpiRegion s [dex, mkt, auth, mint, vault, l.quoteVault, tok]))
    (l.cfg.dataPtr + RewOff.rolloverQuote) 8
  pending : ReadOutside
    (stackOrRegion (rewardCpiRegion s [dex, mkt, auth, mint, vault, l.quoteVault, tok]))
    (l.cfg.dataPtr + RewOff.pendingClaims) 8
  epochs : ∀ p ∈ l.settledEpochs, EpochReadsOutside
    (stackOrRegion (rewardCpiRegion s [dex, mkt, auth, mint, vault, l.quoteVault, tok])) p.1 p.2
  flags : ∀ p ∈ l.settledEpochs, ReadOutside
    (stackOrRegion (rewardCpiRegion s [dex, mkt, auth, mint, vault, l.quoteVault, tok]))
    (p.1.dataPtr + EpochOff.settled) 1
/-- Start's effect is extracted from the actual compiled prefix, CPI wire, and suffix stores. -/
theorem compiled_start_discharge {s t : SvmState} {l : Layout}
    {ep dex mkt auth mint vault tok prog : AccountView}
    (inputs : CompiledStartInput s l ep dex mkt auth mint vault tok prog)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    RewardChainStep l s (l.start ep) t := by
  have key : ∀ {z : SvmState} {pulled : UInt64} {terminal : Bool},
      startEpochTail l.cfg ep terminal pulled z = .ok () t → StackRoom z 57 →
      MemStackOr s z (rewardCpiRegion s [dex, mkt, auth, mint, vault, l.quoteVault, tok]) →
      (splBalance z l.quoteVault).toNat = (splBalance s l.quoteVault).toNat + pulled.toNat →
      RewardChainStep l s (l.start ep) t := by
    intro z pulled terminal tail room front credit
    obtain ⟨cap, afterCap, virt, _, pot, roll, epoch, flag⟩ :=
      startEpochTail_capped_accounting inputs.cfgValid inputs.epValid inputs.separate tail
    obtain ⟨tailFrame, tailPending⟩ :=
      startEpochTail_framed room inputs.cfgValid inputs.epValid inputs.separate tail
    have tailOld := settledFrame_of inputs.stores.data inputs.stores.flags tailFrame
    have old := settledFrame_of inputs.epochs inputs.flags front
    rw [inputs.rollover.read64 front] at pot roll
    exact .start ACC_MEM_LO inputs.entry run ⟨pulled.toNat, _, virt.toNat, inputs.inactive,
      ⟨fun p hp => (tailOld.data p hp).trans (old.data p hp),
        fun p hp => (tailOld.flag p hp).trans (old.flag p hp)⟩,
      (congrArg UInt64.toNat (inputs.quote.read64 tailFrame)).trans credit, pot, roll,
      tailPending.trans (inputs.pending.read64 front), epoch, flag⟩
  have h := (compiled_start_iff inputs.entry).mp run
  unfold handleStartEpoch checkRewardCfg at h
  simp only [bind_assoc] at h
  svm_symexec h
  cases inputs.entry.parse.symm.trans hparse
  cases inputs.c1.symm.trans hcursor
  cases inputs.c2.symm.trans hcursor_1
  cases inputs.c3.symm.trans hcursor_2
  cases inputs.c4.symm.trans hcursor_3
  cases inputs.c5.symm.trans hcursor_4
  cases inputs.c6.symm.trans hcursor_5
  cases inputs.c7.symm.trans hcursor_6
  cases inputs.c8.symm.trans hcursor_7
  cases inputs.c9.symm.trans hcursor_8
  have room := inputs.room
  rcases (do_ite_ok_iff ..).mp h with ⟨live, h⟩ | ⟨closed, h⟩
  · svm_symexec h
    rcases (do_ite_ok_iff ..).mp h with ⟨magic, h⟩ | ⟨tombstone, h⟩
    · svm_symexec h
      rcases (do_ite_ok_iff ..).mp h with ⟨accrued, h⟩ | ⟨empty, h⟩
      · svm_symexec h 10
        obtain ⟨_, z, claim, h⟩ := SymExec.step_bind h
        svm_symexec h 2
        have prepRoom := hstack.room_after room
        obtain ⟨front, spent⟩ := cpiClaimReward_frame (prepRoom.mono (by decide)) inputs.mems
          (by svm_pres_close) inputs.limits (by
            congr 1
            all_goals svm_pres_close) claim
        refine key h (spent.1.room_after prepRoom) front ?_
        unfold splBalance SPL_TOKEN_AMOUNT_OFF
        rw [u64_sub_toNat_noWrap hsub]
        omega
      · exact key h (room.mono (by decide)) (MemStackOr.refl _ _) (by simp)
    · svm_symexec h
      exact key h (room.mono (by decide)) (MemStackOr.refl _ _) (by simp)
  · svm_symexec h
    exact key h (room.mono (by decide)) (MemStackOr.refl _ _) (by simp)
svm_struct BidReceiptWords where
  amount : u64 @ 112
def bidStoresRegion (ep rc : AccountView) (x : Ptr) : Prop :=
  inSpan (ep.dataPtr + EpochOff.totalBids) 8 x ∨ inSpan (rc.dataPtr + BidOff.amount) 8 x
def bidWrites (s : SvmState) (ep rc bidder src esc mint : AccountView) (x : Ptr) : Prop :=
  inSpan rc.dataPtr 120 x ∨ rewardCpiRegion s [src, mint, esc, bidder] x ∨ bidStoresRegion ep rc x
def bidNextReceipts (s : SvmState) (l : Layout) (rc : AccountView) : List AccountView :=
  if s.readU32 (rc.dataPtr + BidOff.magic) = 0 then rc :: l.activeReceipts else l.activeReceipts
/-- Address-only separation for the accounting fields that a bid must preserve. -/
structure BidStoreGeometry (W : Ptr → Prop) (l : Layout) (ep rc : AccountView) : Prop where
  activeQuote : ReadOutside W (l.cfg.dataPtr + RewOff.activeQuote) 8
  rollover : ReadOutside W (l.cfg.dataPtr + RewOff.rolloverQuote) 8
  pending : ReadOutside W (l.cfg.dataPtr + RewOff.pendingClaims) 8
  quote : ReadOutside W (l.quoteVault.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
  pot : ReadOutside W (ep.dataPtr + EpochOff.quotePot) 8
  virt : ReadOutside W (ep.dataPtr + EpochOff.virtBids) 8
  paid : ReadOutside W (ep.dataPtr + EpochOff.quotePaid) 8
  claimedBids : ReadOutside W (ep.dataPtr + EpochOff.claimedBids) 8
  claimedQuote : ReadOutside W (ep.dataPtr + EpochOff.claimedQuote) 8
  flag : ReadOutside W (ep.dataPtr + EpochOff.settled) 1
  epochs : ∀ p ∈ l.settledEpochs, EpochReadsOutside W p.1 p.2
  flags : ∀ p ∈ l.settledEpochs, ReadOutside W (p.1.dataPtr + EpochOff.settled) 1
  receipts : ∀ r ∈ l.activeReceipts, r ≠ rc → ReadOutside W (r.dataPtr + BidOff.amount) 8
/-- Bid prerequisites contain account geometry and receipt membership, without an effect certificate. -/
structure CompiledBidInput (s : SvmState) (l : Layout)
    (ep rc bidder src mint tok : AccountView) where
  entry : DispatchAt ACC_MEM_LO s l.cfg 2
  active : l.activeEpoch = some ep
  c1 : nextCursor l.cfg s = .ok ep s
  c2 : nextCursor ep s = .ok rc s
  c3 : nextCursor rc s = .ok bidder s
  c4 : nextCursor bidder s = .ok src s
  c5 : nextCursor src s = .ok l.targetEscrow s
  c6 : nextCursor l.targetEscrow s = .ok mint s
  c7 : nextCursor mint s = .ok tok s
  room : StackRoom s 417
  epValid : SpanValid ep.dataPtr 112
  rcValid : SpanValid rc.dataPtr 120
  separate : spansDisjoint ep.dataPtr 112 rc.dataPtr 120
  fresh : s.readU32 (rc.dataPtr + BidOff.magic) = 0 → rc ∉ l.activeReceipts
  topup : s.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_BID →
    ∃ pre post, l.activeReceipts = pre ++ rc :: post ∧ rc ∉ pre ++ post
  mems : ∀ a ∈ [src, mint, l.targetEscrow, bidder], WireAuto.CpiBufAuto.inAccMem a 88
  limits : ∀ a ∈ [src, mint, l.targetEscrow, bidder],
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  headers : ∀ a ∈ [src, mint, l.targetEscrow, bidder],
    ReadOutside (stackOrRegion (inSpan rc.dataPtr 120)) (a + ABI.accDataLenOffset) 8
  escrowPrefix : ReadOutside (stackOrRegion (inSpan rc.dataPtr 120))
    (l.targetEscrow.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
  escrowStores : ReadOutside (bidStoresRegion ep rc) (l.targetEscrow.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
  total : ReadOutside (stackOrRegion (fun x => inSpan rc.dataPtr 120 x ∨
    rewardCpiRegion s [src, mint, l.targetEscrow, bidder] x)) (ep.dataPtr + EpochOff.totalBids) 8
  receipt : ReadOutside (stackOrRegion (rewardCpiRegion s [src, mint, l.targetEscrow, bidder]))
    (rc.dataPtr + BidOff.amount) 8
  stores : BidStoreGeometry (stackOrRegion (bidWrites s ep rc bidder src l.targetEscrow mint)) l ep rc
/-- Both receipt branches yield a chain step from the measured compiled transfer and its two stores. -/
theorem compiled_bid_discharge {s t : SvmState} {l : Layout}
    {ep rc bidder src mint tok : AccountView}
    (inputs : CompiledBidInput s l ep rc bidder src mint tok)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    RewardChainStep l s { l with activeReceipts := bidNextReceipts s l rc } t := by
  have rcValid := inputs.rcValid
  have key : ∀ {amount epId : UInt64} {z : SvmState},
      bidCreditTail l.cfg ep rc bidder src l.targetEscrow mint tok amount epId z = .ok () t →
      MemStackOr s z (inSpan rc.dataPtr 120) → StackRoom z 377 →
      ((s.readU32 (rc.dataPtr + BidOff.magic) = 0 ∧ z.readU64 (rc.dataPtr + BidOff.amount) = 0) ∨
        (s.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_BID ∧
          z.readU64 (rc.dataPtr + BidOff.amount) = s.readU64 (rc.dataPtr + BidOff.amount))) →
      RewardChainStep l s { l with activeReceipts := bidNextReceipts s l rc } t := by
    intro amount epId z tail prefixFrame zRoom branch
    obtain ⟨post, received, newTot, newRec, transfer, delta, positive, total, receipt, _, finalMem⟩ :=
      bidCreditTail_spec tail
    have epValid := inputs.epValid
    have separate := inputs.separate
    have epF := (epValid.field_noWrap (off := EpochOff.totalBids) (w := 8) (by decide)).2.1
    have rcF := (rcValid.field_noWrap (off := BidOff.amount) (w := 8) (by decide)).2.1
    have hmem : memEqOutside t.mem ((post.writeU64 (ep.dataPtr + EpochOff.totalBids) newTot).writeU64
        (rc.dataPtr + BidOff.amount) newRec).mem (inSpan 0 0) := fun _ _ => congrFun finalMem _
    have hEq : t.readU64 (ep.dataPtr + EpochOff.totalBids) = newTot ∧
        t.readU64 (rc.dataPtr + BidOff.amount) = newRec := by
      simp only [EpochOff.totalBids, BidOff.amount] at *
      exact ⟨by svm_raw_read, by svm_raw_read⟩
    have stores : memEqOutside t.mem post.mem (bidStoresRegion ep rc) := fun x hx => by
      rw [congrFun finalMem x,
        mem_writeU64_outside_span _ _ _ _ rcF (fun h => hx (Or.inr h)),
        mem_writeU64_outside_span _ _ _ _ epF (fun h => hx (Or.inl h))]
    have cpiFrame := bidTransfer_frame zRoom inputs.mems
      (fun a ha => (inputs.headers a ha).read64 prefixFrame) inputs.limits transfer
    have front := prefixFrame.trans cpiFrame
    have frame : MemStackOr s t (bidWrites s ep rc bidder src l.targetEscrow mint) := fun x hx =>
      (stores x fun h => hx (Or.inr (Or.inr (Or.inr h)))).trans
        (front x fun h => hx (h.elim Or.inl fun r => Or.inr (r.elim Or.inl fun b => Or.inr (Or.inl b))))
    rw [← hEq.1, inputs.total.read64 front] at total
    rw [← hEq.2, inputs.receipt.read64 cpiFrame] at receipt
    have escrow : (splBalance t l.targetEscrow).toNat = (splBalance s l.targetEscrow).toNat + received.toNat := by
      simp only [splBalance, inputs.escrowStores.read64 stores, inputs.escrowPrefix.read64 prefixFrame] at delta ⊢
      omega
    have edit : ReceiptEdit s t received.toNat l.activeReceipts (bidNextReceipts s l rc) := by
      rcases branch with ⟨magic, zero⟩ | ⟨magic, previous⟩
      · have fresh := inputs.fresh magic
        rw [bidNextReceipts, ite_eq_left magic]
        refine ReceiptEdit.fresh _ _ magic fresh (by simpa only [zero, UInt64.toNat_zero, Nat.zero_add] using receipt)
          fun r hr => (inputs.stores.receipts r hr fun eq => fresh (eq ▸ hr)).read64 frame
      · obtain ⟨pre, rest, split, unique⟩ := inputs.topup magic
        have nonzero : s.readU32 (rc.dataPtr + BidOff.magic) ≠ 0 := magic ▸ by decide
        rw [bidNextReceipts, ite_eq_right nonzero, split]
        refine ReceiptEdit.topup pre rest rc magic (by simpa only [previous] using receipt) fun r hr => ?_
        have member : r ∈ l.activeReceipts := split ▸ List.mem_append.mpr
          ((List.mem_append.mp hr).elim Or.inl fun h => Or.inr (List.mem_cons_of_mem _ h))
        exact (inputs.stores.receipts r member fun eq => unique (eq ▸ hr)).read64 frame
    refine .bid ACC_MEM_LO inputs.entry run ⟨received.toNat, positive, inputs.active, edit,
      settledFrame_of inputs.stores.epochs inputs.stores.flags frame,
      inputs.stores.quote.read64 frame, escrow, inputs.stores.activeQuote.read64 frame,
      inputs.stores.rollover.read64 frame, inputs.stores.pending.read64 frame, ?_, ?_⟩
    · unfold readEpoch
      rw [inputs.stores.pot.read64 frame, inputs.stores.virt.read64 frame,
        inputs.stores.paid.read64 frame, inputs.stores.claimedBids.read64 frame,
        inputs.stores.claimedQuote.read64 frame, total]
    · exact frame _ (inputs.stores.flag.disjoint _ ⟨Nat.le_refl _, by omega⟩)
  have h := (compiled_bid_iff inputs.entry).mp run
  unfold handleSubmitBid checkRewardCfg checkEpochAcc at h
  simp only [bind_assoc] at h
  svm_symexec h
  cases inputs.entry.parse.symm.trans hparse
  cases inputs.c1.symm.trans hcursor
  cases inputs.c2.symm.trans hcursor_1
  cases inputs.c3.symm.trans hcursor_2
  cases inputs.c4.symm.trans hcursor_3
  cases inputs.c5.symm.trans hcursor_4
  cases inputs.c6.symm.trans hcursor_5
  cases inputs.c7.symm.trans hcursor_6
  have room := inputs.room
  obtain ⟨slot, clockState, clock, h⟩ := SymExec.step_bind h
  obtain ⟨clockFrame, clockStack⟩ := getSlot_frame (room.mono (by decide)) clock
  have afterRoom : StackRoom clockState 377 := clockStack.room_after room
  svm_symexec h
  have magicEq : clockState.readU32 (rc.dataPtr + BidOff.magic) =
      s.readU32 (rc.dataPtr + BidOff.magic) := by svm_pres_close
  rcases (do_ite_ok_iff ..).mp h with ⟨fresh, h⟩ | ⟨topup, h⟩
  · svm_symexec h 8
    have zero := congrArg BidReceiptWords.amount
      (BidReceiptWords.zeroWords_read rc.dataPtr rcValid hzero)
    exact key h (by svm_pres_close)
      ((by svm_pres_close : StackStep clockState clockState₆ 0).room_after afterRoom)
      (Or.inl ⟨magicEq ▸ eq_of_beq fresh, (by svm_pres_close : clockState₆.readU64 (rc.dataPtr + BidOff.amount) =
        clockState₁.readU64 (rc.dataPtr + BidOff.amount)).trans zero⟩)
  · svm_symexec h 9
    exact key h (by svm_pres_close) afterRoom
      (Or.inr ⟨magicEq.symm.trans (by assumption), by svm_pres_close⟩)
end Percolator.Verify.AbstractRewardFullTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardFullTrace."
