import Percolator.Verify.AbstractRewardTraceInvA
namespace Percolator.Verify.AbstractRewardTraceInv
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.RewardModule
open Percolator.Verify.AbstractRewardClaimExists
open Percolator.Verify.AbstractRewardClaimTail
open Percolator.Verify.AbstractRewardSettleAndTrace
private theorem amounts_congr {s t : SvmState} {xs : List AccountView}
    (frame : ∀ r ∈ xs, t.readU64 (r.dataPtr + BidOff.amount) = s.readU64 (r.dataPtr + BidOff.amount)) :
    xs.map (fun r => (t.readU64 (r.dataPtr + BidOff.amount)).toNat) =
      xs.map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat) :=
  List.map_congr_left fun r hr => congrArg UInt64.toNat (frame r hr)
theorem SettledFrame.liability {l : Layout} {s t : SvmState} (f : SettledFrame l s t) :
    l.liability t = l.liability s :=
  congrArg (fun es => (es.map Epoch.remaining).sum) (List.map_congr_left f.data : l.epochs t = l.epochs s)
private theorem SettledFrame.pres {l : Layout} {s t : SvmState} (f : SettledFrame l s t) (h : RewardTraceInv l s)
    (hp : t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims) = s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)) :
    (∀ p ∈ l.settledEpochs, (readEpoch t p.1 p.2).Inv ∧ t.readU8 (p.1.dataPtr + EpochOff.settled) = 1) ∧
      l.liability t ≤ (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat :=
  ⟨fun p hq => f.data p hq ▸ f.flag p hq ▸ h.epochs p hq, f.liability ▸ hp ▸ h.pendingBacking⟩
private theorem settle_readEpoch {l : Layout} {ep esc tm sink : AccountView} {s t : SvmState}
    (post : SettlePost l.cfg ep esc tm sink s t) (f : SettleFrame l ep s t) :
    readEpoch t ep l.activeReceipts =
      { readEpoch s ep l.activeReceipts with
        quotePaid := epochQuotePaidNat (readEpoch s ep l.activeReceipts).quotePot
          (readEpoch s ep l.activeReceipts).totalBids (readEpoch s ep l.activeReceipts).virtBids } := by
  unfold readEpoch
  rw [f.pot, f.total, f.virt, post.2.1, post.2.2.2.2.2.2.2.2.1,
    post.2.2.2.2.2.2.2.2.2.1, amounts_congr f.receipts]
/-- Exact arithmetic and receipt accounting for the layout-changing settlement. -/
theorem settle_preserves {l : Layout} {ep esc tm sink : AccountView} {s t : SvmState}
    (h : RewardTraceInv l s) (active : l.activeEpoch = some ep)
    (post : SettlePost l.cfg ep esc tm sink s t) (f : SettleFrame l ep s t) :
    RewardTraceInv (l.settle ep) t := by
  obtain ⟨pot, cb, cq, us⟩ := h.activeAccounting ep active
  have eq := settle_readEpoch post f
  let e := readEpoch s ep l.activeReceipts
  have paidLe := (epochQuotePaid_le_pot e.quotePot e.totalBids e.virtBids).1
  have ei : (readEpoch t ep l.activeReceipts).Inv := by
    rw [eq]
    have bound := (batch_solvency_all_bidders_claimable e.quotePot e.virtBids e.unclaimed).1
    rw [us] at bound
    exact ⟨rfl, (congrArg (· + _) cb).trans ((Nat.zero_add _).trans us),
      Nat.le_trans (Nat.le_of_eq ((congrArg (· + _) cq).trans (Nat.zero_add _))) bound⟩
  refine ⟨?_, fun _ ha => (by cases ha), fun _ ha => (by cases ha), fun _ ha => (by cases ha),
    fun _ => UInt64.toNat_inj.mp post.2.2.1, ?_, ?_⟩
  · dsimp only [Layout.settle]
    rw [post.2.2.1, post.2.2.2.1, post.2.2.2.2.1, f.quote]
    have q := h.quoteBacking
    dsimp only [e, readEpoch] at paidLe pot
    omega
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨ei, post.1⟩
    · exact f.old.data p hp ▸ f.old.flag p hp ▸ h.epochs p hp
  · change (readEpoch t ep l.activeReceipts).remaining + l.liability t ≤
      (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat
    rw [eq, f.old.liability, post.2.2.2.2.1]
    have old := h.pendingBacking
    dsimp only [Epoch.remaining, readEpoch] at cq ⊢
    omega
theorem start_preserves {l : Layout} {ep : AccountView} {s t : SvmState}
    (h : RewardTraceInv l s) (f : StartEffect l ep s t) : RewardTraceInv (l.start ep) t := by
  refine ⟨?_, fun a ha => ?_, fun | _, rfl => f.flag, fun a ha => ?_, fun ha => (by cases ha),
    (f.old.pres h f.pending).1, (f.old.pres h f.pending).2⟩
  · dsimp only [Layout.start]
    have q := h.quoteBacking
    have pot := f.pot
    rw [f.rollover, f.pending, f.quote]
    omega
  all_goals cases ha
  · exact Nat.le_trans (Nat.le_of_eq (congrArg Epoch.totalBids f.epoch)) (Nat.zero_le _)
  · dsimp only [Layout.start]
    rw [f.epoch]
    exact ⟨rfl, rfl, rfl, rfl⟩
private theorem ReceiptEdit.sum {s t : SvmState} {received : Nat} {rs rs' : List AccountView}
    (edit : ReceiptEdit s t received rs rs') :
    (rs'.map (fun r => (t.readU64 (r.dataPtr + BidOff.amount)).toNat)).sum =
      (rs.map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat)).sum + received := by
  cases edit with
  | fresh rs rc _ _ amount frame =>
    simp only [List.map_cons, List.sum_cons, amount, amounts_congr frame]
    omega
  | topup pre post rc _ amount frame =>
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, amount,
      amounts_congr fun r hr => frame r (List.mem_append_left _ hr),
      amounts_congr fun r hr => frame r (List.mem_append_right _ hr)]
    omega
theorem bid_preserves {l : Layout} {ep : AccountView} {rs : List AccountView} {s t : SvmState}
    (h : RewardTraceInv l s) (f : BidEffect l ep rs s t) :
    RewardTraceInv { l with activeReceipts := rs } t := by
  obtain ⟨pot, cb, cq, us⟩ := h.activeAccounting ep f.active
  refine ⟨?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun ha => (nomatch f.active.symm.trans ha),
    (f.old.pres h f.pending).1, (f.old.pres h f.pending).2⟩
  · dsimp only
    rw [f.activeQuote, f.rollover, f.pending, f.quote]
    exact h.quoteBacking
  all_goals cases ha.symm.trans f.active
  · change (readEpoch t ep rs).totalBids ≤ _
    rw [f.epoch, f.escrow]
    exact Nat.add_le_add_right (h.targetBacking ep f.active) _
  · exact f.flag.trans (h.activeOpen ep f.active)
  · change (readEpoch t ep rs).quotePot = _ ∧ _
    rw [f.epoch, f.activeQuote]
    exact ⟨pot, cb, cq, f.receipts.sum.trans (congrArg (· + f.received) us)⟩
/-- The invariant supplies the entire claim-and-dust arithmetic contract, including rollover fit. -/
private theorem RewardTraceInv.sweepIn {l : Layout} {s : SvmState} (h : RewardTraceInv l s)
    {ep rc : AccountView} {rs : List AccountView} (hp : (ep, rs) ∈ l.settledEpochs)
    (hrc : rc ∈ rs) (payout : UInt64)
    (pay : payout.toNat = (readEpoch s ep rs).payout
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat) :
    SweepIn s l.cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
      (s.readU64 (rc.dataPtr + BidOff.amount)) payout := by
  have bounds := h.claim_bounds hp (List.mem_map_of_mem hrc)
  have rem := h.epoch_backing hp
  have vault := h.quoteBacking
  have fit := (splBalance s l.quoteVault).toNat_lt
  dsimp only [readEpoch, Epoch.payout, Epoch.remaining] at bounds rem pay
  refine ⟨bounds.1, pay ▸ bounds.2.1, ?_, fun _ _ => by omega⟩
  rw [pay]
  split
  all_goals omega
section
variable {l : Layout} {s : SvmState} (h : RewardTraceInv l s)
    {ep rc bd au dt qm tp : AccountView} {rs : List AccountView}
    (epoch : (ep, rs) ∈ l.settledEpochs) (receipt : rc ∈ rs)
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (h0 : l.cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3)
    (h4 : au = accPtr ACC_MEM_LO accs 4) (h5 : l.quoteVault = accPtr ACC_MEM_LO accs 5)
    (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) l.cfg ep rc bd au l.quoteVault dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen))
    (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (s.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (denomFit : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
      (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64)
    (credit : (splBalance s dt).toNat + (readEpoch s ep rs).payout
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat < 2 ^ 64)
    (spl0 : ConstructiveAuto.TransferInputsGeneral s tp l.quoteVault qm dt au 0
      (s.readU8 (l.cfg.dataPtr + RewOff.quoteDecimals)))
    (base : s.cpiBaselineMem = none) (linked : s.linkedCalleeProgs = [])
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey s l.cfg.keyPtr)
      (s.readU8 (l.cfg.dataPtr + RewOff.pdaBump))) s.callerProgramId = pubkeyToBytes (accKey s au))
    (off : ConcreteIsOffCurvePda (accKey s au))
include h epoch receipt valid len h0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam denomFit credit spl0 base linked
  callerLen pda off
theorem handleClaimQuote_exists_from_inv_mem :
    ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧ ClaimPost l.cfg ep rc bd l.quoteVault dt s u ∧
      (∀ x, ¬ WclaimMem l.cfg ep rc bd l.quoteVault dt x → u.mem x = s.mem x) := by
  let b := (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
  let e := readEpoch s ep rs
  have bounds := h.claim_bounds epoch (List.mem_map_of_mem receipt)
  have formula (ha : 0 < b) (ht : 0 < e.totalBids) :
      floorMulDiv e.quotePot b
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) +
          s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat = e.payout b := by
    rw [u64_add_toNat_noWrap denomFit]
    unfold floorMulDiv Epoch.payout batchPayoutNat
    rw [ite_eq_right (show e.totalBids + e.virtBids ≠ 0 by omega)]
    rfl
  apply handleClaimQuote_exists_mem valid len h0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam
  · intro hz
    exact h.sweepIn epoch receipt 0 (by
      have bidBound : e.claimedBids + b ≤ e.totalBids := bounds.1
      dsimp only [e, b, readEpoch] at bidBound hz
      have b0 : (s.readU64 (rc.dataPtr + BidOff.amount)).toNat = 0 := by omega
      simp [Epoch.payout, b0, batchPayoutNat])
  · exact fun ha ht => ⟨denomFit, Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_of_eq (formula ha ht)) bounds.2.2.2) (splBalance s l.quoteVault).toNat_lt⟩
  · exact fun r ha ht hr => h.sweepIn epoch receipt r (hr.trans (formula ha ht))
  · intro r ha ht hr _
    have pay : r.toNat = e.payout b := hr.trans (formula ha ht)
    exact ⟨base, linked, callerLen, pay ▸ bounds.2.1, pay ▸ bounds.2.2.1,
      spl0.reamount (pay ▸ bounds.2.2.2) (pay ▸ credit), pda, off⟩
/-- Constructive claim liveness from memory-linked receipt accounting, with no single-epoch
vault equality assumption. Unsolicited quote surplus is therefore permitted. -/
theorem handleClaimQuote_exists_from_inv :
    ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧ ClaimPost l.cfg ep rc bd l.quoteVault dt s u :=
  let ⟨u, hRun, hPost, _⟩ := handleClaimQuote_exists_from_inv_mem h epoch receipt valid len
    h0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam denomFit credit spl0 base linked callerLen pda off
  ⟨u, hRun, hPost⟩
end
structure InitEffect (l : Layout) (t : SvmState) : Prop where
  active : t.readU64 (l.cfg.dataPtr + RewOff.activeQuote) = 0
  rollover : t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote) = 0
  pending : t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims) = 0
def Layout.init (l : Layout) : Layout :=
  { l with activeEpoch := none, activeReceipts := [], settledEpochs := [] }
theorem init_preserves {l : Layout} {t : SvmState} (f : InitEffect l t) : RewardTraceInv l.init t := by
  refine ⟨?_, fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
    fun _ => f.active, fun _ h => (by cases h), Nat.zero_le _⟩
  dsimp only [Layout.init]
  rw [f.active, f.rollover, f.pending]
  exact Nat.zero_le _
private theorem active_pres {l : Layout} {s t : SvmState} (h : RewardTraceInv l s)
    (aq : t.readU64 (l.cfg.dataPtr + RewOff.activeQuote) = s.readU64 (l.cfg.dataPtr + RewOff.activeQuote))
    (ad : ∀ ep, l.activeEpoch = some ep → readEpoch t ep l.activeReceipts = readEpoch s ep l.activeReceipts)
    (af : ∀ ep, l.activeEpoch = some ep →
      t.readU8 (ep.dataPtr + EpochOff.settled) = s.readU8 (ep.dataPtr + EpochOff.settled))
    (tg : (splBalance s l.targetEscrow).toNat ≤ (splBalance t l.targetEscrow).toNat) :
    (∀ ep, l.activeEpoch = some ep →
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat ≤ (splBalance t l.targetEscrow).toNat) ∧
    (∀ ep, l.activeEpoch = some ep → t.readU8 (ep.dataPtr + EpochOff.settled) = 0) ∧
    (∀ ep, l.activeEpoch = some ep →
      let e := readEpoch t ep l.activeReceipts
      e.quotePot = (t.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat ∧
        e.claimedBids = 0 ∧ e.claimedQuote = 0 ∧ e.unclaimed.sum = e.totalBids) ∧
    (l.activeEpoch = none → t.readU64 (l.cfg.dataPtr + RewOff.activeQuote) = 0) := by
  refine ⟨fun ep hep => Nat.le_trans (Nat.le_of_eq (congrArg Epoch.totalBids (ad ep hep)))
    (Nat.le_trans (h.targetBacking ep hep) tg), fun ep hep => (af ep hep).trans (h.activeOpen ep hep),
    fun ep hep => ?_, fun hn => aq.trans (h.inactive hn)⟩
  · change (readEpoch t ep l.activeReceipts).quotePot = _ ∧ _
    rw [ad ep hep, aq]
    exact h.activeAccounting ep hep
theorem donation_preserves {l : Layout} {s t : SvmState}
    (h : RewardTraceInv l s) (d : Donation l s t) : RewardTraceInv l t := by
  have act := active_pres h d.active d.activeData (fun ep hep => d.flags ep (Or.inl hep)) d.target
  refine ⟨?_, act.1, act.2.1, act.2.2.1, act.2.2.2, ?_, ?_⟩
  · rw [d.active, d.rollover, d.pending]
    exact Nat.le_trans h.quoteBacking d.quote
  · intro p hp
    obtain ⟨q, hq, hEq⟩ := List.mem_map.mp (d.epochs ▸ List.mem_map_of_mem hp : readEpoch t p.1 p.2 ∈ l.epochs s)
    exact ⟨hEq ▸ (h.epochs q hq).1, (d.flags p.1 (Or.inr ⟨p.2, hp⟩)).trans (h.epochs p hp).2⟩
  · unfold Layout.liability
    rw [d.epochs, d.pending]
    exact h.pendingBacking
private theorem Epoch.close_charge {e : Epoch} (h : e.Inv) (pre post : List Nat) (b : Nat)
    (split : e.unclaimed = pre ++ b :: post) :
    (e.close b (pre ++ post)).remaining + e.payout b +
      (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids
        then e.remaining - e.payout b else 0) = e.remaining := by
  have bounds := h.claim_bounds (split ▸ List.mem_append_right _ List.mem_cons_self)
  simp only [Epoch.close, Epoch.remaining] at *
  split
  all_goals omega
theorem Epoch.close_remaining {e : Epoch} (h : e.Inv) (pre post : List Nat) (b : Nat)
    (split : e.unclaimed = pre ++ b :: post) :
    (e.close b (pre ++ post)).remaining + e.payout b ≤ e.remaining :=
  Nat.le.intro (Epoch.close_charge h pre post b split)
private theorem claim_liability {l : Layout} {ep rc : AccountView} {s t : SvmState}
    (f : ClaimEffect l ep rc s t) :
    f.layout.liability t +
      (readEpoch s ep (f.beforeReceipts ++ rc :: f.afterReceipts)).remaining =
    l.liability s + (readEpoch t ep (f.beforeReceipts ++ f.afterReceipts)).remaining := by
  simp only [Layout.liability, Layout.epochs, ClaimEffect.layout, List.map_map,
    List.map_append, List.map_cons, List.sum_append, List.sum_cons, f.split]
  dsimp only [Function.comp_def]
  rw [List.map_congr_left fun p hp => congrArg Epoch.remaining (f.otherData p (List.mem_append_left _ hp)),
    List.map_congr_left fun p hp => congrArg Epoch.remaining (f.otherData p (List.mem_append_right _ hp))]
  omega
theorem claim_preserves {l : Layout} {ep rc : AccountView} {s t : SvmState}
    (h : RewardTraceInv l s) (f : ClaimEffect l ep rc s t) : RewardTraceInv f.layout t := by
  let e := readEpoch s ep (f.beforeReceipts ++ rc :: f.afterReceipts)
  let b := (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
  have member : (ep, f.beforeReceipts ++ rc :: f.afterReceipts) ∈ l.settledEpochs :=
    f.split ▸ List.mem_append_right _ List.mem_cons_self
  have split : e.unclaimed = _ ++ b :: _ := List.map_append
  have charge := Epoch.close_charge (h.epochs _ member).1 _ _ b split
  dsimp only [e, b] at charge
  have closeEq := List.map_append ▸ f.epoch
  have liability := claim_liability f
  have pending := f.pending
  have rollover := f.rollover
  have quote := f.quote
  dsimp only at pending rollover
  have act := active_pres h f.activeQuote f.activeData f.activeFlag
    (Nat.le_of_eq (congrArg UInt64.toNat f.target.symm))
  refine ⟨?_, act.1, act.2.1, act.2.2.1, act.2.2.2, ?_, ?_⟩
  · dsimp only [ClaimEffect.layout]
    rw [f.activeQuote]
    have old := h.quoteBacking
    omega
  · intro p hp
    have old (hq : p ∈ f.beforeEpochs ++ f.afterEpochs) (hl : p ∈ l.settledEpochs) :
        (readEpoch t p.1 p.2).Inv ∧ t.readU8 (p.1.dataPtr + EpochOff.settled) = 1 :=
      f.otherData p hq ▸ f.otherFlag p hq ▸ h.epochs p hl
    rcases List.mem_append.mp hp with hp | hp
    · exact old (List.mem_append_left _ hp) (f.split ▸ List.mem_append_left _ hp)
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨closeEq ▸ Epoch.close_inv (h.epochs _ member).1 _ _ b split, f.flag⟩
      · exact old (List.mem_append_right _ hp) (f.split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hp))
  · have old := h.pendingBacking
    rw [closeEq] at liability
    change f.layout.liability t ≤ (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat
    omega
end Percolator.Verify.AbstractRewardTraceInv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardTraceInv."
