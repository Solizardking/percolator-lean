import Percolator.Verify.TypedRewardModuleSpecs
import Percolator.Verify.AbstractRewardSettleAndTraceF
import Percolator.Verify.AbstractRewardClaimTailE
/-!
Receipt-sum accounting with the runtime payout and the final-receipt dust convention.
The chain relation below includes certified compiled dispatches, transaction rollback,
slot advances, and increases of SPL balances with accounting memory framed.

Accounting effects must be supplied for successful dispatches.
Their extraction from arbitrary runtime executions is not established in this module.
The layout changes when epochs start or settle and when receipts are created or closed.
The compiled dispatcher rejects every opcode above four, including opcode five.
-/
namespace Percolator.Verify.AbstractRewardTraceInv
open LeanSVM LeanSVM.Input LeanSVM.Verify
open Percolator.RewardModule
open Percolator.Verify.AbstractRewardClaimTail
/-- The two-receipt floor inequality, including the zero-denominator convention. -/
theorem floor_superadditive (Q a b D : Nat) :
    Q * a / D + Q * b / D ≤ Q * (a + b) / D := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  · rw [Nat.le_div_iff_mul_le hD, Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
theorem batchPayout_superadditive (Q a b B V : Nat) :
    batchPayoutNat Q a B V + batchPayoutNat Q b B V ≤ batchPayoutNat Q (a + b) B V := by
  unfold batchPayoutNat
  split
  · omega
  · exact floor_superadditive Q a b (B + V)
/-- This is an upper bound by the floor of the sum, never equality of individual floors. -/
theorem receipt_sum_le (Q B V : Nat) (bids : List Nat) :
    (bids.map (fun b => batchPayoutNat Q b B V)).sum ≤ batchPayoutNat Q bids.sum B V := by
  induction bids with
  | nil => simp [batchPayoutNat]
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_trans (Nat.add_le_add_left ih _) (batchPayout_superadditive Q b bs.sum B V)
private theorem mem_le_sum {a : Nat} : ∀ {xs : List Nat}, a ∈ xs → a ≤ xs.sum
  | _ :: _, .head _ => Nat.le_add_right _ _
  | _ :: _, .tail _ h => Nat.le_trans (mem_le_sum h) (Nat.le_add_left _ _)
/-- A settled epoch retains only unclosed receipt amounts. `claimedQuote` includes swept dust. -/
structure Epoch where
  quotePot : Nat
  totalBids : Nat
  virtBids : Nat
  quotePaid : Nat
  claimedBids : Nat
  claimedQuote : Nat
  unclaimed : List Nat
  deriving DecidableEq
def Epoch.payout (e : Epoch) (b : Nat) : Nat :=
  batchPayoutNat e.quotePot b e.totalBids e.virtBids
def Epoch.remaining (e : Epoch) : Nat := e.quotePaid - e.claimedQuote
structure Epoch.Inv (e : Epoch) : Prop where
  paid : e.quotePaid = epochQuotePaidNat e.quotePot e.totalBids e.virtBids
  bids : e.claimedBids + e.unclaimed.sum = e.totalBids
  quotes : e.claimedQuote + (e.unclaimed.map e.payout).sum ≤ e.quotePaid
/-- Settlement creates receipt accounting by floor superadditivity over all committed bids. -/
theorem epoch_settle_inv (Q V : Nat) (bs : List Nat) :
    Epoch.Inv ⟨Q, bs.sum, V, epochQuotePaidNat Q bs.sum V, 0, 0, bs⟩ :=
  ⟨rfl, Nat.zero_add _, Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (batch_solvency_all_bidders_claimable Q V bs).1⟩
theorem Epoch.Inv.claim_bounds {e : Epoch} (h : e.Inv) {b : Nat} (hb : b ∈ e.unclaimed) :
    e.claimedBids + b ≤ e.totalBids ∧
      e.claimedQuote + e.payout b ≤ e.quotePaid ∧ e.payout b ≤ e.remaining := by
  have hbSum := mem_le_sum hb
  have hpSum := mem_le_sum (List.mem_map_of_mem (f := e.payout) hb)
  obtain ⟨_, hB, hQ⟩ := h
  unfold Epoch.remaining
  exact ⟨by omega, by omega, by omega⟩
/-- On the last positive-bid receipt, the runtime charges all residual rounding dust to claimedQuote. -/
def Epoch.close (e : Epoch) (b : Nat) (rest : List Nat) : Epoch :=
  { e with
    claimedBids := e.claimedBids + b
    claimedQuote := if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids then e.quotePaid
      else e.claimedQuote + e.payout b
    unclaimed := rest }
theorem Epoch.close_inv {e : Epoch} (h : e.Inv) (pre post : List Nat) (b : Nat)
    (split : e.unclaimed = pre ++ b :: post) : (e.close b (pre ++ post)).Inv := by
  have bids := h.bids
  have quotes := h.quotes
  simp only [split, List.sum_append, List.sum_cons, List.map_append, List.map_cons] at bids quotes
  refine ⟨h.paid, ?_, ?_⟩
  · simp only [Epoch.close, List.sum_append]
    omega
  · change (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids then e.quotePaid
      else e.claimedQuote + e.payout b) + ((pre ++ post).map e.payout).sum ≤ e.quotePaid
    split
    · have le : ((pre ++ post).map e.payout).sum ≤ e.payout (pre ++ post).sum := receipt_sum_le ..
      rw [List.sum_append, show pre.sum + post.sum = 0 by omega] at le
      have zero : e.payout 0 = 0 := by simp [Epoch.payout, batchPayoutNat]
      omega
    · rw [List.map_append, List.sum_append]
      omega
/-- Account addresses and the complete list of unsettled receipts for each tracked settled epoch. -/
structure Layout where
  cfg : AccountView
  quoteVault : AccountView
  targetEscrow : AccountView
  activeEpoch : Option AccountView
  activeReceipts : List AccountView
  settledEpochs : List (AccountView × List AccountView)
def readEpoch (s : SvmState) (ep : AccountView) (rs : List AccountView) : Epoch :=
  ⟨(s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat,
    (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat,
    (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat,
    (s.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat,
    (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat,
    (s.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat,
    rs.map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat)⟩
def Layout.epochs (l : Layout) (s : SvmState) : List Epoch :=
  l.settledEpochs.map (fun p => readEpoch s p.1 p.2)
def Layout.liability (l : Layout) (s : SvmState) : Nat :=
  ((l.epochs s).map Epoch.remaining).sum
/-- Memory-linked vault backing and the exact receipt-sum inequality for every settled epoch. -/
structure RewardTraceInv (l : Layout) (s : SvmState) : Prop where
  quoteBacking :
    (s.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat +
      (s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat ≤ (splBalance s l.quoteVault).toNat
  targetBacking : ∀ ep, l.activeEpoch = some ep →
    (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat ≤ (splBalance s l.targetEscrow).toNat
  activeOpen : ∀ ep, l.activeEpoch = some ep → s.readU8 (ep.dataPtr + EpochOff.settled) = 0
  activeAccounting : ∀ ep, l.activeEpoch = some ep →
    let e := readEpoch s ep l.activeReceipts
    e.quotePot = (s.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat ∧
      e.claimedBids = 0 ∧ e.claimedQuote = 0 ∧ e.unclaimed.sum = e.totalBids
  inactive : l.activeEpoch = none → s.readU64 (l.cfg.dataPtr + RewOff.activeQuote) = 0
  epochs : ∀ p ∈ l.settledEpochs,
    (readEpoch s p.1 p.2).Inv ∧ s.readU8 (p.1.dataPtr + EpochOff.settled) = 1
  pendingBacking : l.liability s ≤ (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat
/-- Global pending backing implies individual epoch backing, including its rounding reserve. -/
theorem RewardTraceInv.epoch_backing {l : Layout} {s : SvmState} (h : RewardTraceInv l s)
    {p : AccountView × List AccountView} (hp : p ∈ l.settledEpochs) :
    (readEpoch s p.1 p.2).remaining ≤ (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat :=
  Nat.le_trans (mem_le_sum (List.mem_map_of_mem (List.mem_map_of_mem hp : _ ∈ l.epochs s))) h.pendingBacking
/-- Every tracked unclaimed receipt is fully backed by both pendingClaims and the SPL quote vault. -/
theorem RewardTraceInv.claim_bounds {l : Layout} {s : SvmState} (h : RewardTraceInv l s)
    {p : AccountView × List AccountView} (hp : p ∈ l.settledEpochs)
    {b : Nat} (hb : b ∈ (readEpoch s p.1 p.2).unclaimed) :
    let e := readEpoch s p.1 p.2
    e.claimedBids + b ≤ e.totalBids ∧ e.claimedQuote + e.payout b ≤ e.quotePaid ∧
      e.payout b ≤ (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat ∧
      e.payout b ≤ (splBalance s l.quoteVault).toNat := by
  have bounds := (h.epochs p hp).1.claim_bounds hb
  have rem := h.epoch_backing hp
  have vault := h.quoteBacking
  exact ⟨bounds.1, bounds.2.1, by omega, by omega⟩
/-- Donations preserve all accounting reads and settled/active flags, and only increase token balances. -/
structure Donation (l : Layout) (s t : SvmState) : Prop where
  active : t.readU64 (l.cfg.dataPtr + RewOff.activeQuote) = s.readU64 (l.cfg.dataPtr + RewOff.activeQuote)
  rollover : t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote) = s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)
  pending : t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims) = s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)
  epochs : l.epochs t = l.epochs s
  activeData : ∀ ep, l.activeEpoch = some ep →
    readEpoch t ep l.activeReceipts = readEpoch s ep l.activeReceipts
  flags : ∀ ep : AccountView,
    l.activeEpoch = some ep ∨ (∃ rs, (ep, rs) ∈ l.settledEpochs) →
    t.readU8 (ep.dataPtr + EpochOff.settled) = s.readU8 (ep.dataPtr + EpochOff.settled)
  quote : (splBalance s l.quoteVault).toNat ≤ (splBalance t l.quoteVault).toNat
  target : (splBalance s l.targetEscrow).toNat ≤ (splBalance t l.targetEscrow).toNat
  frame : ∀ x, ¬ (Sp (l.quoteVault.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨
    Sp (l.targetEscrow.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x) → t.mem x = s.mem x
  context : { t with mem := s.mem } = s
theorem Donation.refl (l : Layout) (s : SvmState) : Donation l s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, rfl⟩
/-- Settlement changes the layout as well as the account bytes. -/
def Layout.settle (l : Layout) (ep : AccountView) : Layout :=
  { l with
    activeEpoch := none
    activeReceipts := []
    settledEpochs := (ep, l.activeReceipts) :: l.settledEpochs }
/-- Reads of previously settled epochs, including their receipt amounts, are framed. -/
structure SettledFrame (l : Layout) (s t : SvmState) : Prop where
  data : ∀ p ∈ l.settledEpochs, readEpoch t p.1 p.2 = readEpoch s p.1 p.2
  flag : ∀ p ∈ l.settledEpochs,
    t.readU8 (p.1.dataPtr + EpochOff.settled) = s.readU8 (p.1.dataPtr + EpochOff.settled)
/-- The exact settlement accounting reads needed in addition to `SettlePost`.
These are explicit framing obligations, not a post-state invariant. -/
structure SettleFrame (l : Layout) (ep : AccountView) (s t : SvmState) : Prop where
  old : SettledFrame l s t
  quote : splBalance t l.quoteVault = splBalance s l.quoteVault
  pot : t.readU64 (ep.dataPtr + EpochOff.quotePot) = s.readU64 (ep.dataPtr + EpochOff.quotePot)
  total : t.readU64 (ep.dataPtr + EpochOff.totalBids) = s.readU64 (ep.dataPtr + EpochOff.totalBids)
  virt : t.readU64 (ep.dataPtr + EpochOff.virtBids) = s.readU64 (ep.dataPtr + EpochOff.virtBids)
  receipts : ∀ r ∈ l.activeReceipts,
    t.readU64 (r.dataPtr + BidOff.amount) = s.readU64 (r.dataPtr + BidOff.amount)
/-- The exact measured-delta start contract. In particular surplus is not allocated as rewards. -/
structure StartEffect (l : Layout) (ep : AccountView) (s t : SvmState) where
  pulled : Nat
  cap : Nat
  virt : Nat
  inactive : l.activeEpoch = none
  old : SettledFrame l s t
  quote : (splBalance t l.quoteVault).toNat = (splBalance s l.quoteVault).toNat + pulled
  pot : (t.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat =
    min ((s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat + pulled) cap
  rollover : (t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat =
    (s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat + pulled -
      (t.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat
  pending : t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims) = s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)
  epoch : readEpoch t ep [] =
    ⟨(t.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat, 0, virt, 0, 0, 0, []⟩
  flag : t.readU8 (ep.dataPtr + EpochOff.settled) = 0
def Layout.start (l : Layout) (ep : AccountView) : Layout :=
  { l with activeEpoch := some ep, activeReceipts := [] }
/-- Account-level receipt creation and top-up. Only the measured escrow increase is credited. -/
inductive ReceiptEdit (s t : SvmState) (received : Nat) :
    List AccountView → List AccountView → Prop
  | fresh (rs : List AccountView) (rc : AccountView)
      (magic : s.readU32 (rc.dataPtr + BidOff.magic) = 0)
      (new : rc ∉ rs)
      (amount : (t.readU64 (rc.dataPtr + BidOff.amount)).toNat = received)
      (frame : ∀ r ∈ rs, t.readU64 (r.dataPtr + BidOff.amount) = s.readU64 (r.dataPtr + BidOff.amount)) :
      ReceiptEdit s t received rs (rc :: rs)
  | topup (pre post : List AccountView) (rc : AccountView)
      (magic : s.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_BID)
      (amount : (t.readU64 (rc.dataPtr + BidOff.amount)).toNat =
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat + received)
      (frame : ∀ r ∈ pre ++ post,
        t.readU64 (r.dataPtr + BidOff.amount) = s.readU64 (r.dataPtr + BidOff.amount)) :
      ReceiptEdit s t received (pre ++ rc :: post) (pre ++ rc :: post)
structure BidEffect (l : Layout) (ep : AccountView) (rs : List AccountView) (s t : SvmState) where
  received : Nat
  positive : 0 < received
  active : l.activeEpoch = some ep
  receipts : ReceiptEdit s t received l.activeReceipts rs
  old : SettledFrame l s t
  quote : splBalance t l.quoteVault = splBalance s l.quoteVault
  escrow : (splBalance t l.targetEscrow).toNat = (splBalance s l.targetEscrow).toNat + received
  activeQuote : t.readU64 (l.cfg.dataPtr + RewOff.activeQuote) =
    s.readU64 (l.cfg.dataPtr + RewOff.activeQuote)
  rollover : t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote) = s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)
  pending : t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims) = s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)
  epoch : readEpoch t ep rs =
    { readEpoch s ep l.activeReceipts with
      totalBids := (readEpoch s ep l.activeReceipts).totalBids + received
      unclaimed := rs.map (fun r => (t.readU64 (r.dataPtr + BidOff.amount)).toNat) }
  flag : t.readU8 (ep.dataPtr + EpochOff.settled) = s.readU8 (ep.dataPtr + EpochOff.settled)
/-- Claim removes one receipt, retains its settled epoch, and charges the exact final-claim dust. -/
structure ClaimEffect (l : Layout) (ep rc : AccountView) (s t : SvmState) where
  beforeEpochs : List (AccountView × List AccountView)
  afterEpochs : List (AccountView × List AccountView)
  beforeReceipts : List AccountView
  afterReceipts : List AccountView
  split : l.settledEpochs = beforeEpochs ++ (ep, beforeReceipts ++ rc :: afterReceipts) :: afterEpochs
  activeQuote : t.readU64 (l.cfg.dataPtr + RewOff.activeQuote) =
    s.readU64 (l.cfg.dataPtr + RewOff.activeQuote)
  activeData : ∀ a, l.activeEpoch = some a →
    readEpoch t a l.activeReceipts = readEpoch s a l.activeReceipts
  activeFlag : ∀ a, l.activeEpoch = some a →
    t.readU8 (a.dataPtr + EpochOff.settled) = s.readU8 (a.dataPtr + EpochOff.settled)
  target : splBalance t l.targetEscrow = splBalance s l.targetEscrow
  otherData : ∀ p ∈ beforeEpochs ++ afterEpochs, readEpoch t p.1 p.2 = readEpoch s p.1 p.2
  otherFlag : ∀ p ∈ beforeEpochs ++ afterEpochs,
    t.readU8 (p.1.dataPtr + EpochOff.settled) = s.readU8 (p.1.dataPtr + EpochOff.settled)
  epoch : readEpoch t ep (beforeReceipts ++ afterReceipts) =
    (readEpoch s ep (beforeReceipts ++ rc :: afterReceipts)).close
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
      ((beforeReceipts ++ afterReceipts).map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat))
  flag : t.readU8 (ep.dataPtr + EpochOff.settled) = 1
  closed : t.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_CLOSED
  quote : (splBalance t l.quoteVault).toNat +
    (readEpoch s ep (beforeReceipts ++ rc :: afterReceipts)).payout
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat = (splBalance s l.quoteVault).toNat
  pending :
    let e := readEpoch s ep (beforeReceipts ++ rc :: afterReceipts)
    let b := (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
    (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat + e.payout b +
      (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids then e.remaining - e.payout b else 0) =
        (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat
  rollover :
    let e := readEpoch s ep (beforeReceipts ++ rc :: afterReceipts)
    let b := (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
    (t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat =
      (s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids then e.remaining - e.payout b else 0)
def ClaimEffect.layout {l : Layout} {ep rc : AccountView} {s t : SvmState}
    (f : ClaimEffect l ep rc s t) : Layout :=
  { l with settledEpochs :=
      f.beforeEpochs ++ (ep, f.beforeReceipts ++ f.afterReceipts) :: f.afterEpochs }
/-- The parsed cfg identity and compiled opcode, recorded independently of the accounting effect. -/
structure DispatchAt (input : Ptr) (s : SvmState) (cfg : AccountView) (opcode : UInt8) where
  n : UInt64
  ix : LeanSVM.ByteSlice
  pid : Ptr
  parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s
  len : decide (ix.len ≥ 1) = true
  op : s.readU8 ix.ptr = opcode
end Percolator.Verify.AbstractRewardTraceInv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardTraceInv."
