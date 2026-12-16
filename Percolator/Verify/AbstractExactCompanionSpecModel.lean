import Percolator.InsuranceModule
import Percolator.GovernanceModule
import Percolator.IncentivesModule
import LeanSVM.Verify.Hygiene
/-! # Exact Companion Specs: Pure Record Models (`AbstractExactCompanionSpecModel`, Issue #171)

Record-level transition functions for the companion handlers that have an exact compiled spec, and their
algebra.  No `SvmState` appears in this leaf.  The refinement leaves `AbstractExactCompanionSpecIns`, `…Gov`
and `…Inc` show that the compiled handlers compute exactly these functions.

* `InsuranceModule`: `insDeposit` (Op 1, NAV record), `insCancel` (Op 5, exit-queue record),
* `GovernanceModule`: `govLock`, `govUnlock`, `govVoteEscrow`, `govVoteProposal`,
* `IncentivesModule`: `incInitPool` (register), `incSubmitPool`, `incClaimPool`, `incClaimChk`, `incPayoutNat`
  (the amount of the PDA-signed mint). -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactCompanionSpecModel
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule
open Percolator.GovernanceModule (VoteEscrow GovProposal GOV_ESCROW_MAGIC)
open Percolator.IncentivesModule (EpochPool ReceiptCheckpoint INC_POOL_MAGIC)

/-! ### `InsuranceModule` -/

/-- The four words Op 1 prices against and writes: market cash and fronted debt, pool total, receipt shares. -/
structure InsNav where
  cash : Nat
  fronted : Nat
  total : Nat
  shares : Nat

/-- Op 1 (`Deposit amount`) at combined NAV `cash + fronted`. -/
def insDeposit (v : InsNav) (amount : Nat) : InsNav :=
  { cash := v.cash + amount
    fronted := v.fronted
    total := if v.total = 0 then v.cash + v.fronted + amount
      else v.total + insDepositMintNat v.total (v.cash + v.fronted) amount
    shares := v.shares + insDepositMintNat v.total (v.cash + v.fronted) amount }

/-- The receipt words of the delayed-exit queue. -/
structure InsQueue where
  shares : UInt64
  pending : UInt64
  requestSlot : UInt64
  unlockSlot : UInt64
  exitCap : UInt64
  startSlot : UInt64

/-- Op 5 (`CancelWithdraw`) at slot `slot`. -/
def insCancel (q : InsQueue) (slot : UInt64) : InsQueue :=
  { q with pending := 0, requestSlot := 0, unlockSlot := 0, exitCap := 0, startSlot := slot }

theorem insDeposit_backing (v : InsNav) (amount : Nat) :
    (insDeposit v amount).cash + (insDeposit v amount).fronted = v.cash + v.fronted + amount := by
  simp_all [insDeposit]
  all_goals first | omega | grind

theorem insDeposit_first (v : InsNav) (amount : Nat) (h : v.total = 0) :
    (insDeposit v amount).total = v.cash + v.fronted + amount ∧
      (insDeposit v amount).shares = v.shares + (amount - DEAD_INS_SHARES.toNat) := by
  constructor
  · simp [insDeposit, h]
  · simp [insDeposit, h, insDepositMintNat]

theorem insDeposit_total_mono (v : InsNav) (amount : Nat) : v.total ≤ (insDeposit v amount).total := by
  simp_all [insDeposit]
  all_goals first | omega | grind

/-- A deposit never lowers backing per share. -/
theorem insDeposit_no_dilution (v : InsNav) (amount : Nat) (hS : 0 < v.total) (hNav : 0 < v.cash + v.fronted) :
    (v.cash + v.fronted) * (insDeposit v amount).total ≤
      ((insDeposit v amount).cash + (insDeposit v amount).fronted) * v.total := by
  have hS0 : v.total ≠ 0 := Nat.pos_iff_ne_zero.mp hS
  have hN0 : v.cash + v.fronted ≠ 0 := Nat.pos_iff_ne_zero.mp hNav
  have hMul := Nat.mul_div_le (amount * v.total) (v.cash + v.fronted)
  simp only [insDeposit, insDepositMintNat, hS0, hN0, ↓reduceIte]
  have hR : (v.cash + amount + v.fronted) * v.total = (v.cash + v.fronted) * v.total + amount * v.total := by
    rw [show v.cash + amount + v.fronted = v.cash + v.fronted + amount by omega, Nat.add_mul]
  rw [Nat.mul_add, hR]
  exact Nat.add_le_add_left hMul _

theorem insCancel_idem (q : InsQueue) (slot : UInt64) : insCancel (insCancel q slot) slot = insCancel q slot := by
  rfl

theorem insCancel_shares (q : InsQueue) (slot : UInt64) :
    (insCancel q slot).shares = q.shares ∧ (insCancel q slot).pending = 0 := by
  trivial

/-- Op 1 (`LockVoteCoins amt`): a fresh escrow is initialized for `(realm, owner)`, a live one is topped up. -/
def govLock (e : VoteEscrow) (realm owner : Pubkey) (amt : UInt64) : VoteEscrow :=
  if e.magic = 0 then { magic := GOV_ESCROW_MAGIC, realm := realm, owner := owner, amount := amt, unlockSlot := 0 }
  else { e with amount := e.amount + amt }

/-- Op 2 (`UnlockVoteCoins amt`). -/
def govUnlock (e : VoteEscrow) (amt : UInt64) : VoteEscrow := { e with amount := e.amount - amt }

/-- Op 4 (`CastVote`) on the voter's escrow: locked at least until the proposal's voting end. -/
def govVoteEscrow (e : VoteEscrow) (votingEnd : UInt64) : VoteEscrow :=
  { e with unlockSlot := maxU64 e.unlockSlot votingEnd }

/-- Op 4 (`CastVote`) on the proposal: the escrowed weight is added to the yes tally. -/
def govVoteProposal (p : GovProposal) (weight : UInt64) : GovProposal := { p with yesVotes := p.yesVotes + weight }

theorem govUnlock_conserves (e : VoteEscrow) (amt : UInt64) (h : amt.toNat ≤ e.amount.toNat) :
    (govUnlock e amt).amount.toNat + amt.toNat = e.amount.toNat := by
  simp_all [govUnlock]
  all_goals first | omega | grind

theorem govLock_live_amount (e : VoteEscrow) (realm owner : Pubkey) (amt : UInt64) (hm : e.magic ≠ 0)
    (hFit : e.amount.toNat + amt.toNat < 2 ^ 64) :
    (govLock e realm owner amt).amount.toNat = e.amount.toNat + amt.toNat := by
  simp_all [govLock]

theorem govLock_fresh (e : VoteEscrow) (realm owner : Pubkey) (amt : UInt64) (hm : e.magic = 0) :
    (govLock e realm owner amt).amount = amt ∧ (govLock e realm owner amt).owner = owner ∧
      (govLock e realm owner amt).unlockSlot = 0 := by
  simp_all [govLock]

theorem govLock_unlock (e : VoteEscrow) (realm owner : Pubkey) (amt : UInt64) (hm : e.magic ≠ 0) :
    govUnlock (govLock e realm owner amt) amt = e := by
  simp_all [govLock, govUnlock]

theorem govVoteEscrow_locks (e : VoteEscrow) (votingEnd : UInt64) :
    votingEnd.toNat ≤ (govVoteEscrow e votingEnd).unlockSlot.toNat ∧
      e.unlockSlot.toNat ≤ (govVoteEscrow e votingEnd).unlockSlot.toNat ∧
      (govVoteEscrow e votingEnd).amount = e.amount := by
  refine ⟨?_, ?_, rfl⟩
  all_goals
    simp only [govVoteEscrow, maxU64]
    split
    all_goals simp only [ge_iff_le, UInt64.le_iff_toNat_le] at *
    all_goals omega

theorem govVoteProposal_tally (p : GovProposal) (weight : UInt64)
    (hFit : p.yesVotes.toNat + weight.toNat < 2 ^ 64) :
    (govVoteProposal p weight).yesVotes.toNat = p.yesVotes.toNat + weight.toNat := by
  simp_all [govVoteProposal]

/-- Op 1 (`InitEpochPool`, register an epoch pool for a target) with mint cap `cap`. -/
def incInitPool (cfg target : Pubkey) (epoch cap : UInt64) : EpochPool :=
  { magic := INC_POOL_MAGIC, cfg := cfg, epoch := epoch, epochMintCap := cap, totalScore := 0, totalMinted := 0,
    target := target }

/-- Op 2 (`SubmitReceipt`) on the pool: the receipt's score delta joins the pool total. -/
def incSubmitPool (p : EpochPool) (delta : UInt64) : EpochPool := { p with totalScore := p.totalScore + delta }

/-- Op 3 (`ClaimEpoch`) on the pool: the payout is recorded as minted. -/
def incClaimPool (p : EpochPool) (payout : UInt64) : EpochPool := { p with totalMinted := p.totalMinted + payout }

/-- Op 3 (`ClaimEpoch`) on the checkpoint. -/
def incClaimChk (k : ReceiptCheckpoint) : ReceiptCheckpoint := { k with hasClaimed := 1 }

/-- Amount of the PDA-signed mint of Op 3: the checkpoint's pro-rata share of the epoch cap. -/
def incPayoutNat (score cap total : Nat) : Nat := score * cap / total

theorem incPayoutNat_le_cap (score cap total : Nat) (h : score ≤ total) : incPayoutNat score cap total ≤ cap := by
  unfold incPayoutNat
  rcases Nat.eq_zero_or_pos total with hz | hp
  · subst hz
    simp
  · have hcap : score * cap ≤ total * cap := Nat.mul_le_mul_right cap h
    exact Nat.div_le_of_le_mul hcap

theorem incClaimPool_within_cap (p : EpochPool) (payout : UInt64)
    (h : p.totalMinted.toNat + payout.toNat ≤ p.epochMintCap.toNat) :
    (incClaimPool p payout).totalMinted.toNat = p.totalMinted.toNat + payout.toNat ∧
      (incClaimPool p payout).totalMinted.toNat ≤ (incClaimPool p payout).epochMintCap.toNat := by
  simp_all [incClaimPool]
  all_goals first | omega | grind

theorem incClaimChk_idem (k : ReceiptCheckpoint) : incClaimChk (incClaimChk k) = incClaimChk k := by
  rfl

theorem incSubmitPool_frame (p : EpochPool) (delta : UInt64) :
    (incSubmitPool p delta).totalMinted = p.totalMinted ∧ (incSubmitPool p delta).epochMintCap = p.epochMintCap ∧
      (incSubmitPool p delta).epoch = p.epoch := by
  trivial

theorem incInitPool_fresh (cfg target : Pubkey) (epoch cap : UInt64) :
    (incClaimPool (incInitPool cfg target epoch cap) 0).totalMinted = 0 ∧
      (incSubmitPool (incInitPool cfg target epoch cap) 0).totalScore = 0 := by
  trivial

end Percolator.Verify.AbstractExactCompanionSpecModel
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCompanionSpecModel."
