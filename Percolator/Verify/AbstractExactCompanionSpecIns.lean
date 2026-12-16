import Percolator.Verify.AbstractExactCompanionSpecModel
import Percolator.Verify.TypedModuleMathAndIns
import LeanSVM.Verify.Hygiene
/-! # Exact Companion Specs: `InsuranceModule` Refinement (`AbstractExactCompanionSpecIns`, Issue #171)

The compiled `InsuranceModule` handlers compute exactly the pure record functions of
`AbstractExactCompanionSpecModel`.  Every theorem here is a corollary of an existing from-run theorem and carries
exactly that theorem's hypotheses.  No handler is executed symbolically in this leaf.

Covered exactly:

* Op 1 (`Deposit`, pool kind 0): the NAV record (market cash, fronted debt, pool total shares, receipt shares)
  after the run is `insDeposit` of the record before the run, and the minted share count is positive
  (`deposit_exact`, from `TypedModuleMathAndIns.insModule_deposit_share_mint`).
* Op 5 (`CancelWithdraw`): the exit-queue record of the receipt after the run is `insCancel` of the record before
  the run at the current slot (`cancel_exact`, from
  `AbstractInsuranceSpecs.compiled_cancelWithdraw_resets_start_slot`).

Covered elsewhere: Op 0 (`InitPool`) already has the record-level
`TypedModuleMathAndIns.insModule_init_pins_authorities`.

Not covered exactly, because the repo has no exact from-run record spec for them today:

* Op 2 (`Withdraw`): the `minShares` word is not pinned, and the payout is only bounded when a delay is set.
* Op 3 (`CloseReceipt`): the receipt bytes after the run are not pinned.
* Op 4 (`RequestWithdraw`): `exitCapPayout` is pinned only up to a bounded NAV witness and `startSlot` is not
  pinned.  `request_exact_fields` states the queue words the source theorem does pin (pending, request slot,
  shares, and the unlock slot as a natural number) and claims nothing about the other two. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactCompanionSpecIns
open LeanSVM LeanSVM.Verify LeanSVM.Input Percolator Percolator.InsuranceModule
open Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.AbstractExactCompanionSpecModel

/-! ### Op 1 (`Deposit`, pool kind 0) -/

/-- The NAV record Op 1 prices against.  A receipt with zero magic is fresh and holds no shares. -/
def navBefore (s : SvmState) (a : InsLiquidityAccounts) : InsNav :=
  { cash := (s.readU64 (a.market.dataPtr + MktOff.insurance)).toNat
    fronted := (s.readU64 (a.market.dataPtr + MktOff.insFronted)).toNat
    total := (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat
    shares := if s.readU32 (a.receipt.dataPtr + InsRecOff.magic) = 0 then 0
      else (s.readU64 (a.receipt.dataPtr + InsRecOff.shares)).toNat }

/-- The NAV record read raw from the post-state. -/
def navAfter (s' : SvmState) (a : InsLiquidityAccounts) : InsNav :=
  { cash := (s'.readU64 (a.market.dataPtr + MktOff.insurance)).toNat
    fronted := (s'.readU64 (a.market.dataPtr + MktOff.insFronted)).toNat
    total := (s'.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat
    shares := (s'.readU64 (a.receipt.dataPtr + InsRecOff.shares)).toNat }

/-- Op 1 at pool kind 0 computes exactly `insDeposit` on the NAV record, and mints a positive share count. -/
theorem deposit_exact {input : Ptr} {s s' : SvmState} (hStack : 672 < s.stackSp.toNat)
    (hStackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hK : peekPoolKind input s = .ok 0 s)
    (hRun : handleDeposit input s = .ok () s') :
    ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
      (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram a.core →
        s.linkedCalleeProgs = [] → CoreInsDepositCpiContract (accKey s a.core) s.cpiHandler →
        0 < insDepositMintNat (navBefore s a).total ((navBefore s a).cash + (navBefore s a).fronted)
          (s.readU64 (a.ix.ptr + 1)).toNat ∧
        navAfter s' a = insDeposit (navBefore s a) (s.readU64 (a.ix.ptr + 1)).toNat) := by
  obtain ⟨a, hParsed, hPost⟩ := insModule_deposit_share_mint hStack hStackHi hK hRun
  refine ⟨a, hParsed, fun hLayout hLinked hCpi => ?_⟩
  obtain ⟨hPos, hShares, hTotal, hCash, hFronted⟩ := hPost hLayout hLinked hCpi
  refine ⟨hPos, ?_⟩
  simp only [navAfter, insDeposit, navBefore, InsNav.mk.injEq]
  exact ⟨hCash, hFronted, hTotal, hShares⟩

/-! ### Ops 4 and 5 (exit queue) -/

/-- The exit-queue record of the receipt whose data starts at `r`. -/
def queueAt (s : SvmState) (r : Ptr) : InsQueue :=
  { shares := s.readU64 (r + InsRecOff.shares)
    pending := s.readU64 (r + InsRecOff.pendingWithdrawShares)
    requestSlot := s.readU64 (r + InsRecOff.withdrawRequestSlot)
    unlockSlot := s.readU64 (r + InsRecOff.withdrawUnlockSlot)
    exitCap := s.readU64 (r + InsRecOff.exitCapPayout)
    startSlot := s.readU64 (r + InsRecOff.startSlot) }

/-- Op 5 computes exactly `insCancel` on the receipt's exit-queue record at the current slot. -/
theorem cancel_exact {input : Ptr} {s s' : SvmState} (hSpLo : 40 < s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : InsuranceModule.handleCancelWithdraw input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
        queueAt s' (AccountView.dataPtr receipt) = insCancel (queueAt s (AccountView.dataPtr receipt)) s.slot) := by
  obtain ⟨receipt, owner, ix, progId, hParse, hSigner, hOwner, hPost⟩ :=
    compiled_cancelWithdraw_resets_start_slot hSpLo hSpHi h
  refine ⟨receipt, owner, ix, progId, hParse, hSigner, hOwner, fun hMem => ?_⟩
  obtain ⟨hPending, hRequest, hUnlock, hCap, hStart, hShares⟩ := hPost hMem
  simp only [queueAt, insCancel, InsQueue.mk.injEq]
  exact ⟨hShares, hPending, hRequest, hUnlock, hCap, hStart⟩

/-- Op 4 at pool kind 0: the queue words the source theorem pins.  `exitCap` and `startSlot` are not claimed. -/
theorem request_exact_fields {input : Ptr} {s s' : SvmState} (hSpLo : 48 < s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hK : peekPoolKind input s = .ok 0 s)
    (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      (queueAt s (AccountView.dataPtr receipt)).pending = 0 ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
        inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
        inAccMem (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) 8 →
        spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size
          (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
        (queueAt s' (AccountView.dataPtr receipt)).pending = s.readU64 (ix.ptr + 1) ∧
        (queueAt s' (AccountView.dataPtr receipt)).requestSlot = s.slot ∧
        (queueAt s' (AccountView.dataPtr receipt)).unlockSlot.toNat =
          s.slot.toNat + (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat ∧
        (queueAt s' (AccountView.dataPtr receipt)).shares = (queueAt s (AccountView.dataPtr receipt)).shares) := by
  obtain ⟨pool, receipt, owner, mkt, ix, progId, hParse, -, -, -, -, -, -, -, hIdle, -, hPost⟩ :=
    compiled_requestWithdraw_locks_timer hSpLo hSpHi hK h
  refine ⟨pool, receipt, owner, mkt, ix, progId, hParse, hIdle, fun hRec hTot hDelay hDisj => ?_⟩
  obtain ⟨hPending, hRequest, hUnlock, -, -, hShares⟩ := hPost hRec hTot hDelay hDisj
  exact ⟨hPending, hRequest, hUnlock, hShares⟩

end Percolator.Verify.AbstractExactCompanionSpecIns
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCompanionSpecIns."
