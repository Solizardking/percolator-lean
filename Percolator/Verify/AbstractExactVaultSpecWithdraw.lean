import Percolator.Verify.AbstractExactVaultSpecWithdrawPay
import Percolator.Verify.AbstractSameSlotPoolVaultWdHelper

/-! # Exact Vault Spec: `handleWithdrawVault` (Op 3, Issue #171)

`handleWithdrawVault_exact`: every successful compiled Op 3 run satisfies `WithdrawExact` under the premises
`WithdrawPre`. With `v`, `r` the vault and receipt records of the ENTRY state `s` and `burn` the instruction
argument:

* the pre-CPI state `sPost` has vault record `withdrawVault v r burn` and receipt record
  `withdrawReceipt r s.slot burn`, every field determined,
* the payout handed to the payment run `hwCpi` is EXACTLY `Quote.payout` of the pricing model
  (`AbstractVaultWithdrawPricing`), `cap` pinned by the handler's `loadFreshPvNav` run,
* the FINAL state `t` has the same two records under `PaidFrame` (zero payout, payout CPI address geometry
  `PayGeom`, or the assumed byte frame `CoreCpiKeeps`).

`Reached a s sPost` exports the frame and stack bound from `s` to `sPost`. The pre-CPI state `sPost` has no
forward run equation of its own here (it is pinned by `hwCpi .. sPost = .ok () t`, `Reached` and its two
records). The pre-NAV state `pre` is pinned
by its frame from the post-clock state and by the NAV run it feeds, not by a run equation of its own (the
reused theorem `withdraw_nav_execution_core` exports no more). -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecWithdraw
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel
open Percolator.Verify.AbstractVaultDustSettleGeom
open Percolator.Verify.AbstractExactVaultSpecWithdrawCommit Percolator.Verify.AbstractExactVaultSpecWithdrawTail
open Percolator.Verify.AbstractExactVaultSpecWithdrawPay
open Percolator.Verify.AbstractVaultWithdrawPricing
open Percolator.Verify.AbstractVaultWithdrawExists (hwB1 hwCpi hwNav)
open Percolator.Verify.AbstractShareLedgerVaultWithdraw (WithdrawEntry)

/-- Vault record after Op 3: `totalShares` burned by `burn`, `totalPendingShares` reduced by the part of
    the queued request this burn consumes, `min burn receipt.pendingWithdrawShares`. -/
def withdrawVault (v : VaultRec) (r : ReceiptRec) (burn : UInt64) : VaultRec :=
  { v with
    totalShares := v.totalShares - burn
    totalPendingShares :=
      UInt64.ofNat (v.totalPendingShares.toNat - min burn.toNat r.pendingWithdrawShares.toNat) }

/-- Receipt record after Op 3 at slot `slot`: accrual, then the burn (close, or shares, `minShares`, queue). -/
def withdrawReceipt (r : ReceiptRec) (slot burn : UInt64) : ReceiptRec :=
  applyRec (accrueRec r slot) (r.shares - burn) burn

/-- Premises of the Op 3 record spec: input geometry (`SettleGeom`), the nine instruction bytes in account
    memory and disjoint from the vault data, at most 255 accounts, 2416 bytes of stack room. -/
structure WithdrawPre (a : SettleAccs) (n : UInt64) (ix : LeanSVM.ByteSlice) (s : SvmState) : Prop where
  geom : SettleGeom a
  ispan : SpanValid ix.ptr 9
  iv : spansDisjoint ix.ptr 9 (dataPtr a.vault) PvOff.size
  count : n.toNat ≤ 255
  room : 2416 ≤ s.stackSp.toNat
  hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat

/-- Exact record-level effect of a successful Op 3 run from entry `s` to final `t`. -/
def WithdrawExact (a : SettleAccs) (ix : LeanSVM.ByteSlice) (s t : SvmState) : Prop :=
  ∃ (sC pre navOut aligned sPost : SvmState) (ctx cap nav mk nm : UInt64),
    let v := VaultRec.read s (dataPtr a.vault)
    let r := ReceiptRec.read s (dataPtr a.receipt)
    let burn := s.readU64 (ix.ptr + 1)
    let q : Quote := ⟨burn, v.totalShares, cap, r.pendingWithdrawShares, r.exitCapPayout, v.withdrawDelaySlots⟩
    PercolatorVault.getClockSlot s = .ok s.slot sC ∧ MemStackOr sC pre (PendFoot a) ∧
    loadFreshPvNav (dataPtr a.vault) a.vaultPfl a.percProg ctx s.slot 0 pre = .ok (cap, nav) navOut ∧
    pvCheckDepositSpotAligned (dataPtr a.vault) a.vaultPfl a.percProg ctx true navOut = .ok () aligned ∧
    hwB1 a ix s.slot cap mk nm aligned = .ok () t ∧
    (0 < burn ∧ burn ≤ r.shares ∧ r.shares ≤ v.totalShares ∧ DEAD_PV_SHARES ≤ v.totalShares - burn) ∧
    (v.withdrawDelaySlots > 0 → r.pendingWithdrawShares > 0 ∧ burn ≤ r.pendingWithdrawShares ∧
      r.withdrawUnlockSlot ≤ s.slot) ∧
    hwCpi a q.payout mk nm sPost = .ok () t ∧
    VaultRec.read sPost (dataPtr a.vault) = withdrawVault v r burn ∧
    ReceiptRec.read sPost (dataPtr a.receipt) = withdrawReceipt r s.slot burn ∧ Reached a s sPost ∧
    SettlePaid a q.payout sPost t ∧
    (PaidFrame a q.payout sPost t → VaultRec.read t (dataPtr a.vault) = withdrawVault v r burn ∧
      ReceiptRec.read t (dataPtr a.receipt) = withdrawReceipt r s.slot burn)

/-- **Op 3 record spec from the clock read and the handler tail `hwNav`**. -/
theorem withdraw_exact {a : SettleAccs} {n slot : UInt64} {ix : LeanSVM.ByteSlice} {s sC t : SvmState}
    (P : WithdrawPre a n ix s) (n11 : 11 ≤ n.toNat) (clock : PercolatorVault.getClockSlot s = .ok slot sC)
    (run : hwNav a n ix slot sC = .ok () t) : WithdrawExact a ix s t := by
  obtain ⟨G, ispan, iv, count, room, hi⟩ := P
  obtain ⟨hSlot, clkF, clkS, _⟩ := AbstractSameSlotPoolVaultWdHelper.wd_clock_extra (by omega) hi clock
  subst hSlot
  have c1 := clkS.1
  have c2 := clkS.2
  obtain ⟨mk, ctx, cap, nav, nm, pre, navOut, aligned, F1, pendNat, navRun, navF, st1, spotF, st2, spotRun, tail,
    _, _, _, _, _, uSp, vSp⟩ := AbstractShareLedgerVaultWithdraw.withdraw_nav_execution_core G.vspan n11 count
      (by omega) (by omega) run
  have d1 := st1.1
  have d2 := st1.2
  have e1 := st2.1
  have e2 := st2.2
  have stk := (navF.to_memStackOr (by omega)).trans_same (spotF.to_memStackOr (by omega))
  have toAl : MemStackOr s aligned (PendFoot a) :=
    ((clkF.weaken (fun _ f => f.elim)).trans_same F1).trans_same (stk.weaken (fun _ f => f.elim))
  have Kv := pend_vault G toAl
  have Kr := pend_receipt G toAl
  have pn := (G.vspan.field_noWrap (off := PvOff.totalPendingShares) (w := 8) (by decide)).1
  have ixKeep {x y : SvmState} (F : MemStackOr x y (PendFoot a)) : y.readU64 (ix.ptr + 1) = x.readU64 (ix.ptr + 1) :=
    keepWord F ispan (by decide) fun z lo up w => by
      unfold PendFoot inSpan at w
      unfold spansDisjoint at iv
      rw [pn] at w
      change _ + 1 ≤ _ at lo
      change _ < _ + 1 + 8 at up
      change _ + 9 ≤ _ ∨ _ + 304 ≤ _ at iv
      change _ + 296 ≤ _ ∧ _ < _ + 296 + 8 at w
      omega
  have aI := ixKeep toAl
  have aSh := Kr.readU64 (off := PvRecOff.shares) (by decide) (by decide)
  have aCap := Kr.readU64 (off := PvRecOff.exitCapPayout) (by decide) (by decide)
  have aPend := Kr.readU64 (off := PvRecOff.pendingWithdrawShares) (by decide) (by decide)
  have aUnl := Kr.readU64 (off := PvRecOff.withdrawUnlockSlot) (by decide) (by decide)
  have aTot := Kv.readU64 (off := PvOff.totalShares) (by decide) (by decide)
  have aDel := Kv.readU64 (off := PvOff.withdrawDelaySlots) (by decide) (by decide)
  obtain ⟨g, gd, sPost, hC, rec, Kb, tot, foot, stP⟩ := b1_records G (by omega) (by omega) tail
  have p1 := stP.1
  have p2 := stP.2
  simp only [quoteAt, aI, aSh, aCap, aPend, aUnl, aTot, aDel] at g gd hC rec tot
  have pendEq : sPost.readU64 (dataPtr a.vault + PvOff.totalPendingShares) =
      UInt64.ofNat ((s.readU64 (dataPtr a.vault + PvOff.totalPendingShares)).toNat -
        min (s.readU64 (ix.ptr + 1)).toNat
          (s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat) := by
    rw [← keepWord (off := PvOff.totalPendingShares) clkF G.vspan (by decide) (fun _ _ _ w => w),
      ← keepWord (off := PvRecOff.pendingWithdrawShares) clkF G.rdata (by decide) (fun _ _ _ w => w),
      ← ixKeep (clkF.weaken (fun _ f => f.elim)), ← pendNat,
      ← keepWord (off := PvOff.totalPendingShares) stk G.vspan (by decide) (fun _ _ _ w => w),
      ← Kb.readU64 (off := PvOff.totalPendingShares) (by decide) (by decide)]
    exact UInt64.ofNat_toNat.symm
  have vEq : VaultRec.read sPost (dataPtr a.vault) = withdrawVault (VaultRec.read s (dataPtr a.vault))
      (ReceiptRec.read s (dataPtr a.receipt)) (s.readU64 (ix.ptr + 1)) := by
    rw [vault_two_words (Kv.trans Kb), tot, pendEq]
    rfl
  have rEq : ReceiptRec.read sPost (dataPtr a.receipt) =
      withdrawReceipt (ReceiptRec.read s (dataPtr a.receipt)) s.slot (s.readU64 (ix.ptr + 1)) := by
    rw [rec, ReceiptRec.read_same Kr]
    rfl
  have paid := compiled_settle_paid (by omega) (by omega) hC
  refine ⟨sC, pre, navOut, aligned, sPost, ctx, cap, nav, mk, nm, clock, F1, navRun, spotRun, tail, g, gd, hC, vEq,
    rEq, Reached.of_head toAl (by omega) (by omega) foot stP, paid, fun frame => ?_⟩
  obtain ⟨tv, tr⟩ := paid_records paid G frame
  rw [tv, tr]
  exact ⟨vEq, rEq⟩

/-- **Exact spec of the compiled `handleWithdrawVault` (Op 3)**: the eleven accounts and the instruction
    slice are the handler's own parse and cursor walk, and under `WithdrawPre` the run satisfies
    `WithdrawExact`. -/
theorem handleWithdrawVault_exact {input : Ptr} {s t : SvmState} (run : handleWithdrawVault input s = .ok () t) :
    ∃ (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr) (a : SettleAccs),
      Input.parseIxOnly input s = .ok (n, a.vault, ix, progId) s ∧
      nextCursor a.vault s = .ok a.receipt s ∧ nextCursor a.receipt s = .ok a.owner s ∧
      nextCursor a.owner s = .ok a.destTok s ∧ nextCursor a.destTok s = .ok a.dex s ∧
      nextCursor a.dex s = .ok a.vaultPfl s ∧ nextCursor a.vaultPfl s = .ok a.vaultAuthPda s ∧
      nextCursor a.vaultAuthPda s = .ok a.mint s ∧ nextCursor a.mint s = .ok a.dexVault s ∧
      nextCursor a.dexVault s = .ok a.tokProg s ∧ nextCursor a.tokProg s = .ok a.percProg s ∧
      (WithdrawPre a n ix s → WithdrawExact a ix s t) := by
  obtain ⟨a, e, slot, sC, _, clock, nav⟩ := AbstractSameSlotPoolVaultWdHelper.wd_entry_extra run
  exact ⟨e.count, e.slice, e.program, a, e.parsed, e.cursor0, e.cursor1, e.cursor2, e.cursor3, e.cursor4, e.cursor5,
    e.cursor6, e.cursor7, e.cursor8, e.cursor9,
    fun P => withdraw_exact P (UInt64.le_iff_toNat_le.mp e.enough.1) clock nav⟩

/-- A burn leaves exactly the remaining shares on the receipt, closed or not. -/
theorem applyRec_shares (r : ReceiptRec) (rem burn : UInt64) : (applyRec r rem burn).shares = rem := by
  unfold applyRec queueRec
  repeat' split
  all_goals first
    | rfl
    | exact Eq.symm ‹_›

/-- **Final-state records of Op 3**. `frame` asks for `PaidFrame` only at a pre-CPI state of THIS run: one
    `Reached` from `s` (so entry-state geometry transports to it) that satisfies `SettlePaid` towards `t`. -/
theorem WithdrawExact.final {a : SettleAccs} {ix : LeanSVM.ByteSlice} {s t : SvmState} (E : WithdrawExact a ix s t)
    (frame : ∀ pay sPost, Reached a s sPost → SettlePaid a pay sPost t → PaidFrame a pay sPost t) :
    VaultRec.read t (dataPtr a.vault) = withdrawVault (VaultRec.read s (dataPtr a.vault))
      (ReceiptRec.read s (dataPtr a.receipt)) (s.readU64 (ix.ptr + 1)) ∧
    ReceiptRec.read t (dataPtr a.receipt) =
      withdrawReceipt (ReceiptRec.read s (dataPtr a.receipt)) s.slot (s.readU64 (ix.ptr + 1)) := by
  obtain ⟨_, _, _, _, sPost, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, reach, paid, fin⟩ := E
  exact fin (frame _ sPost reach paid)

/-- **Final-state records of Op 3 from address geometry alone**: no byte-frame premise, only the payout CPI
    geometry `PayGeom` at the reached pre-CPI state. -/
theorem WithdrawExact.final_geom {a : SettleAccs} {ix : LeanSVM.ByteSlice} {s t : SvmState}
    (E : WithdrawExact a ix s t)
    (geo : ∀ pay sPost, Reached a s sPost → SettlePaid a pay sPost t → PayGeom a pay sPost t) :
    VaultRec.read t (dataPtr a.vault) = withdrawVault (VaultRec.read s (dataPtr a.vault))
      (ReceiptRec.read s (dataPtr a.receipt)) (s.readU64 (ix.ptr + 1)) ∧
    ReceiptRec.read t (dataPtr a.receipt) =
      withdrawReceipt (ReceiptRec.read s (dataPtr a.receipt)) s.slot (s.readU64 (ix.ptr + 1)) :=
  E.final fun pay sPost reach paid => Or.inr (Or.inl (geo pay sPost reach paid))

/-- **Consumer check**: the share ledger of the FINAL state, read off the record spec. Vault and receipt
    shares drop by exactly `burn` and `totalPendingShares` by `min burn receipt.pendingWithdrawShares`. -/
theorem WithdrawExact.ledger {a : SettleAccs} {ix : LeanSVM.ByteSlice} {s t : SvmState} (E : WithdrawExact a ix s t)
    (frame : ∀ pay sPost, Reached a s sPost → SettlePaid a pay sPost t → PaidFrame a pay sPost t) :
    let burn := s.readU64 (ix.ptr + 1)
    t.readU64 (dataPtr a.vault + PvOff.totalShares) = s.readU64 (dataPtr a.vault + PvOff.totalShares) - burn ∧
    t.readU64 (dataPtr a.receipt + PvRecOff.shares) = s.readU64 (dataPtr a.receipt + PvRecOff.shares) - burn ∧
    (t.readU64 (dataPtr a.vault + PvOff.totalPendingShares)).toNat =
      (s.readU64 (dataPtr a.vault + PvOff.totalPendingShares)).toNat -
        min burn.toNat (s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat := by
  obtain ⟨tv, tr⟩ := E.final frame
  have e2 := congrArg ReceiptRec.shares tr
  have e3 := congrArg (fun v => v.totalPendingShares.toNat) tv
  rw [withdrawReceipt, applyRec_shares] at e2
  refine ⟨congrArg VaultRec.totalShares tv, e2, e3.trans ?_⟩
  have lt := (s.readU64 (dataPtr a.vault + PvOff.totalPendingShares)).toNat_lt
  exact UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) lt))

end Percolator.Verify.AbstractExactVaultSpecWithdraw

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecWithdraw."
