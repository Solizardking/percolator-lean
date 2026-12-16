import Percolator.Verify.AbstractVaultDustSettleGuard
import Percolator.Verify.AbstractSameSlotPoolVaultWdHelper

/-!
Issue #194 (`handleSettleMaturedWithdrawVault`, Op 9): maturity and ledger accounting of every successful
permissionless settle, stated against the ENTRY state `s` and the FINAL state `t` of the handler.

`compiled_settle_matured_accounting` proves `SettleAccounting input s t`. Under the premises `SettlePre`
(serialized-input geometry `SettleGeom`, at most 255 accounts, 2416 bytes of stack room) it gives `SettleRun`,
with every "old" value read at the entry state `s` and `pend = receipt.pendingWithdrawShares`:

* `SettleMatured`: the request exists, `s.slot` is past `withdrawUnlockSlot` and the receipt lockup, and the
  burn bounds hold (`pend <= totalPendingShares`, `pend <= receipt.shares <= totalShares`, dead-share reserve).
* The execution equations from `s` to `t`: clock read, market count and cursor, the handler's own
  `loadFreshPvNav` run (returning `cap`), spot check, `settleWrites` (queue gate, accrual, burn, receipt
  update) to the NAMED pre-CPI state `sPost`, and the payment run `hwCpi` to `t`. No state is existential
  under a frame only.
* The payout is EXACTLY `settlePay cap pend totalShares receipt.exitCapPayout`: the live pro-rata NAV
  `floor(pend * cap / totalShares)` capped by the request-time exit cap (bounds: `settlePay_le`).
* `SettleLedger a s sPost`: `receipt.pendingWithdrawShares = 0`, and `receipt.shares`,
  `vault.totalPendingShares`, `vault.totalShares` each decreased by exactly `pend`.
* `SettlePaid`: the exit gate on `t`, `t = sPost` when the payout is `0`, otherwise ONE Core
  `WithdrawCollateral` CPI whose amount argument is the exact payout.

`SettleRun.final_unique` proves from the predicate alone that `SettleRun` determines `t`, so no fabricated
final state satisfies it. `SettleLedger.final` proves `SettleLedger a s t` ON THE FINAL STATE `t`:
unconditionally when the payout is `0`, and for a paying run under the explicit premise `CoreCpiKeeps` (the
Core CPI of this run does not write vault or receipt data). That premise is NOT derived here. Without it the
ledger words of a paying run are proved on `sPost` only.
-/

open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault Percolator.Verify.AbstractVaultAmmRewards
open Percolator.Verify.AbstractVaultDustSettleGeom Percolator.Verify.AbstractVaultDustSettleGuard

namespace Percolator.Verify.AbstractVaultDustSettleAccounting

/-- Op 9 after the live NAV load: spot alignment, then `settleTail`. -/
def settleAfterNav (a : SettleAccs) (mCtx : Ptr) (pend curSlot cap mktStart nMkts : UInt64) : SolanaM Unit := do
  pvCheckDepositSpotAligned (dataPtr a.vault) a.vaultPfl a.percProg mCtx true
  settleTail a pend curSlot cap mktStart nMkts

/-- Maturity and burn bounds of Op 9, all read at the entry state `s`. -/
def SettleMatured (a : SettleAccs) (s : SvmState) : Prop :=
  let pend := s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
  0 < pend.toNat ∧ s.readU64 (dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot ∧
  (s.readU64 (dataPtr a.receipt + PvRecOff.lastDepositSlot)).toNat +
    (s.readU64 (dataPtr a.vault + PvOff.lockupSlots)).toNat ≤ s.slot.toNat ∧
  pend.toNat ≤ (s.readU64 (dataPtr a.vault + PvOff.totalPendingShares)).toNat ∧
  pend ≤ s.readU64 (dataPtr a.receipt + PvRecOff.shares) ∧
  s.readU64 (dataPtr a.receipt + PvRecOff.shares) ≤ s.readU64 (dataPtr a.vault + PvOff.totalShares) ∧
  DEAD_PV_SHARES ≤ s.readU64 (dataPtr a.vault + PvOff.totalShares) - pend

/-- Ledger words at state `x` relative to the entry state `s`: the request is cleared and the receipt
    shares, vault pending shares and vault total shares each dropped by exactly the queued request. -/
def SettleLedger (a : SettleAccs) (s x : SvmState) : Prop :=
  let pend := (s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat
  x.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
  (x.readU64 (dataPtr a.receipt + PvRecOff.shares)).toNat =
    (s.readU64 (dataPtr a.receipt + PvRecOff.shares)).toNat - pend ∧
  (x.readU64 (dataPtr a.vault + PvOff.totalPendingShares)).toNat =
    (s.readU64 (dataPtr a.vault + PvOff.totalPendingShares)).toNat - pend ∧
  (x.readU64 (dataPtr a.vault + PvOff.totalShares)).toNat =
    (s.readU64 (dataPtr a.vault + PvOff.totalShares)).toNat - pend

/-- Op 9 state after the queue decrement, from the post-clock state `sC`. -/
def settleQueued (a : SettleAccs) (sC : SvmState) : SvmState :=
  sC.writeU64 (dataPtr a.vault + PvOff.totalPendingShares)
    (sC.readU64 (dataPtr a.vault + PvOff.totalPendingShares) -
      sC.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares))

/-- Op 9 state at the live NAV load: `settleQueued` plus the 24-byte market context `(mk, percProg key, nm)`
    allocated at `(settleQueued a sC).stackSp - 24`. -/
def settleCtx (a : SettleAccs) (sC : SvmState) (mk nm : UInt64) : SvmState :=
  let m := (settleQueued a sC).stackSp - 24
  (((withStackSp (settleQueued a sC) m).writeU64 (m + 0) mk).writeU64 (m + 8) (keyPtr a.percProg)).writeU64
    (m + 16) nm

/-- Premises of the Op 9 readbacks: input geometry, serialized account count and stack room at entry. -/
structure SettlePre (a : SettleAccs) (n : UInt64) (s : SvmState) : Prop where
  geom : SettleGeom a
  count : n.toNat ≤ 255
  room : 2416 ≤ s.stackSp.toNat
  hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat

/-- A successful Op 9 run from entry `s` to final `t`. Maturity holds at `s`, and EVERY later state is the
    output of a handler run equation on an already determined input: the clock read (`sC`), the market count
    `nm` and first market cursor `mk` on `settleQueued`, the live NAV load on `settleCtx` (returning `cap`),
    the spot check (`aligned`), then `SettlePayout` (`settleWrites` to the pre-CPI state `sPost` with the
    EXACT payout `settlePay`, and the payment run `hwCpi` to `t`). Derived on top: the ledger words of
    `sPost` and `SettlePaid` for the exact payout written in entry-state words. -/
def SettleRun (a : SettleAccs) (n : UInt64) (s t : SvmState) : Prop :=
  SettleMatured a s ∧ ∃ (sC : SvmState) (mk nm cap nav : UInt64) (navOut aligned sPost : SvmState),
    let pend := s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
    let m := (settleQueued a sC).stackSp - 24
    PercolatorVault.getClockSlot s = .ok s.slot sC ∧
    pvDepositMktCount (dataPtr a.vault) a.vaultPfl (n - 1) (settleQueued a sC) = .ok nm (settleQueued a sC) ∧
    (n > 11 → nextCursor a.percProg (settleQueued a sC) = .ok mk (settleQueued a sC)) ∧ (¬ n > 11 → mk = 0) ∧
    loadFreshPvNav (dataPtr a.vault) a.vaultPfl a.percProg m s.slot 0 (settleCtx a sC mk nm) = .ok (cap, nav) navOut ∧
    pvCheckDepositSpotAligned (dataPtr a.vault) a.vaultPfl a.percProg m true navOut = .ok () aligned ∧
    SettlePayout a s.slot cap pend mk (if sC.readU64 (dataPtr a.vaultPfl + PflOff.totalIm) == 0 then n - 11
      else (settleCtx a sC mk nm).readU64 (m + 16)) aligned sPost t ∧
    SettleLedger a s sPost ∧ SettlePaid a (settlePay cap pend (s.readU64 (dataPtr a.vault + PvOff.totalShares))
      (s.readU64 (dataPtr a.receipt + PvRecOff.exitCapPayout))) sPost t

/-- Full accounting conclusion of a successful Op 9 run, bound to the final state `t`: all eleven accounts
    are the handler's own cursor walk from the parsed input, and `SettleRun` holds under the premises
    `SettlePre`. -/
def SettleAccounting (input : Ptr) (s t : SvmState) : Prop :=
  ∃ (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr) (a : SettleAccs),
    Input.parseIxOnly input s = .ok (n, a.vault, ix, progId) s ∧
    nextCursor a.vault s = .ok a.receipt s ∧ nextCursor a.receipt s = .ok a.owner s ∧
    nextCursor a.owner s = .ok a.destTok s ∧ nextCursor a.destTok s = .ok a.dex s ∧
    nextCursor a.dex s = .ok a.vaultPfl s ∧ nextCursor a.vaultPfl s = .ok a.vaultAuthPda s ∧
    nextCursor a.vaultAuthPda s = .ok a.mint s ∧ nextCursor a.mint s = .ok a.dexVault s ∧
    nextCursor a.dexVault s = .ok a.tokProg s ∧ nextCursor a.tokProg s = .ok a.percProg s ∧
    (SettlePre a n s → SettleRun a n s t)

/-- **No fabricated run (Issue #194)**, proved from the predicate alone: `SettleRun` determines the final
    state. Two final states satisfying it from the same entry state are equal, so no state other than the
    handler's own output (for instance one built from a payout of `0` when `settlePay` is `1`) satisfies it. -/
theorem SettleRun.final_unique {a : SettleAccs} {n : UInt64} {s t t' : SvmState} (r : SettleRun a n s t)
    (r' : SettleRun a n s t') : t = t' := by
  obtain ⟨_, sC, mk, nm, cap, nav, navOut, aligned, sPost, c, k, m1, m0, v, al, ⟨_, _, _, w, p, _⟩, _⟩ := r
  obtain ⟨_, sC', mk', nm', cap', nav', navOut', aligned', sPost', c', k', m1', m0', v', al', ⟨_, _, _, w', p', _⟩,
    _⟩ := r'
  cases c.symm.trans c'
  cases k.symm.trans k'
  have e : mk = mk' := by
    by_cases g : n > 11
    · exact (SvmStep.ok.inj ((m1 g).symm.trans (m1' g))).1
    · exact (m0 g).trans (m0' g).symm
  subst e
  cases v.symm.trans v'
  cases al.symm.trans al'
  cases w.symm.trans w'
  exact (SvmStep.ok.inj (p.symm.trans p')).2

/-- **Final-state ledger (Issue #194)**: in the FINAL state `t` the receipt request is cleared and the receipt
    shares, vault pending shares and vault total shares are each down by exactly the request, whenever the
    payout is `0` (no premise) or the Core CPI leaves vault and receipt data alone (`CoreCpiKeeps`, a
    premise). `led` and `paid` are the last two conjuncts of `SettleRun`. -/
theorem SettleLedger.final {a : SettleAccs} {s sPost t : SvmState} {payout : UInt64} (led : SettleLedger a s sPost)
    (paid : SettlePaid a payout sPost t) (G : SettleGeom a) (keeps : payout = 0 ∨ CoreCpiKeeps a sPost t) :
    SettleLedger a s t := by
  obtain ⟨l1, l2, l3, l4⟩ := led
  have eq := paid.keeps G keeps
  have r1 := keepSpanWord (off := PvRecOff.pendingWithdrawShares) G.rdata (by decide) fun x hx => eq x (Or.inr hx)
  have r2 := keepSpanWord (off := PvRecOff.shares) G.rdata (by decide) fun x hx => eq x (Or.inr hx)
  have v1 := keepSpanWord (off := PvOff.totalPendingShares) G.vspan (by decide) fun x hx => eq x (Or.inl hx)
  have v2 := keepSpanWord (off := PvOff.totalShares) G.vspan (by decide) fun x hx => eq x (Or.inl hx)
  unfold SettleLedger
  rw [r1, r2, v1, v2]
  exact ⟨l1, l2, l3, l4⟩

private instance (vData : Ptr) (vaultPfl : AccountView) (n : UInt64) :
    SvmPeel.PureOp (pvDepositMktCount vData vaultPfl n) := by
  unfold pvDepositMktCount
  infer_instance

/-- **Op 9 accounting (Issue #194)**: every successful permissionless settle satisfies `SettleAccounting`
    on its entry state `s` and FINAL state `t`. -/
theorem compiled_settle_matured_accounting {input : Ptr} {s t : SvmState}
    (h : handleSettleMaturedWithdrawVault input s = .ok () t) : SettleAccounting input s t := by
  unfold handleSettleMaturedWithdrawVault at h
  svm_symexec +split h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, checkSplTokenOwnerPtr]
  all_goals
    refine ⟨n, ix, progId,
      ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg, percProg⟩,
      hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8,
      hcursor_9, fun ⟨G, count, room, hi⟩ => ?_⟩
    obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hSlot, clkF, clkS, _⟩ := AbstractSameSlotPoolVaultWdHelper.wd_clock_extra (by omega) hi hClk
    svm_symexec +split h
  all_goals
    obtain ⟨⟨cap, nav⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
    have hTail : settleAfterNav
        ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg, percProg⟩
        mCtx (sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)) curSlot cap _ _ navOut =
        .ok () t := h
    clear h
    have rdata := G.rdata
    have vspan := G.vspan
    have eP : sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares) =
        s.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares) :=
      keepWord clkF rdata (by decide) (fun _ _ _ w => w)
    have eU : sC.readU64 (dataPtr receipt + PvRecOff.withdrawUnlockSlot) =
        s.readU64 (dataPtr receipt + PvRecOff.withdrawUnlockSlot) :=
      keepWord clkF rdata (by decide) (fun _ _ _ w => w)
    have eD : sC.readU64 (dataPtr receipt + PvRecOff.lastDepositSlot) =
        s.readU64 (dataPtr receipt + PvRecOff.lastDepositSlot) :=
      keepWord clkF rdata (by decide) (fun _ _ _ w => w)
    have eL : sC.readU64 (dataPtr vault + PvOff.lockupSlots) = s.readU64 (dataPtr vault + PvOff.lockupSlots) :=
      keepWord clkF vspan (by decide) (fun _ _ _ w => w)
    have eT : sC.readU64 (dataPtr vault + PvOff.totalPendingShares) =
        s.readU64 (dataPtr vault + PvOff.totalPendingShares) :=
      keepWord clkF vspan (by decide) (fun _ _ _ w => w)
    have hiC : sC.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans clkS.2 hi
    have c1 := clkS.1
    have k1 := hstack.1
    have k2 := hstack.2
    have navEff := AbstractShareLedgerVault.vault_nav_stack (by omega) (by omega) hNav
    have navFrame := navEff.1
    obtain ⟨⟨⟩, aligned, spotRun, tailRun⟩ := (bind_ok_iff ..).mp hTail
    have cnt : (navOut.readU64 (mCtx + 16)).toNat ≤ 255 := by
      have stored : navOut.readU64 (mCtx + 16) = nMkts := by svm_pres_close
      rw [stored]
      have n11 : 11 ≤ n.toNat := UInt64.le_iff_toNat_le.mp hreq.1
      have sub := u64_sub_toNat_noWrap (a := n) (b := 1) (by
        change 1 ≤ n.toNat
        omega)
      refine AbstractShareLedgerVaultDeposit.deposit_count_bound ?_ ?_ hpvDepositMktCount
      · rw [sub]
        change n.toNat - 1 ≤ 255
        omega
      · rw [sub]
        change 10 ≤ n.toNat - 1
        omega
    have n1 := navEff.2.1
    have n2 := navEff.2.2
    have spotEff := AbstractShareLedgerVaultDeposit.deposit_spot_stack (by omega) (by omega) cnt spotRun
    have p1 := spotEff.2.1
    have p2 := spotEff.2.2
    have headF : MemStackOr sC sC₅ (PendFoot ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint,
        dexVault, tokProg, percProg⟩) := by
      unfold PendFoot
      svm_frame_close
    have toAl := ((clkF.weaken (fun _ f => f.elim)).trans_same headF).trans_same
      (((navFrame.to_memStackOr (by omega)).trans_same (spotEff.1.to_memStackOr (by omega))).weaken
        (fun _ f => f.elim))
    rw [eP] at tailRun
    obtain ⟨sPost, pay⟩ := compiled_settle_payout G (by omega) (by omega)
      (G.keepRec toAl (off := PvRecOff.pendingWithdrawShares) (by decide)) tailRun
    obtain ⟨b1, b2, b3, _, cpi, postF, postS, z, sh, tot⟩ := id pay
    have q1 := postS.1
    have q2 := postS.2
    have pendTot : sPost.readU64 (dataPtr vault + PvOff.totalPendingShares) =
        s.readU64 (dataPtr vault + PvOff.totalPendingShares) -
          s.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares) := by
      rw [G.keepPending postF, keepWord ((navFrame.to_memStackOr (by omega)).trans_same
        (spotEff.1.to_memStackOr (by omega))) vspan (by decide) (fun _ _ _ w => w), ← eT, ← eP]
      svm_pres_close
    have aSh := G.keepRec toAl (off := PvRecOff.shares) (by decide)
    have aTot := G.keepShares toAl
    have aCap := G.keepRec toAl (off := PvRecOff.exitCapPayout) (by decide)
    simp only [aSh, aTot, aCap] at b1 b2 b3 sh tot cpi
    have paid := compiled_settle_paid (by omega) (by omega) cpi
    rw [eP] at hreq_33 hsub
    rw [eT] at hsub
    rw [eU, hSlot] at hreq_34
    rw [eD, eL] at hadd hreq_31
    have covNat := UInt64.le_iff_toNat_le.mp (UInt64.le_trans b1 b2)
    have le := UInt64.le_iff_toNat_le.mp hreq_31
    rw [u64_add_toNat_noWrap hadd, hSlot] at le
    subst hsC₅ hsC₄ hsC₃ hsC₂ hmCtx hsC₁ hSlot
    refine ⟨⟨UInt64.lt_iff_toNat_lt.mp hreq_33, hreq_34, le, hsub, b1, b2, b3⟩, sC, _, nMkts, cap, nav, navOut,
      aligned, sPost, hClk, hpvDepositMktCount, ?_, ?_, hNav, spotRun, pay, ⟨z, sh, ?_, ?_⟩, paid⟩
    · first
      | exact fun _ => hcursor_10
      | exact fun g => absurd g hc
    · first
      | exact fun g => absurd hc g
      | exact fun _ => rfl
    · rw [pendTot, u64_sub_toNat_noWrap hsub]
    · rw [tot, u64_sub_toNat_noWrap covNat]

end Percolator.Verify.AbstractVaultDustSettleAccounting

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDustSettleAccounting."
