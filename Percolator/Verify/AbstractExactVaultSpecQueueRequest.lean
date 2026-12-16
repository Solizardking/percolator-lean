import Percolator.Verify.AbstractExactVaultSpecQueueStore

/-! # Exact Vault Spec Keystone: Op 5 `RequestWithdrawVault` (Issue #171)

`handleRequestWithdrawVault_exact` is the record-level exact spec of the compiled handler: the post vault
record is `requestVault` and the post receipt record is `requestReceipt` of the entry records, every field
determined. The exit cap is `exitCap shares totCap totalShares`, where `totCap` is pinned by the handler's
own `loadFreshPvNav` run. `handleRequestWithdrawVault_ledger` re-derives the queue ledger identity. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecQueueRequest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator Percolator.PercolatorVault
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecQueueAlgebra
open Percolator.Verify.AbstractExactVaultSpecFrame Percolator.Verify.AbstractVaultAmmRewards
open Percolator.Verify.AbstractExactVaultSpecQueueStore

/-- The Op 5 accounts, argument and pricing sub-runs, each pinned by the handler's own equations: the
    parse, the cursor walk, the signer check, the clock read `sC`, the NAV context `pre` and the fresh NAV
    load returning `totCap` in `navOut`. `K` is what is claimed about them. -/
def RequestPins (input : Ptr) (s : SvmState)
    (K : AccountView → AccountView → LeanSVM.ByteSlice → SvmState → SvmState → UInt64 → Prop) : Prop :=
  ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId receipt owner vaultPfl percProg
    mCtx : Ptr) (sC pre navOut : SvmState) (totCap nav : UInt64),
    Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ vault.nextCursor s = .ok receipt s ∧
    nextCursor receipt s = .ok owner s ∧ nextCursor owner s = .ok vaultPfl s ∧
    nextCursor vaultPfl s = .ok percProg s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
    PercolatorVault.getClockSlot s = .ok s.slot sC ∧ pvNavCtx (n - 5) percProg sC = .ok mCtx pre ∧
    loadFreshPvNav vault.dataPtr vaultPfl percProg mCtx s.slot 2 pre = .ok (totCap, nav) navOut ∧
    K vault receipt ix sC navOut totCap

theorem RequestPins.imp {input : Ptr} {s : SvmState}
    {K K' : AccountView → AccountView → LeanSVM.ByteSlice → SvmState → SvmState → UInt64 → Prop}
    (P : RequestPins input s K) (h : ∀ v r ix sC navOut totCap, K v r ix sC navOut totCap →
      K' v r ix sC navOut totCap) : RequestPins input s K' := by
  obtain ⟨n, vault, ix, progId, receipt, owner, vaultPfl, percProg, mCtx, sC, pre, navOut, totCap, nav, p1, p2,
    p3, p4, p5, p6, p7, p8, p9, k⟩ := P
  exact ⟨n, vault, ix, progId, receipt, owner, vaultPfl, percProg, mCtx, sC, pre, navOut, totCap, nav, p1, p2,
    p3, p4, p5, p6, p7, p8, p9, h _ _ _ _ _ _ k⟩

/-- Entry guards of Op 5 on the entry records: a positive request the receipt owns, inside the share
    supply, keeping the dead-share reserve, with no request already queued. -/
structure RequestGuards (v : VaultRec) (r : ReceiptRec) (shares : UInt64) : Prop where
  positive : 0 < shares.toNat
  owned : shares.toNat ≤ r.shares.toNat
  supply : r.shares.toNat ≤ v.totalShares.toNat
  reserve : DEAD_PV_SHARES ≤ v.totalShares - shares
  idle : r.pendingWithdrawShares = 0

/-- Guards and exact post records of a successful Op 5 run, entry records `v`, `r` to post `v'`, `r'`, for
    request `shares` at `slot` with fresh realized capital `totCap`. -/
structure RequestExact (v v' : VaultRec) (r r' : ReceiptRec) (shares slot totCap : UInt64) : Prop where
  vault : v' = requestVault v shares
  receipt : r' = requestReceipt r v shares slot totCap
  guards : RequestGuards v r shares
  unlock : slot.toNat + v.withdrawDelaySlots.toNat < 2 ^ 64
  queue : v.totalPendingShares.toNat + shares.toNat < 2 ^ 64

/-- **Exit cap without wrap**: the stored cap is the `Nat` floor quotient and is at most `totCap`. -/
theorem RequestExact.cap_toNat {v v' : VaultRec} {r r' : ReceiptRec} {shares slot totCap : UInt64}
    (E : RequestExact v v' r r' shares slot totCap) :
    r'.exitCapPayout.toNat = shares.toNat * totCap.toNat / v.totalShares.toNat ∧
      r'.exitCapPayout.toNat ≤ totCap.toNat := by
  have le := Nat.le_trans E.guards.owned E.guards.supply
  rw [E.receipt]
  exact ⟨exitCap_toNat _ _ _ le, exitCap_le _ _ _ le⟩

/-- Op 5 up to the fresh NAV load: the pinned accounts and sub-runs, the entry guards, stack-only frames
    from entry to the clock state and to the NAV output, and the rest of the handler as `requestTail`. -/
theorem request_split {input : Ptr} {s t : SvmState}
    (room : 264 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleRequestWithdrawVault input s = .ok () t) :
    RequestPins input s fun vault receipt ix sC navOut totCap =>
      RequestGuards (VaultRec.read s vault.dataPtr) (ReceiptRec.read s (dataPtr receipt))
        (s.readU64 (ix.ptr + 1)) ∧
      SymFrame (fun _ => False) s sC ∧ SymFrame (fun _ => False) s navOut ∧ 8 ≤ navOut.stackSp.toNat ∧
      s.slot.toNat + (sC.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots)).toNat < 2 ^ 64 ∧
      requestTail vault receipt (s.readU64 (ix.ptr + 1)) s.slot
        (s.slot + sC.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots))
        (s.readU64 (vault.dataPtr + PvOff.totalShares)) totCap navOut = .ok () t := by
  unfold handleRequestWithdrawVault at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup]
  obtain ⟨curSlot, sC, hClk, run⟩ := (bind_ok_iff ..).mp run
  have ⟨hSlot, _, _, _, _⟩ := DoStep.do_getSlot_ok (by omega) hi (pv_getClockSlot_eq _ _ _ hClk)
  subst hSlot
  svm_symexec run
  obtain ⟨mCtx, pre, hCtx, run⟩ := navCtx_bind (n := n - 5) (perc := percProg) run
  obtain ⟨⟨totCap, navDep⟩, navOut, hNav, run⟩ := (bind_ok_iff ..).mp run
  have tail : requestTail vault receipt (s.readU64 (ix.ptr + 1)) s.slot
      (s.slot + sC.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots))
      (s.readU64 (vault.dataPtr + PvOff.totalShares)) totCap navOut = .ok () t := run
  obtain ⟨clkF, clkS⟩ := clock_frame (by omega) hClk
  have c1 := clkS.1
  obtain ⟨ctxF, ctxS, _⟩ := context_frame (by omega) hCtx
  have c2 := ctxS.1
  obtain ⟨navF, navS⟩ := nav_frame (by omega) hNav
  have c3 := navS.1
  exact ⟨n, vault, ix, progId, receipt, owner, vaultPfl, percProg, mCtx, sC, pre, navOut, totCap, navDep,
    hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hreq_6, hClk, hCtx, hNav,
    ⟨UInt64.lt_iff_toNat_lt.mp hreq_17.1.1.1, UInt64.le_iff_toNat_le.mp hreq_17.1.1.2,
      UInt64.le_iff_toNat_le.mp hreq_17.1.2, hreq_17.2, hreq_18⟩,
    clkF, (clkF.trans_false_right ctxF).trans_false_right navF, by omega, hadd, tail⟩

/-- **Op 5 exact spec (Issue #171)**: the accounts and the fresh realized capital `totCap` are the handler's
    own parse, cursor walk and `loadFreshPvNav` run, and under span validity and disjointness of the vault
    and receipt data the post records are exactly the models, with every guard on the entry records. -/
theorem handleRequestWithdrawVault_exact {input : Ptr} {s t : SvmState}
    (room : 264 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleRequestWithdrawVault input s = .ok () t) :
    RequestPins input s fun vault receipt ix _ _ totCap =>
      SpanValid vault.dataPtr PvOff.size → SpanValid (dataPtr receipt) PvRecOff.size →
      spansDisjoint vault.dataPtr PvOff.size (dataPtr receipt) PvRecOff.size →
      RequestExact (VaultRec.read s vault.dataPtr) (VaultRec.read t vault.dataPtr)
        (ReceiptRec.read s (dataPtr receipt)) (ReceiptRec.read t (dataPtr receipt))
        (s.readU64 (ix.ptr + 1)) s.slot totCap := by
  refine (request_split room hi run).imp fun vault receipt ix sC navOut totCap
    ⟨guards, clkF, frame, low, hadd, tail⟩ hv hr hd => ?_
  have aboveV := Nat.le_trans hi hv.1
  have clock : Kept s sC vault.dataPtr PvOff.size [] := Kept.of_frame clkF hv aboveV fun _ _ w => w.elim
  have delay := clock.readU64 (off := PvOff.withdrawDelaySlots) (by decide) rfl
  rw [delay] at hadd tail
  have exact := request_tail_exact low (Nat.le_trans frame.spLe hi) hv hr hd tail
  rw [VaultRec.read_same (Kept.of_frame frame hv aboveV fun _ _ w => w.elim),
    ReceiptRec.read_same (Kept.of_frame frame hr (Nat.le_trans hi hr.1) fun _ _ w => w.elim)] at exact
  exact ⟨exact.vault, exact.receipt, guards, hadd, exact.queue⟩

/-- **Op 5 queue ledger from the exact spec**: the vault queue total grows by exactly the request without
    wrap, the receipt queues exactly the request, share balances are unchanged, and the stored exit cap is
    the `Nat` floor quotient `shares * totCap / totalShares` of the pinned `totCap`. -/
theorem handleRequestWithdrawVault_ledger {input : Ptr} {s t : SvmState}
    (room : 264 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleRequestWithdrawVault input s = .ok () t) :
    RequestPins input s fun vault receipt ix _ _ totCap =>
      SpanValid vault.dataPtr PvOff.size → SpanValid (dataPtr receipt) PvRecOff.size →
      spansDisjoint vault.dataPtr PvOff.size (dataPtr receipt) PvRecOff.size →
      (t.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat =
        (s.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat + (s.readU64 (ix.ptr + 1)).toNat ∧
      t.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares) = s.readU64 (ix.ptr + 1) ∧
      t.readU64 (vault.dataPtr + PvOff.totalShares) = s.readU64 (vault.dataPtr + PvOff.totalShares) ∧
      t.readU64 (dataPtr receipt + PvRecOff.shares) = s.readU64 (dataPtr receipt + PvRecOff.shares) ∧
      (t.readU64 (dataPtr receipt + PvRecOff.exitCapPayout)).toNat = (s.readU64 (ix.ptr + 1)).toNat *
        totCap.toNat / (s.readU64 (vault.dataPtr + PvOff.totalShares)).toNat := by
  refine (handleRequestWithdrawVault_exact room hi run).imp fun vault receipt ix _ _ totCap exact hv hr hd => ?_
  have E := exact hv hr hd
  refine ⟨?_, congrArg ReceiptRec.pendingWithdrawShares E.receipt, congrArg VaultRec.totalShares E.vault,
    congrArg ReceiptRec.shares E.receipt, E.cap_toNat.1⟩
  rw [show t.readU64 (vault.dataPtr + PvOff.totalPendingShares) = _ from
    congrArg VaultRec.totalPendingShares E.vault]
  exact request_pending_toNat _ _ E.queue

end Percolator.Verify.AbstractExactVaultSpecQueueRequest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecQueueRequest."
