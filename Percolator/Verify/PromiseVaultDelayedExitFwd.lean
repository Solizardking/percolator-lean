import Percolator.Verify.PromiseVaultDelayedExitFwdRequest
import Percolator.Verify.PromiseVaultDelayedExitFwdWithdraw

/-!
# PercolatorVault exit queue, forward (#200 G3): cancel, re-request and the delayed exit

Compiled `PercolatorVault.dispatch` as `ConstructiveExitAuto` exit steps and traces, over arbitrary chains:
`vault_cancel_withdraw_exists` (S99), `vault_cancel_and_rerequest_exists`, and `vault_delayed_exit_trace`
(`request → advanceSlot → withdraw` through `delayed_exit`).
Scope: `ExitStep` runs under `serializeTx`, whose `defaultCpiHandler` rejects the Core CPI, so the withdrawal leg is
the zero-payout one (`vault_withdraw_after_delay_exists`): the payout `floor(burn * (capital + totalLockedMm) /
totalShares)` is zero, the payout capital being the portfolio's `capital` plus its `totalLockedMm`.
The burn is partial (`burn < shares`): a full burn closes the receipt and moves lamports, outside the data-only
commit footprint. A paying withdrawal and a full burn are outside this file's scope.
-/

namespace Percolator.Verify.PromiseVaultDelayedExitFwd

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open Percolator.PercolatorVault

variable {P : AgavePolicy} {pid vault receipt owner destTok dex pfl auth mint dexVault tokProg perc : Pubkey}
  {ow : Bool} {tail : List TxAccMeta} {c : Chain} {ix ix₂ : ByteArray} {slot : UInt64}

/-- A slot advance keeps every account view. -/
theorem tick_view (c : Chain) (slot : UInt64) (key : Pubkey) :
    (advanceSlot c slot).acctOrEmpty key = c.acctOrEmpty key := rfl

/-- A slot advance keeps the binding. -/
theorem Receipt.tick (h : Receipt pid vault receipt owner c) (slot : UInt64) :
    Receipt pid vault receipt owner (advanceSlot c slot) :=
  ⟨h.vOwner, h.vSize, h.vMagic, h.rOwner, h.rSize, h.rMagic, h.rVault, h.rOwnerKey⟩

/-- An exit-queue step that leaves the portfolio account alone, then a slot advance, keeps the portfolio flat. -/
theorem FlatNav.kept {c' : Chain} (N : FlatNav vault pfl perc c) (k : Kept pid vault receipt owner c c')
    (hp : c'.acctOrEmpty pfl = c.acctOrEmpty pfl) (slot : UInt64) : FlatNav vault pfl perc (advanceSlot c' slot) :=
  ⟨k.perc.trans N.percKey, k.pfl.trans N.pflKey, hp ▸ N.owner, hp ▸ N.size, hp ▸ N.magic, hp ▸ N.idle,
    hp ▸ N.flat, hp ▸ N.fits⟩

/-- **`CancelWithdrawVault` exists** (S99): for the receipt owner, compiled `dispatch` succeeds on any chain whose
    vault pending total covers the receipt's request. It clears the request and gives the shares back to the total. -/
theorem vault_cancel_withdraw_exists (S : LocalTxSetup c (exitMetas vault receipt owner ow tail) [owner] ix pid)
    (signed : P.Signed [owner])
    (R : Receipt pid vault receipt owner c) (tag : byteArrayRead ix 0 = 6) (packet : 0 < ix.size)
    (pend : u64 (c.acctOrEmpty receipt) 88 ≤ u64 (c.acctOrEmpty vault) 296) :
    ∃ t, ExitStep P pid PercolatorVault.dispatch S exitD t ∧
      Kept pid vault receipt owner c (commitTx c (exitMetas vault receipt owner ow tail) [owner] t) ∧
      u64 ((commitTx c (exitMetas vault receipt owner ow tail) [owner] t).acctOrEmpty receipt) 88 = 0 ∧
      u64 ((commitTx c (exitMetas vault receipt owner ow tail) [owner] t).acctOrEmpty vault) 296 =
        u64 (c.acctOrEmpty vault) 296 - u64 (c.acctOrEmpty receipt) 88 := by
  have fv := S.facts 0 slot!
  have fr := S.facts 1 slot!
  have vfit := fun (n : Nat) (h : n ≤ 304) => (show (S.slots.acct ⟨0, slot!⟩).data.size = 304 from R.vSize) ▸ h
  have rfit := fun (n : Nat) (h : n ≤ 152) => (show (S.slots.acct ⟨1, slot!⟩).data.size = 152 from R.rSize) ▸ h
  have rp := fr.readU64 88 (rfit _ (by decide))
  have vp := fv.readU64 296 (vfit _ (by decide))
  obtain ⟨t, p, ⟨q₁, q₂⟩, k⟩ := commit (P := P) (Q := fun t => t.readU64 ((rd S) + 88) = 0 ∧
      t.readU64 ((vd S) + 296) = S.slots.sPre.readU64 ((vd S) + 296) - S.slots.sPre.readU64 ((rd S) + 88))
      S signed R ((dispatch_sel S packet).2.2 tag) (by
    obtain ⟨rW, vW, oS, vO, rO, vL, rL, vM, rM, rV, rK, vSpan, rSpan, i0, i1, room, align, cross, pad⟩ :=
      entry S R
    have hp := TxForward.fwd_parseStrict3 S.slots PErr.aliasedAccounts slot! (fun j _ => S.nonDup j)
    have sub : (S.slots.sPre.readU64 ((rd S) + PvRecOff.pendingWithdrawShares)).toNat ≤
        (S.slots.sPre.readU64 ((vd S) + PvOff.totalPendingShares)).toNat := by
      have h := pend
      rw [← (show _ = u64 (c.acctOrEmpty receipt) 88 from rp),
        ← (show _ = u64 (c.acctOrEmpty vault) 296 from vp)] at h
      exact UInt64.le_iff_toNat_le.mp h
    have b3 := (rSpan.field_noWrap (off := PvRecOff.startSlot) (w := 8) (by decide)).2.1
    clear rp vp fr vfit rfit
    unfold handleCancelWithdrawVault
    generalize TxSlotBundle.sPre S.slots = sPre at *
    show TxForward.TxExecution _ _ _ _
    iterate 17 svm_fwd_step using [hp, fwd_pvClock]
    rename_i now w _ _ _ _ hmem
    have sub' : (w.readU64 ((rd S) + PvRecOff.pendingWithdrawShares)).toNat ≤
        (w.readU64 ((vd S) + PvOff.totalPendingShares)).toNat := by
      rw [hmem.readU64_outside rSpan (by decide) (fun _ _ h => h), hmem.readU64_outside vSpan (by decide)
        (fun _ _ h => h)]
      exact sub
    have vwM : (w.readU8 (S.slots.slotPtr 0 + ABI.accIsWritableOffset) != 0) = true := by
      rw [hmem.readU8_outside (hdrSpan fv) (off := ABI.accIsWritableOffset) (by decide) (fun h => h)]
      exact vW
    clear sub hp rV rK rM vM rL vL rO vO oS rW R pend signed tag packet room align
    show TxForward.TxExecution _ _ _ _
    iterate 5 svm_fwd_step
    wstep f1 e1 s1
    svm_fwd_step using [fwd_accrue rSpan]
    rename_i _ _ _ _ f2
    wstep f4 e4 s4
    wstep f5 - s5
    wstep f6 - s6
    wstep f7 - s7
    have last := TxForward.fwd_storeU64 (rd S) PvRecOff.startSlot now s7 b3
    obtain ⟨F, r88, -⟩ := queue_frame rSpan f4 f5 f6 f7
    have F1t := ((f2.weaken fun _ => span_mono rSpan (by decide) (by decide) (by decide)).trans_same F).trans_same
      (frame_up rSpan 88 64 _ (by decide) (by decide) (by decide) last.mem)
    exact ⟨(), _, last.weaken (pad _ (by decide)),
      ((hmem.weaken (w2 := exitWrites (rd S) (vd S)) fun _ h => h.elim).trans_same
        (f1.weaken fun _ h => .inr h)).trans_same (F1t.weaken fun _ h => .inl h),
      (last.mem.readU64_outside rSpan (off := PvRecOff.pendingWithdrawShares) (by decide)
        (fun _ hx => span_disj rSpan (.inl (by decide)) (by decide) (by decide) hx)).trans (r88.trans e4.1),
      (F1t.readU64_outside vSpan (off := PvOff.totalPendingShares) (by decide)
        fun x hv hr => cross 88 64 296 8 (by decide) (by decide) x hr hv).trans (e1.1.trans (by
          rw [hmem.readU64_outside rSpan (by decide) (fun _ _ h => h),
            hmem.readU64_outside vSpan (by decide) (fun _ _ h => h)]
          rfl))⟩)
  exact ⟨t, p, k, (p.readU64 ⟨1, slot!⟩ receipt 88 (rfit _ (by decide))).trans q₁,
    (p.readU64 ⟨0, slot!⟩ vault 296 (vfit _ (by decide))).trans (q₂.trans (by
      rw [vp, rp]
      rfl))⟩

/-- **Cancel, then re-request** (S99): the owner cancels, and a fresh `RequestWithdrawVault` commits right after, as
    one `ExitTrace` of compiled `dispatch`. The receipt ends queuing exactly the new request. -/
theorem vault_cancel_and_rerequest_exists
    (S₁ : LocalTxSetup c (exitMetas vault receipt owner false []) [owner] ix pid)
    (S₂ : LocalTxSetup c (M5 vault receipt owner pfl perc) [owner] ix₂ pid)
    (signed : P.Signed [owner]) (R : Receipt pid vault receipt owner c) (N : FlatNav vault pfl perc c)
    (tag₁ : byteArrayRead ix 0 = 6) (packet : 0 < ix.size)
    (pend : u64 (c.acctOrEmpty receipt) 88 ≤ u64 (c.acctOrEmpty vault) 296) (tag₂ : byteArrayRead ix₂ 0 = 5)
    (len : 9 ≤ ix₂.size) (pos : 0 < byteArrayReadU64 ix₂ 1)
    (le : byteArrayReadU64 ix₂ 1 ≤ u64 (c.acctOrEmpty receipt) 72)
    (tot : u64 (c.acctOrEmpty receipt) 72 ≤ u64 (c.acctOrEmpty vault) 152)
    (dead : DEAD_PV_SHARES ≤ u64 (c.acctOrEmpty vault) 152 - byteArrayReadU64 ix₂ 1)
    (due : c.slot.toNat + (u64 (c.acctOrEmpty vault) 264).toNat < 2 ^ 64)
    (fitPend : (u64 (c.acctOrEmpty vault) 296 - u64 (c.acctOrEmpty receipt) 88).toNat +
      (byteArrayReadU64 ix₂ 1).toNat < 2 ^ 64) :
    ∃ c', ExitTrace P pid PercolatorVault.dispatch
        (metaKeys (exitMetas vault receipt owner false []) exitD ++ metaKeys (M5 vault receipt owner pfl perc) exitD)
        ((exitMetas vault receipt owner false []).map TxAccMeta.key ++
          (M5 vault receipt owner pfl perc).map TxAccMeta.key) c c' ∧
      u64 (c'.acctOrEmpty receipt) 88 = byteArrayReadU64 ix₂ 1 ∧
      u64 (c'.acctOrEmpty receipt) 96 = c.slot + u64 (c.acctOrEmpty vault) 264 ∧
      u64 (c'.acctOrEmpty vault) 296 =
        u64 (c.acctOrEmpty vault) 296 - u64 (c.acctOrEmpty receipt) 88 + byteArrayReadU64 ix₂ 1 := by
  obtain ⟨t₁, p₁, k₁, z, v⟩ := vault_cancel_withdraw_exists (P := P) S₁ signed R tag₁ packet pend
  have nv : pfl ≠ vault := S₂.key_ne (i := ⟨3, slot!⟩) (j := ⟨0, slot!⟩) (Fin.ne_of_val_ne (show 3 ≠ 0 by decide))
  have nr : pfl ≠ receipt := S₂.key_ne (i := ⟨3, slot!⟩) (j := ⟨1, slot!⟩) (Fin.ne_of_val_ne (show 3 ≠ 1 by decide))
  have hp := p₁.view pfl (show pfl ∉ [vault, receipt] by simp [nv, nr])
  have N₁ : FlatNav vault pfl perc (commitTx c (exitMetas vault receipt owner false []) [owner] t₁) :=
    ⟨k₁.perc.trans N.percKey, k₁.pfl.trans N.pflKey, hp ▸ N.owner, hp ▸ N.size, hp ▸ N.magic, hp ▸ N.idle,
      hp ▸ N.flat, hp ▸ N.fits⟩
  obtain ⟨t₂, p₂, _, q₁, _, q₂, q₃⟩ := vault_request_withdraw_exists (P := P) (p₁.chain.setup S₂) signed k₁.bound N₁
    tag₂ len pos (k₁.shares ▸ le) (k₁.shares ▸ k₁.totalShares ▸ tot) (k₁.totalShares ▸ dead) z (k₁.delay ▸ due)
    (v ▸ fitPend)
  exact ⟨_, (ExitTrace.step p₁).trans (.step p₂), q₁, q₂.trans (congrArg (c.slot + ·) k₁.delay),
    q₃.trans (congrArg (· + byteArrayReadU64 ix₂ 1) v)⟩

/-- **Delayed exit**: `RequestWithdrawVault`, a slot advance past the unlock slot, then `WithdrawVault` of the queued
    shares, as one `ExitTrace` of compiled `dispatch`. The shares are burned and the queue is cleared.
    Restricted to a partial burn (`part : burn < shares`) with zero payout (`dust`:
    `floor(burn * (capital + totalLockedMm) / totalShares) = 0`, the capital including `totalLockedMm`). -/
theorem vault_delayed_exit_trace (S₁ : LocalTxSetup c (M5 vault receipt owner pfl perc) [owner] ix pid)
    (S₂ : LocalTxSetup c (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc) [owner] ix₂ pid)
    (signed : P.Signed [owner]) (R : Receipt pid vault receipt owner c) (N : FlatNav vault pfl perc c)
    (dexKey : pk (c.acctOrEmpty vault) 40 = dex) (tok : tokProg = splTokenProgId ∨ tokProg = splToken2022ProgId)
    (tag₁ : byteArrayRead ix 0 = 5) (len₁ : 9 ≤ ix.size) (pos : 0 < byteArrayReadU64 ix 1)
    (part : byteArrayReadU64 ix 1 < u64 (c.acctOrEmpty receipt) 72)
    (tot : u64 (c.acctOrEmpty receipt) 72 ≤ u64 (c.acctOrEmpty vault) 152)
    (dead : DEAD_PV_SHARES ≤ u64 (c.acctOrEmpty vault) 152 - byteArrayReadU64 ix 1)
    (idle : u64 (c.acctOrEmpty receipt) 88 = 0)
    (due : c.slot.toNat + (u64 (c.acctOrEmpty vault) 264).toNat < 2 ^ 64)
    (fitPend : (u64 (c.acctOrEmpty vault) 296).toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64)
    (tag₂ : byteArrayRead ix₂ 0 = 3) (len₂ : 9 ≤ ix₂.size) (same : byteArrayReadU64 ix₂ 1 = byteArrayReadU64 ix 1)
    (delay : 0 < u64 (c.acctOrEmpty vault) 264) (wait : c.slot + u64 (c.acctOrEmpty vault) 264 ≤ slot)
    (lock : (u64 (c.acctOrEmpty receipt) 80).toNat + (u64 (c.acctOrEmpty vault) 136).toNat ≤ slot.toNat)
    (dust : (byteArrayReadU64 ix 1).toNat * (u64 (c.acctOrEmpty pfl) 88 + u64 (c.acctOrEmpty pfl) 16).toNat /
      (u64 (c.acctOrEmpty vault) 152).toNat = 0) :
    ∃ c', ExitTrace P pid PercolatorVault.dispatch (metaKeys (M5 vault receipt owner pfl perc) exitD ++
          metaKeys (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc) exitD)
        ((M5 vault receipt owner pfl perc).map TxAccMeta.key ++
          (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc).map TxAccMeta.key) c c' ∧
      c'.slot = slot ∧
      u64 (c'.acctOrEmpty receipt) 88 = 0 ∧
      u64 (c'.acctOrEmpty receipt) 72 = u64 (c.acctOrEmpty receipt) 72 - byteArrayReadU64 ix 1 ∧
      u64 (c'.acctOrEmpty vault) 152 = u64 (c.acctOrEmpty vault) 152 - byteArrayReadU64 ix 1 := by
  have nv : pfl ≠ vault := S₁.key_ne (i := ⟨3, slot!⟩) (j := ⟨0, slot!⟩) (Fin.ne_of_val_ne (show 3 ≠ 0 by decide))
  have nr : pfl ≠ receipt := S₁.key_ne (i := ⟨3, slot!⟩) (j := ⟨1, slot!⟩) (Fin.ne_of_val_ne (show 3 ≠ 1 by decide))
  have waitN : c.slot.toNat ≤ slot.toNat := Nat.le_trans (wait_of_delay due) (UInt64.le_iff_toNat_le.mp wait)
  obtain ⟨t₁, t₂, E, ⟨k, -⟩, z, sh, ts⟩ := delayed_exit (P := P) (d₂ := exitD) (slot := slot) S₁ S₂ waitN
    (vault_request_withdraw_exists S₁ signed R N tag₁ len₁ pos (UInt64.le_of_lt part) tot dead idle due fitPend)
    (fun t₁ p₁ ⟨k, q88, _, q96, q296⟩ S' => by
      have hp := p₁.view pfl (show pfl ∉ [vault, receipt] by simp [nv, nr])
      refine vault_withdraw_after_delay_exists S' signed (k.bound.tick slot) (N.kept k hp slot) (k.dex.trans dexKey) tok
        tag₂ len₂ (same ▸ pos) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [tick_view, same, k.shares]
        exact part
      · simp only [tick_view, k.shares, k.totalShares]
        exact tot
      · simp only [tick_view, same, k.totalShares]
        exact dead
      · simp only [tick_view, same, q88]
      · simp only [tick_view, q88, q296]
        exact UInt64.le_iff_toNat_le.mpr ((u64_add_toNat_noWrap fitPend).symm ▸ Nat.le_add_left _ _)
      · simp only [tick_view, k.lastDeposit, k.lockup]
        exact lock
      · simp only [tick_view, k.delay]
        exact delay
      · simp only [tick_view, q96]
        exact wait
      · simp only [tick_view, same, hp, k.totalShares]
        exact dust)
  simp only [tick_view, same, k.shares, k.totalShares] at sh ts
  exact ⟨_, E.exit, StepPost.slot_eq, z, sh, ts⟩

end Percolator.Verify.PromiseVaultDelayedExitFwd

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseVaultDelayedExitFwd."
