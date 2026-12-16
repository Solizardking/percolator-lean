import Percolator.Verify.AbstractVaultSovereignConcState
import Percolator.Verify.TypedVaultAmmExit
import Percolator.Verify.TypedShareLedgerVault

/-!
Per-transaction views of the unified `VaultConcRaw.svm` (Issue #195) and the coinductive concrete
invariant of the PercolatorVault #191 Sovereign Exit instantiation.
- `TxView` ties a transaction serialization to the single `svm`: same slot, same vault and vault
  portfolio keys, and every `u64` word of both accounts' data coincides. Cross-transaction facts
  (for example Op 8 reading `totalPendingShares`) are DERIVED from it, not assumed.
- `ArmW` (Op 7), `CancelW` (Op 8), `DepW` (Op 2) and `UnwindW` (Core `TradeWithMatcher` reducing
  fill) each carry a genuine compiled `dispatch` success on such a view plus the commit relation.
- Dispatched and derived: Op 3 completely, the Op 8 `totalPendingShares = 0` guard, the Op 7
  `0 < totalPendingShares` guard, and the `totalIm` decrease of a fill (read off the Core post-state).
- Modeled (stated premises of the witness bundles, not derived from bytecode): the matcher-side
  `exitRequestSlot` transition of Op 7 (`OracleAmmMatcher.handleRequestAmmExit` requires `0` and
  stores the slot), and the `frame` equations of `DepW` and `UnwindW`. The `run` fields of `DepW`
  and `UnwindW` pin `post` to the compiled result but no proof here consumes them further.
- `ammExitReq` is a committed copy of the AMM context word, not a read of `svm`.
- `VaultConcInv` is the greatest invariant closed under the honest progress obligations: whenever
  the user is queued against open inventory with the open-leg gate closed, an Op 7 (if not armed)
  or a reducing fill (if armed) is available. Both are ASSUMPTIONS packaged in the invariant. The
  fill obligation is the "willing, live counterparty" assumption of `README.md`. The Op 7
  obligation (the compiled trigger accepts and the matcher arms) is a separate assumption.
- No concrete inhabitant of `ArmW`, `UnwindW`, `CancelW` or `DepW` is exhibited in this development.
-/

namespace Percolator.Verify.AbstractVaultSovereignConcTx

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.PercolatorVault
open Percolator.OracleAmmMatcher Percolator.Verify.AbstractSealevelLts
open Percolator.Verify.AbstractVaultCancelPendingGuard Percolator.Verify.TypedVaultAmmExit
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedVaultWithdrawExists
open Percolator.Verify.AbstractVaultSovereignModel Percolator.Verify.AbstractVaultSovereignConcState

/-- A 5-account vault-program transaction (Op 7, Op 8, and the vault prefix of Op 2). -/
structure VaultTx where
  input : Ptr
  pre : SvmState
  post : SvmState
  n : UInt64
  ix : LeanSVM.ByteSlice
  progId : Ptr
  vault : AccountView
  vaultPfl : AccountView
  vaultAuthPda : AccountView
  matcherProg : AccountView
  ammCtx : AccountView

/-- A Core transaction whose account list contains the vault portfolio as the LP portfolio. -/
structure CoreTradeTx where
  input : Ptr
  pre : SvmState
  post : SvmState
  n : UInt64
  first : AccountView
  ix : LeanSVM.ByteSlice
  progId : Ptr
  lpPfl : AccountView

/-- `s` serializes the same vault and vault portfolio accounts as the unified `c.svm`, at the same slot. -/
structure TxView (c : VaultConcRaw) (s : SvmState) (vault vaultPfl : AccountView) : Prop where
  slot : s.slot = c.svm.slot
  vaultKey : readPubkey s (keyPtr vault) = readPubkey c.svm (keyPtr c.wdAccs.vault)
  vaultData : ∀ off : UInt64, off.toNat + 8 ≤ PvOff.size.toNat →
    s.readU64 (dataPtr vault + off) = c.svm.readU64 (dataPtr c.wdAccs.vault + off)
  pflKey : readPubkey s (keyPtr vaultPfl) = readPubkey c.svm (keyPtr c.wdAccs.vaultPfl)
  pflData : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
    s.readU64 (dataPtr vaultPfl + off) = c.svm.readU64 (dataPtr c.wdAccs.vaultPfl + off)

/-- Parse, cursor and account-validity facts of an Op 8 transaction state. -/
def ConcOp8Valid (input : Ptr) (s : SvmState) (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (vault vaultPfl vaultAuthPda matcherProg ammCtx : AccountView) : Prop :=
  Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
  1 ≤ ix.len.toNat ∧ s.readU8 ix.ptr = 8 ∧
  AccountView.nextCursor vault s = .ok vaultPfl s ∧
  AccountView.nextCursor vaultPfl s = .ok vaultAuthPda s ∧
  AccountView.nextCursor vaultAuthPda s = .ok matcherProg s ∧
  AccountView.nextCursor matcherProg s = .ok ammCtx s ∧
  Op8ValidAccounts n s vault vaultPfl vaultAuthPda matcherProg ammCtx progId

/-- A successful compiled vault `dispatch` of opcode `op` on a `TxView` of `c`. -/
structure AmmExitTxOk (c : VaultConcRaw) (op : UInt8) (t : VaultTx) : Prop where
  parse : Input.parseIxOnly t.input t.pre = .ok (t.n, t.vault, t.ix, t.progId) t.pre
  opcode : t.pre.readU8 t.ix.ptr = op
  view : TxView c t.pre t.vault t.vaultPfl
  ammTie : t.pre.readU64 (dataPtr t.ammCtx + AmmOff.exitRequestSlot) = c.ammExitReq
  run : PercolatorVault.dispatch t.input t.pre = .ok () t.post

/-- Op 7 and Op 8 write only the AMM context: commit its `exitRequestSlot` word. -/
def commitAmm (c : VaultConcRaw) (t : VaultTx) : VaultConcRaw :=
  { c with ammExitReq := t.post.readU64 (dataPtr t.ammCtx + AmmOff.exitRequestSlot) }

/-- Dispatched Op 7 (`RequestVaultAmmExit`) arming the AMM exit mode. -/
structure ArmW (c : VaultConcRaw) (t : VaultTx) (c' : VaultConcRaw) : Prop where
  tx : AmmExitTxOk c 7 t
  room : 8 ≤ t.pre.stackSp.toNat
  unarmed : c.ammExitReq = 0
  armedPost : t.post.readU64 (dataPtr t.ammCtx + AmmOff.exitRequestSlot) ≠ 0
  commit : c' = commitAmm c t

/-- Dispatched Op 8 (`CancelVaultAmmExit`). -/
structure CancelW (c : VaultConcRaw) (t : VaultTx) (c' : VaultConcRaw) : Prop where
  tx : AmmExitTxOk c 8 t
  valid : ConcOp8Valid t.input t.pre t.n t.ix t.progId t.vault t.vaultPfl t.vaultAuthPda t.matcherProg t.ammCtx
  commit : c' = commitAmm c t

/-- Dispatched Op 2 (`DepositVault`) by another depositor. `frame` is the modeled commit relation. -/
structure DepW (c : VaultConcRaw) (t : VaultTx) (amt : Nat) (c' : VaultConcRaw) : Prop where
  tx : AmmExitTxOk c 2 t
  vaultPost : ∀ off : UInt64, off.toNat + 8 ≤ PvOff.size.toNat →
    c'.svm.readU64 (dataPtr c'.wdAccs.vault + off) = t.post.readU64 (dataPtr t.vault + off)
  amtPos : 0 < amt
  cap : (absOfConc c).vaultNav + amt ≤ (absOfConc c).depositCap
  frame : absOfConc c' = { depNext amt (absOfConc c) with openGate := ConcOp3Open c' }

/-- Abstract post-state of a fill: only `totalIm`, `vaultNav` and the open-leg gate may change. -/
abbrev unwindAbs (im' nav' : Nat) (g : Prop) (s : VaultAbsState) : VaultAbsState :=
  { s with totalIm := im', vaultNav := nav', openGate := g }

/-- Dispatched Core `TradeWithMatcher` fill against the vault portfolio that reduces its `totalIm`
    (the unwind). `reduces` is a fact about the compiled Core pre-state and post-state. -/
structure UnwindW (c : VaultConcRaw) (t : CoreTradeTx) (c' : VaultConcRaw) : Prop where
  parse : Input.parseIxOnly t.input t.pre = .ok (t.n, t.first, t.ix, t.progId) t.pre
  opcode : t.pre.readU8 t.ix.ptr = IxOp.tradeWithMatcher
  slot : t.pre.slot = c.svm.slot
  pflKey : readPubkey t.pre (keyPtr t.lpPfl) = readPubkey c.svm (keyPtr c.wdAccs.vaultPfl)
  pflPre : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
    t.pre.readU64 (dataPtr t.lpPfl + off) = c.svm.readU64 (dataPtr c.wdAccs.vaultPfl + off)
  run : Core.dispatch t.input t.pre = .ok () t.post
  pflPost : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
    c'.svm.readU64 (dataPtr c'.wdAccs.vaultPfl + off) = t.post.readU64 (dataPtr t.lpPfl + off)
  armed : c.ammExitReq ≠ 0
  reduces : (t.post.readU64 (dataPtr t.lpPfl + PflOff.totalIm)).toNat <
    (t.pre.readU64 (dataPtr t.lpPfl + PflOff.totalIm)).toNat
  frame : absOfConc c' = unwindAbs (absOfConc c').totalIm (absOfConc c').vaultNav (ConcOp3Open c') (absOfConc c)

theorem abs_commitAmm (c : VaultConcRaw) (t : VaultTx) :
    absOfConc (commitAmm c t) = { absOfConc c with
      armed := decide (t.post.readU64 (dataPtr t.ammCtx + AmmOff.exitRequestSlot) ≠ 0),
      openGate := ConcOp3Open (commitAmm c t) } := rfl

/-- Derived from the compiled Op 8 handler through `TxView`: a cancel can only land with no pending shares. -/
theorem cancelW_zero_pending {c c' : VaultConcRaw} {t : VaultTx} (h : CancelW c t c') :
    (absOfConc c).pendingShares = 0 := by
  by_cases hZ : (absOfConc c).pendingShares = 0
  · exact hZ
  · obtain ⟨hp, hLen, hOp, hc1, hc2, hc3, hc4, hAcc⟩ := h.valid
    have hPos : 0 < (t.pre.readU64 (dataPtr t.vault + PvOff.totalPendingShares)).toNat := by
      rw [h.tx.view.vaultData PvOff.totalPendingShares (by decide)]
      exact Nat.pos_of_ne_zero hZ
    have hRun := h.tx.run
    rw [compiled_cancelVaultAmmExit_rejects_while_pending hp hLen hOp ⟨hc1, hc2, hc3, hc4⟩ hAcc hPos] at hRun
    cases hRun

/-- Derived from the compiled Op 7 handler through `TxView`: arming needs a queued withdrawal. -/
theorem armW_pending_pos {c c' : VaultConcRaw} {t : VaultTx} (h : ArmW c t c') :
    0 < (absOfConc c).pendingShares := by
  have run7 := vault_dispatch_request_amm_exit_run h.tx.parse h.tx.opcode h.tx.run
  obtain ⟨n, vault, pfl, ix, progId, ⟨hparse, _⟩, hpos, _⟩ := vault_amm_exit_request_spec h.room run7
  obtain ⟨hv, _⟩ := SvmStep.ok.inj (h.tx.parse.symm.trans hparse)
  cases hv
  rw [h.tx.view.vaultData PvOff.totalPendingShares (by decide)] at hpos
  exact hpos

/-- The abstract `totalIm` strictly decreases across a dispatched reducing fill. -/
theorem unwindW_reduces {c c' : VaultConcRaw} {t : CoreTradeTx} (h : UnwindW c t c') :
    (absOfConc c').totalIm < (absOfConc c).totalIm := by
  have h1 := h.pflPost PflOff.totalIm (by decide)
  have h2 := h.pflPre PflOff.totalIm (by decide)
  have h3 := h.reduces
  rw [← h1, h2] at h3
  exact h3

/-- `I` only contains base-invariant states and is closed under the honest progress obligations. -/
def ExitReadyClosed (K : Nat) (I : VaultConcRaw → Prop) : Prop :=
  ∀ c, I c → VaultConcBase K c ∧
    (NeedsUnwind (absOfConc c) → (absOfConc c).armed = false → ∃ t c', ArmW c t c' ∧ I c') ∧
    (NeedsUnwind (absOfConc c) → (absOfConc c).armed = true → ∃ t c', UnwindW c t c' ∧ I c')

/-- Greatest fixed point of `ExitReadyClosed`. No `flat` or `inact` restriction: `totalIm > 0` is allowed. -/
inductive VaultConcInv (K : Nat) : VaultConcRaw → Prop where
  | mk {c : VaultConcRaw} (I : VaultConcRaw → Prop) : I c → ExitReadyClosed K I → VaultConcInv K c

structure VaultConcState (K : Nat) where
  raw : VaultConcRaw
  inv : VaultConcInv K raw

theorem VaultConcInv.base {K : Nat} {c : VaultConcRaw} (h : VaultConcInv K c) : VaultConcBase K c :=
  match h with
  | .mk _ hI hCl => (hCl c hI).1

theorem VaultConcInv.armReady {K : Nat} {c : VaultConcRaw} (h : VaultConcInv K c)
    (hN : NeedsUnwind (absOfConc c)) (hA : (absOfConc c).armed = false) :
    ∃ t c', ArmW c t c' ∧ VaultConcInv K c' :=
  match h with
  | .mk I hI hCl =>
    let ⟨t, c', hW, hI'⟩ := (hCl c hI).2.1 hN hA
    ⟨t, c', hW, .mk I hI' hCl⟩

theorem VaultConcInv.unwindReady {K : Nat} {c : VaultConcRaw} (h : VaultConcInv K c)
    (hN : NeedsUnwind (absOfConc c)) (hA : (absOfConc c).armed = true) :
    ∃ t c', UnwindW c t c' ∧ VaultConcInv K c' :=
  match h with
  | .mk I hI hCl =>
    let ⟨t, c', hW, hI'⟩ := (hCl c hI).2.2 hN hA
    ⟨t, c', hW, .mk I hI' hCl⟩

/-- A base-invariant state with no pending progress obligation is invariant on its own. -/
theorem inv_of_base {K : Nat} {c : VaultConcRaw} (hB : VaultConcBase K c)
    (hN : ¬ NeedsUnwind (absOfConc c)) : VaultConcInv K c :=
  .mk (fun x => x = c) rfl fun x hx => by
    subst hx
    exact ⟨hB, fun h => absurd h hN, fun h => absurd h hN⟩

theorem adv_preserves_inv {K : Nat} {c : VaultConcRaw} (hInv : VaultConcInv K c)
    (hCap : c.svm.slot.toNat + 1 < UInt64.size)
    (hFlat : (absOfConc c).userPending = 0 ∨ (absOfConc c).totalIm = 0) : VaultConcInv K (advRaw c) :=
  inv_of_base (adv_preserves_base hInv.base hCap hFlat) fun hN => by
    obtain ⟨hP, hI, _⟩ := hN
    rw [abs_advRaw hCap] at hP hI
    dsimp only at hP hI
    omega

end Percolator.Verify.AbstractVaultSovereignConcTx

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignConcTx."
