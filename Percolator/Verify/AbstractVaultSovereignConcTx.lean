import Percolator.Verify.AbstractVaultSovereignConcState
import Percolator.Verify.AbstractVaultAmmExit
import Percolator.Verify.AbstractShareLedgerVaultG

/-!
Per-transaction views of the unified `VaultConcRaw.svm` (Issue #195) and the coinductive concrete
invariant of the PercolatorVault #191 Sovereign Exit instantiation.
- `TxView` ties a transaction serialization to the single `svm`: same slot, same vault and vault
  portfolio keys, and every `u64` word of both accounts' data coincides. Cross-transaction facts
  (for example Op 8 reading `totalPendingShares`) are DERIVED from it, not assumed.
- `ArmW` (Op 7), `CancelW` (Op 8), `DepW` (Op 2) and `UnwindW` (Core `TradeWithMatcher` reducing
  fill) each carry a genuine compiled `dispatch` success on such a view plus the commit relation.
- The viewed accounts are the ones the handlers parse: `AmmTie` (Op 7 and Op 8 cursor chain),
  `DepW.pflCur` and `DepW.amtIx` (Op 2), `UnwindW.unpack` (`TradeWithMatcherPrefixAccs.unpack`).
- Op 7 and Op 8 commit by WRITING the AMM `exitRequestSlot` word of the unified `svm`
  (`setExitReq`). `armed` is read back from `svm`, and the frame is derived from `AmmSep`.
- Dispatched and derived: Op 3 completely, the Op 8 `totalPendingShares = 0` guard, the Op 7
  `0 < totalPendingShares` guard, and the `totalIm` decrease of a fill (read off the Core post-state).
- Modeled (stated premises of the witness bundles, not derived from bytecode): the matcher-side
  `exitRequestSlot` transition of Op 7 (`OracleAmmMatcher.handleRequestAmmExit` requires `0` and
  stores the slot), and the `frame` equations of `DepW` and `UnwindW`. The `run` fields of `DepW`
  and `UnwindW` pin `post` to the compiled result but no proof here consumes them further.
- `VaultConcInv` is the greatest invariant closed under the honest progress obligations: whenever
  the user is queued against open inventory with the open-leg gate closed, an Op 7 (if not armed)
  or a reducing fill (if armed) is available. Both are ASSUMPTIONS packaged in the invariant (the
  "willing, live counterparty" of `README.md`, and that the compiled Op 7 trigger accepts). It is
  also closed under clock ticks inside the cooldown window (`InCooldown`), again an assumption.
- `ArmW` and `UnwindW` have compiled inhabitants in `AbstractVaultInvExitWitness`. `CancelW`, `DepW` do not.
-/

namespace Percolator.Verify.AbstractVaultSovereignConcTx

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.PercolatorVault
open Percolator.OracleAmmMatcher Percolator.Verify.AbstractSealevelLts
open Percolator.Verify.AbstractVaultCancelPendingGuard Percolator.Verify.AbstractVaultAmmExit
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractVaultWithdrawExists
open Percolator.Verify.AbstractVaultSovereignModel Percolator.Verify.AbstractVaultSovereignConcState

/-- A vault-program transaction. For Op 7 and Op 8 the five accounts are the handler's cursor chain.
    Op 2 only uses `vault` and `vaultPfl` (its sixth account, see `DepW.pflCur`). -/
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

/-- A Core transaction whose accounts contain the vault portfolio (`lpPfl`) and its matcher context. -/
structure CoreTradeTx where
  input : Ptr
  pre : SvmState
  post : SvmState
  n : UInt64
  first : AccountView
  ix : LeanSVM.ByteSlice
  progId : Ptr
  lpPfl : AccountView
  mctx : AccountView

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
structure VaultTxOk (c : VaultConcRaw) (op : UInt8) (t : VaultTx) : Prop where
  parse : Input.parseIxOnly t.input t.pre = .ok (t.n, t.vault, t.ix, t.progId) t.pre
  opcode : t.pre.readU8 t.ix.ptr = op
  view : TxView c t.pre t.vault t.vaultPfl
  run : PercolatorVault.dispatch t.input t.pre = .ok () t.post

/-- Op 7 and Op 8 account binding. `c1` to `c4` are the handler's own cursor chain, so `t.vaultPfl`
    and `t.ammCtx` are the accounts the compiled handler parses. `key` and `word` tie the transaction's
    AMM context to the AMM context account of the unified `svm`. -/
structure AmmTie (c : VaultConcRaw) (t : VaultTx) : Prop where
  c1 : AccountView.nextCursor t.vault t.pre = .ok t.vaultPfl t.pre
  c2 : AccountView.nextCursor t.vaultPfl t.pre = .ok t.vaultAuthPda t.pre
  c3 : AccountView.nextCursor t.vaultAuthPda t.pre = .ok t.matcherProg t.pre
  c4 : AccountView.nextCursor t.matcherProg t.pre = .ok t.ammCtx t.pre
  key : readPubkey t.pre (keyPtr t.ammCtx) = readPubkey c.svm (keyPtr c.ammCtx)
  word : t.pre.readU64 (dataPtr t.ammCtx + AmmOff.exitRequestSlot) = c.exitReq
  sep : AmmSep c
  canon : AmmCanon c.svm c.ammCtx c.wdAccs

/-- Op 7 and Op 8 write only the AMM context: write its post `exitRequestSlot` word into `svm`. -/
def commitAmm (c : VaultConcRaw) (t : VaultTx) : VaultConcRaw :=
  setExitReq c (t.post.readU64 (dataPtr t.ammCtx + AmmOff.exitRequestSlot))

/-- Dispatched Op 7 (`RequestVaultAmmExit`) arming the AMM exit mode. -/
structure ArmW (c : VaultConcRaw) (t : VaultTx) (c' : VaultConcRaw) : Prop where
  tx : VaultTxOk c 7 t
  amm : AmmTie c t
  room : 8 ≤ t.pre.stackSp.toNat
  unarmed : c.exitReq = 0
  armedPost : t.post.readU64 (dataPtr t.ammCtx + AmmOff.exitRequestSlot) ≠ 0
  commit : c' = commitAmm c t

/-- Dispatched Op 8 (`CancelVaultAmmExit`). -/
structure CancelW (c : VaultConcRaw) (t : VaultTx) (c' : VaultConcRaw) : Prop where
  tx : VaultTxOk c 8 t
  amm : AmmTie c t
  valid : ConcOp8Valid t.input t.pre t.n t.ix t.progId t.vault t.vaultPfl t.vaultAuthPda t.matcherProg t.ammCtx
  commit : c' = commitAmm c t

/-- Dispatched Op 2 (`DepositVault`) by another depositor. `pflCur` is the handler's cursor chain
    (`vault`, `receipt`, `depositor`, `depositorTok`, `dex`, `vaultPfl`), `amtIx` is the amount word it
    loads (`loadU64 ix.ptr 1`), and `frame` is the modeled commit relation. -/
structure DepW (c : VaultConcRaw) (t : VaultTx) (amt : Nat) (c' : VaultConcRaw) : Prop where
  tx : VaultTxOk c 2 t
  pflCur : ∃ receipt depositor depositorTok dex : AccountView,
    AccountView.nextCursor t.vault t.pre = .ok receipt t.pre ∧
    AccountView.nextCursor receipt t.pre = .ok depositor t.pre ∧
    AccountView.nextCursor depositor t.pre = .ok depositorTok t.pre ∧
    AccountView.nextCursor depositorTok t.pre = .ok dex t.pre ∧
    AccountView.nextCursor dex t.pre = .ok t.vaultPfl t.pre
  amtIx : (t.pre.readU64 (t.ix.ptr + 1)).toNat = amt
  vaultPost : ∀ off : UInt64, off.toNat + 8 ≤ PvOff.size.toNat →
    c'.svm.readU64 (dataPtr c'.wdAccs.vault + off) = t.post.readU64 (dataPtr t.vault + off)
  amtPos : 0 < amt
  cap : (absOfConc c).vaultNav + amt ≤ (absOfConc c).depositCap
  frame : absOfConc c' = { depNext amt (absOfConc c) with openGate := ConcOp3Open c' }

/-- Abstract post-state of a fill: only `totalIm`, `vaultNav` and the open-leg gate may change. -/
abbrev unwindAbs (im' nav' : Nat) (g : Prop) (s : VaultAbsState) : VaultAbsState :=
  { s with totalIm := im', vaultNav := nav', openGate := g }

/-- Dispatched Core `TradeWithMatcher` fill against the vault portfolio that reduces its `totalIm`
    (the unwind). `unpack` makes `t.lpPfl` and `t.mctx` the LP and matcher-context accounts the compiled
    handler unpacks, `mctxKey` and `mctxWord` tie that matcher context to `c.ammCtx`, and `reduces` is
    a fact about the compiled Core pre-state and post-state. -/
structure UnwindW (c : VaultConcRaw) (t : CoreTradeTx) (c' : VaultConcRaw) : Prop where
  parse : Input.parseIxOnly t.input t.pre = .ok (t.n, t.first, t.ix, t.progId) t.pre
  opcode : t.pre.readU8 t.ix.ptr = IxOp.tradeWithMatcher
  slot : t.pre.slot = c.svm.slot
  unpack : ∃ (dex taker owner prog : AccountView) (oix : LeanSVM.ByteSlice) (oprog : Ptr),
    Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack t.input t.pre =
      .ok (dex, taker, owner, t.lpPfl, prog, t.mctx, oix, oprog) t.pre
  mctxKey : readPubkey t.pre (keyPtr t.mctx) = readPubkey c.svm (keyPtr c.ammCtx)
  mctxWord : t.pre.readU64 (dataPtr t.mctx + AmmOff.exitRequestSlot) = c.exitReq
  canon : AmmCanon c.svm c.ammCtx c.wdAccs
  pflKey : readPubkey t.pre (keyPtr t.lpPfl) = readPubkey c.svm (keyPtr c.wdAccs.vaultPfl)
  pflPre : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
    t.pre.readU64 (dataPtr t.lpPfl + off) = c.svm.readU64 (dataPtr c.wdAccs.vaultPfl + off)
  run : Core.dispatch t.input t.pre = .ok () t.post
  pflPost : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
    c'.svm.readU64 (dataPtr c'.wdAccs.vaultPfl + off) = t.post.readU64 (dataPtr t.lpPfl + off)
  armed : c.exitReq ≠ 0
  reduces : (t.post.readU64 (dataPtr t.lpPfl + PflOff.totalIm)).toNat <
    (t.pre.readU64 (dataPtr t.lpPfl + PflOff.totalIm)).toNat
  frame : absOfConc c' = unwindAbs (absOfConc c').totalIm (absOfConc c').vaultNav (ConcOp3Open c') (absOfConc c)

theorem abs_commitAmm {c : VaultConcRaw} (h : AmmSep c) (t : VaultTx) :
    absOfConc (commitAmm c t) = { absOfConc c with
      armed := decide (t.post.readU64 (dataPtr t.ammCtx + AmmOff.exitRequestSlot) ≠ 0),
      openGate := ConcOp3Open (commitAmm c t) } := abs_setExitReq h _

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

/-- Derived from the compiled Op 7 handler through `TxView` and the cursor binding `AmmTie.c1`: the
    exit trigger the handler checked holds on the vault and portfolio words of the unified `svm`. -/
theorem armW_trigger {c c' : VaultConcRaw} {t : VaultTx} (h : ArmW c t c') :
    TriggerAt c.svm c.wdAccs.vault c.wdAccs.vaultPfl := by
  have run7 := vault_dispatch_request_amm_exit_run h.tx.parse h.tx.opcode h.tx.run
  obtain ⟨n, vault, pfl, ix, progId, ⟨hparse, hcur⟩, _, _, _, hT⟩ := vault_amm_exit_request_spec h.room run7
  obtain ⟨hv, _⟩ := SvmStep.ok.inj (h.tx.parse.symm.trans hparse)
  cases hv
  obtain ⟨hp, _⟩ := SvmStep.ok.inj (h.amm.c1.symm.trans hcur)
  cases hp
  unfold TriggerAt at hT ⊢
  rw [h.tx.view.vaultData PvOff.totalPendingShares (by decide), h.tx.view.vaultData PvOff.totalShares (by decide),
    h.tx.view.pflData PflOff.capital (by decide), h.tx.view.pflData PflOff.totalLockedMm (by decide),
    h.tx.view.pflData PflOff.totalIm (by decide)] at hT
  exact hT

/-- The abstract `totalIm` strictly decreases across a dispatched reducing fill. -/
theorem unwindW_reduces {c c' : VaultConcRaw} {t : CoreTradeTx} (h : UnwindW c t c') :
    (absOfConc c').totalIm < (absOfConc c).totalIm := by
  have h1 := h.pflPost PflOff.totalIm (by decide)
  have h2 := h.pflPre PflOff.totalIm (by decide)
  have h3 := h.reduces
  rw [← h1, h2] at h3
  exact h3

/-- `I` only contains base-invariant states and is closed under the honest progress obligations and
    under clock ticks inside the cooldown window of a withdrawal queued against open inventory. -/
def ExitReadyClosed (K : Nat) (I : VaultConcRaw → Prop) : Prop :=
  ∀ c, I c → VaultConcBase K c ∧
    (NeedsUnwind (absOfConc c) → (absOfConc c).armed = false → ∃ t c', ArmW c t c' ∧ I c') ∧
    (NeedsUnwind (absOfConc c) → (absOfConc c).armed = true → ∃ t c', UnwindW c t c' ∧ I c') ∧
    (InCooldown (absOfConc c) → c.svm.slot.toNat + 1 < UInt64.size → I (advRaw c))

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
    let ⟨t, c', hW, hI'⟩ := (hCl c hI).2.2.1 hN hA
    ⟨t, c', hW, .mk I hI' hCl⟩

theorem VaultConcInv.tick {K : Nat} {c : VaultConcRaw} (h : VaultConcInv K c)
    (hC : InCooldown (absOfConc c)) (hCap : c.svm.slot.toNat + 1 < UInt64.size) : VaultConcInv K (advRaw c) :=
  match h with
  | .mk I hI hCl => .mk I ((hCl c hI).2.2.2 hC hCap) hCl

/-- A base-invariant state with no progress obligation and outside the cooldown window is invariant. -/
theorem inv_of_base {K : Nat} {c : VaultConcRaw} (hB : VaultConcBase K c)
    (hN : ¬ NeedsUnwind (absOfConc c)) (hC : ¬ InCooldown (absOfConc c)) : VaultConcInv K c :=
  .mk (fun x => x = c) rfl fun x hx => by
    subst hx
    exact ⟨hB, fun h => absurd h hN, fun h => absurd h hN, fun h => absurd h hC⟩

/-- Clock ticks keep the invariant: by `inv_of_base` when exited or flat, and by the cooldown closure
    of `ExitReadyClosed` when the user is queued against open inventory before maturity. -/
theorem adv_preserves_inv {K : Nat} {c : VaultConcRaw} (hInv : VaultConcInv K c)
    (hCap : c.svm.slot.toNat + 1 < UInt64.size)
    (hFlat : (absOfConc c).userPending = 0 ∨ (absOfConc c).totalIm = 0 ∨
      (absOfConc c).slot < (absOfConc c).unlockSlot) : VaultConcInv K (advRaw c) := by
  by_cases hC : InCooldown (absOfConc c)
  · exact hInv.tick hC hCap
  · refine inv_of_base (adv_preserves_base hInv.base hCap hFlat) (fun hN => ?_) (fun hN => ?_)
    all_goals
      obtain ⟨hP, hI, _⟩ := hN
      rw [abs_advRaw hCap] at hP hI
      dsimp only at hP hI
      exact hC ⟨hP, hI, by omega⟩

end Percolator.Verify.AbstractVaultSovereignConcTx

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignConcTx."
