import Percolator.Verify.TypedVaultAuditSpecs
import Percolator.Verify.TypedVaultExitLiveness
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.AbstractVaultAmmExitModel
import Percolator.Verify.AbstractExactVaultSpecFrame
import LeanSVM.Verify.Hygiene

/-! Vault AMM exit (issue 91). The matcher has no `exitMode` (state is `exitRequestSlot`/`exitUnlockSlot`),
the IM leg is `remEq < 5 * totalIm` after the pending value leaves, and handler success needs the CPI,
so the `iff` is stated on the guards. -/
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher Percolator.PercolatorVault LeanSVM.Math

namespace Percolator.Verify.AbstractVaultAmmExit
open Percolator.Verify.TypedVaultAuditSpecs Percolator.Verify.TypedVaultExitLiveness

/-- Parse and cursor facts shared by the Op 7 / Op 8 specs. -/
def ParseOk (input : Ptr) (s : SvmState) (n : UInt64) (vault vaultPfl : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : Prop :=
  Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ AccountView.nextCursor vault s = .ok vaultPfl s

/-- `Trigger` read off the vault and vault-portfolio fields of a state. -/
def TriggerAt (s : SvmState) (vault vaultPfl : AccountView) : Prop :=
  Trigger (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat
    (s.readU64 (dataPtr vault + PvOff.totalShares)).toNat (s.readU64 (dataPtr vaultPfl + PflOff.capital)).toNat
    (s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat (s.readU64 (dataPtr vaultPfl + PflOff.totalIm)).toNat

/-- Compiled spec of Op 7: success exposes the exact Nat trigger over the pre-state fields. -/
theorem vault_amm_exit_request_spec {input : Ptr} {s t : SvmState} (hSp : 8 ≤ s.stackSp.toNat)
    (h : handleRequestVaultAmmExit input s = .ok () t) :
    ∃ (n : UInt64) (vault vaultPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      ParseOk input s n vault vaultPfl ix progId ∧
      0 < (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat ∧
      s.readU64 (dataPtr vault + PvOff.totalPendingShares) ≤ s.readU64 (dataPtr vault + PvOff.totalShares) ∧
      (s.readU64 (dataPtr vaultPfl + PflOff.capital)).toNat +
        (s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
      TriggerAt s vault vaultPfl := by
  obtain ⟨vault, vaultPfl, _, _, _, n, ix, progId, hparse, hcur, _, hpend, hle, ⟨pv, _, _, hval, hadd, hg⟩, -⟩ :=
    op7_full_preconditions_and_ungriefability hSp h
  refine ⟨n, vault, vaultPfl, ix, progId, ⟨hparse, hcur⟩, UInt64.lt_iff_toNat_lt.mp hpend, hle, hadd, ?_⟩
  exact (trigger_iff_guard hadd hval).mpr ((vault_amm_exit_trigger_iff _ _ _ _).mp hg)

/-- Explicit headroom: the pending value fits in free cash, and `5 * totalIm` still fits in the equity that
    remains after the pending value leaves. -/
def HeadroomAt (s : SvmState) (vault vaultPfl : AccountView) : Prop :=
  let pend := (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat
  let tot := (s.readU64 (dataPtr vault + PvOff.totalShares)).toNat
  let free := (s.readU64 (dataPtr vaultPfl + PflOff.capital)).toNat
  let locked := (s.readU64 (dataPtr vaultPfl + PflOff.totalLockedMm)).toNat
  let im := (s.readU64 (dataPtr vaultPfl + PflOff.totalIm)).toNat
  0 < tot ∧ pend * (free + locked) / tot ≤ free ∧ 5 * im + pend * (free + locked) / tot ≤ free + locked

/-- Anti-dust: a state with cash and IM headroom is rejected by Op 7 (no trigger). -/
theorem dust_request_cannot_trigger_amm_exit {input : Ptr} {s t : SvmState} (hSp : 8 ≤ s.stackSp.toNat)
    (calm : ∀ (n : UInt64) (vault vaultPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      ParseOk input s n vault vaultPfl ix progId → HeadroomAt s vault vaultPfl) :
    handleRequestVaultAmmExit input s ≠ .ok () t := by
  intro h
  obtain ⟨n, vault, vaultPfl, ix, progId, hparse, -, -, -, trig⟩ := vault_amm_exit_request_spec hSp h
  obtain ⟨htot, cash, imRoom⟩ := calm n vault vaultPfl ix progId hparse
  exact dust_no_trigger_of_headroom htot cash imRoom trig

/-- Op 8 compiled spec: success implies `pending = 0` or no trigger over the pre-state fields. The exact guard
    `iff` (the complement of Op 7's guard) is `vault_amm_exit_cancel_guard_iff`. This is only the one-directional
    spec of the compiled handler, and the CPI callee link is separate (`amm_cancel_clears_exit`). -/
theorem vault_amm_exit_cancel_spec {input : Ptr} {s t : SvmState} (hSp : 8 ≤ s.stackSp.toNat)
    (h : handleCancelVaultAmmExit input s = .ok () t) :
    ∃ (n : UInt64) (vault vaultPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      ParseOk input s n vault vaultPfl ix progId ∧
      (s.readU64 (dataPtr vault + PvOff.totalPendingShares) = 0 ∨
        (s.readU64 (dataPtr vault + PvOff.totalPendingShares) ≤ s.readU64 (dataPtr vault + PvOff.totalShares) ∧
        ¬ TriggerAt s vault vaultPfl)) := by
  obtain ⟨vault, vaultPfl, _, _, _, n, ix, progId, hparse, hcur, hc, -⟩ :=
    op8_full_preconditions_and_symmetric_ungriefability hSp h
  refine ⟨n, vault, vaultPfl, ix, progId, ⟨hparse, hcur⟩, hc.imp id fun ⟨_, hle, pv, _, _, hval, hadd, hcap, him⟩ =>
    ⟨hle, ?_⟩⟩
  exact fun hT => (vault_amm_exit_cancel_guard_iff pv _ _ _).mp ⟨hcap, him⟩
    ((vault_amm_exit_trigger_iff _ _ _ _).mpr ((trigger_iff_guard hadd hval).mp hT))

/-- Standalone matcher-side spec of Op 8's CPI target (`CancelAmmExit`): it clears `exitRequestSlot` /
    `exitUnlockSlot`, reopening normal quoting. It is not linked to the vault's CPI call site: the cross-program
    callee link (the vault's CPI reaching this matcher entry point) is separate work. -/
theorem amm_cancel_clears_exit :
    type_of% @Percolator.Verify.AbstractVaultAmmRewards.compiled_amm_cancelExit_resets_start_slot :=
  @Percolator.Verify.AbstractVaultAmmRewards.compiled_amm_cancelExit_resets_start_slot

private theorem readIf {α β : Type} {c : Prop} [Decidable c] {a : SolanaM α} {x y : α} {f : α → SolanaM β}
    {s t : SvmState} {v : β} (read : a s = .ok x s) (h : (if c then a >>= f else pure y >>= f) s = .ok v t) :
    f (if c then x else y) s = .ok v t := by
  split at h
  all_goals
    rename_i hc
    simpa [hc, Bind.bind, SolanaM.bind, read, pure, SolanaM.pure] using h

private theorem joinUnit {α β : Type} (c : Prop) [Decidable c] (m : SolanaM α) (k : α → SolanaM β) (a : α) :
    (if c then m >>= k else k a) = (if c then m else pure a) >>= k := by
  split
  all_goals rfl

/-- The matcher's `isReducing` test on the entry-state leg, as in `AmmRiskCaps`. -/
def AmmReducing (fData : Ptr) (invSlot : UInt64) (mode takerIsLong : UInt8) (s : SvmState) : Prop :=
  let leg := fData + PflOff.headerSize + invSlot * PflOff.legStride
  let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
  let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
  let buying := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
  ((buying && side == SIDE_LONG && inv > 0) || (!buying && side == SIDE_SHORT && inv > 0)) = true

/-- `requireAmmExitOpen` rejects once a requested exit has unlocked (`exitUnlockSlot ≤ now`). -/
theorem exit_gate_blocks {d : Ptr} {now : UInt64} {sY sX : SvmState} {u : Unit}
    (h : requireAmmExitOpen d now sY = .ok u sX) (hx : sY.readU64 (d + AmmOff.exitRequestSlot) ≠ 0)
    (hu : sY.readU64 (d + AmmOff.exitUnlockSlot) ≤ now) : False :=
  (UInt64.not_lt.mpr hu)
    (Percolator.Verify.AbstractVaultAmmRewards.compiled_amm_exitGate_fails_closed_after_unlock h hx)

open LeanSVM.Verify.WireAuto

/-- A stack-only segment: memory outside the stack is untouched and at most `k` bytes of stack are used. -/
private abbrev Seg (s t : SvmState) (k : Nat) : Prop :=
  MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t k

private theorem Seg.next {s t u : SvmState} {K j k : Nat} (c : Seg s t j) (hr : MathSpecs.StackRoom s K)
    (hk : k + j ≤ K) (g : MathSpecs.StackRoom t k → Seg t u k) : Seg s u (j + k) :=
  have g := g (c.2.room_after (hr.mono hk))
  ⟨CpiBufAuto.stackOnly_trans c.1 g.1, c.2.trans g.2⟩

/-- Symbolically run a stack-only computation `h` and close its `Seg` goal. -/
local macro "seg_run " h:ident : tactic => `(tactic| (
  svm_symexec +split $h:ident using [getClockSlotAndTs] with hF hS
  all_goals first
    | exact ⟨by svm_frame_close, hS.mono (by omega)⟩
    | (subst_vars
       exact ⟨CpiBufAuto.stackOnly_refl _, MathSpecs.StackStep.refl _ _⟩)))

private instance instPureParse (feed : AccountView) (a b c : Ptr) (ft : UInt8) (p q : Bool) (m cs ct : UInt64) :
    SvmPeel.PureOp (parseOracleFeed feed a b c ft p q m cs ct) :=
  ⟨AbstractExactVaultSpecFrame.oracle_pure feed a b c ft p q m cs ct⟩

/-- A pure step leaves the state alone: peel it off a bind without introducing a new state. -/
private theorem pstep {α β : Type} {m : SolanaM α} [SvmPeel.PureOp m] {f : α → SolanaM β} {b : β} {s t : SvmState}
    (h : (m >>= f) s = .ok b t) : ∃ a, m s = .ok a s ∧ f a s = .ok b t :=
  (do_bind_pure_ok_iff SvmPeel.PureOp.pureM ..).mp h

/-- Entry-state reduce-only theorem. The prefix of `oracleAmmQuoteBody` before `requireAmmExitOpen` runs only
    `findPflLegSlotLoop`, `checkedAdd64`, `parseOracleFeed` (all pure), `getClockSlotAndTs` and `mulDiv64*`
    (stack-only, at most 96 bytes of stack), and it has no `storeU*`, so the matcher's `exitRequestSlot` /
    `exitUnlockSlot` (account memory, `inAccMem`) read the same in the entry state `s` and at the gate. Hence a
    requested exit that has unlocked (`exitUnlockSlot ≤ now`) forces `AmmReducing` on the entry state itself:
    every admitted quote after unlock reduces inventory. -/
theorem amm_exit_mode_reduce_only {d sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64} {mode takerIsLong isRamping : UInt8}
    {s s' : SvmState} (hroom : MathSpecs.StackRoom s 128)
    (hq : CpiBufAuto.inAccMem (d + AmmOff.exitRequestSlot) 8) (hu : CpiBufAuto.inAccMem (d + AmmOff.exitUnlockSlot) 8)
    (h : oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode
      takerIsLong isRamping s = .ok () s') :
    ∃ invSlot equity now ts beforeClock beforeFeed,
      findPflLegSlotLoop fData mid 0 s = .ok invSlot s ∧
      checkedAdd64 (s.readU64 (fData + PflOff.capital)) (s.readU64 (fData + PflOff.totalLockedMm)) s =
        .ok equity beforeClock ∧
      getClockSlotAndTs beforeClock = .ok (now, ts) beforeFeed ∧
      (s.readU64 (d + AmmOff.exitRequestSlot) ≠ 0 → s.readU64 (d + AmmOff.exitUnlockSlot) ≤ now →
        AmmReducing fData invSlot mode takerIsLong s) := by
  obtain ⟨invSlot, hSlot, h⟩ := (do_bind_pure_ok_iff SvmPeel.PureOp.pureM ..).mp h
  have h := readIf (a := loadU8 _ _) rfl h
  have h := readIf (a := loadU64 _ _) rfl h
  svm_symexec h 5
  obtain ⟨equity, hEq, h⟩ := pstep h
  obtain ⟨⟨now, ts⟩, beforeFeed, hClock, h⟩ := step_bind h
  have seg : Seg s beforeFeed 40 := by seg_run hClock
  svm_symexec h 4
  obtain ⟨⟨feedP, feedC⟩, -, h⟩ := pstep h
  obtain ⟨maxC, afterConf, hMax, h⟩ := step_bind h
  have seg := seg.next hroom (k := 8) (by omega) fun hr => by seg_run hMax
  obtain ⟨hConf, h⟩ := step_require h
  svm_symexec h 4
  rw [← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
  obtain ⟨x1, t1, hx1, h⟩ := step_bind h
  have seg := seg.next hroom (k := 8) (by omega) fun hr => by seg_run hx1
  obtain ⟨x2, t2, hx2, h⟩ := step_bind h
  have seg := seg.next hroom (k := 8) (by omega) fun hr => by seg_run hx2
  iterate 3 obtain ⟨_, -, h⟩ := pstep h
  extract_lets -underBinder +onlyGivenNames next at h
  simp only [← bind_assoc, joinUnit] at h
  iterate 6 obtain ⟨_, -, h⟩ := pstep h
  extract_lets -underBinder +onlyGivenNames mag buying dt flow at h
  simp only [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
  obtain ⟨z0, v0, hz0, h⟩ := step_bind h
  have seg := seg.next hroom (k := 16) (by omega) fun hr => by seg_run hz0
  dsimp (config := { zeta := false }) only [flow] at h
  extract_lets -underBinder +onlyGivenNames price at h
  simp only [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
  obtain ⟨w0, r0, hw0, h⟩ := step_bind h
  have seg := seg.next hroom (k := 16) (by omega) fun hr => by
    split at hw0
    · obtain ⟨xa, ta, h1, h2⟩ := step_bind hw0
      have q : Seg v0 ta 8 := by
        split at h1
        · seg_run h1
        · split at h1
          all_goals split at h1
          all_goals
            obtain ⟨xc, tc, h5, h6⟩ := step_bind h1
            obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h6
            seg_run h5
      exact q.next hr (k := 8) (by omega) fun hr => by seg_run h2
    · seg_run hw0
  refine ⟨invSlot, equity, now, ts, s, beforeFeed, hSlot, hEq, hClock, ?_⟩
  rcases (do_ite_ok_iff ..).mp h with ⟨red, h⟩ | ⟨red, h⟩
  · exact fun _ _ => red
  · intro hx hu'
    simp only [Bool.eq_false_iff.mpr red, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, sX, hOpen, _⟩ := step_bind h
    exact (exit_gate_blocks hOpen (by rwa [CpiBufAuto.stackOnly_preserves_readU64 seg.1 hq])
      (by rwa [CpiBufAuto.stackOnly_preserves_readU64 seg.1 hu])).elim

/-- The vault-side deltas of the three storing ops are the compiled ones used by `Step`. -/
theorem vault_pending_deltas_compiled :
    type_of% @handleRequestWithdrawVault_totalPendingShares ∧ type_of% @handleCancelWithdrawVault_totalPendingShares ∧
    type_of% @handleWithdrawVault_totalPendingShares :=
  ⟨@handleRequestWithdrawVault_totalPendingShares, @handleCancelWithdrawVault_totalPendingShares,
    @handleWithdrawVault_totalPendingShares⟩

theorem pv_exit_gate_le_fifth {fData : Ptr} {payout equity : UInt64} {s t : SvmState}
    (im : s.readU64 (fData + PflOff.totalIm) ≤ equity / 5)
    (add : checkedAdd64 (s.readU64 (fData + PflOff.capital))
      (s.readU64 (fData + PflOff.totalLockedMm)) s = .ok equity t) :
    pvRequireExitGate fData payout s = .ok () t :=
  (LeanSVM.Verify.bind_ok_iff (checkedAdd64 _ _) _ _ s t).mpr
    ⟨equity, t, add, LeanSVM.Verify.require_succeeds _ _ _ (by simp [im])⟩

/-- Assuming `UnwindProgress` of the inventory measure, some `k ≤ inventory 0` is flat. On that
    SAME post-unwind state `st k`, a flat LP passes the 20% exit gate for every payout, and a queued, matured burn
    within the pending request passes the cap. This proves simultaneous satisfaction of both withdrawal gates on one
    state. The existence of a full compiled `handleWithdrawVault` run is separate (issue 82). -/
theorem vault_amm_exit_enables_lp_withdraw {rData fData : Ptr} {burn live now : UInt64}
    {inventory totalIm : Nat → Nat} {st : Nat → SvmState}
    (progress : UnwindProgress inventory) (flatIm : ∀ k, inventory k = 0 → totalIm k = 0)
    (im : ∀ k, (st k).readU64 (fData + PflOff.totalIm) = (totalIm k).toUInt64)
    (add : ∀ k, ∃ equity t, checkedAdd64 ((st k).readU64 (fData + PflOff.capital))
      ((st k).readU64 (fData + PflOff.totalLockedMm)) (st k) = .ok equity t)
    (pending : ∀ k, (st k).readU64 (rData + PvRecOff.pendingWithdrawShares) > 0)
    (bounded : ∀ k, burn ≤ (st k).readU64 (rData + PvRecOff.pendingWithdrawShares))
    (mature : ∀ k, (st k).readU64 (rData + PvRecOff.withdrawUnlockSlot) ≤ now)
    (arith : ∀ k, ∃ limit t0, Math.mulDiv64 burn ((st k).readU64 (rData + PvRecOff.exitCapPayout))
      ((st k).readU64 (rData + PvRecOff.pendingWithdrawShares)) (st k) = .ok limit t0) :
    ∃ k, k ≤ inventory 0 ∧ inventory k = 0 ∧ (∀ payout, ∃ t, pvRequireExitGate fData payout (st k) = .ok () t) ∧
      ∃ limit t0, pvExitCapLimit rData burn live now (st k) = .ok (min live limit) t0 := by
  obtain ⟨k, hk, hinv, hzero⟩ := pv_amm_unwind_reaches_zero_im inventory totalIm progress flatIm
  obtain ⟨equity, t, hadd⟩ := add k
  obtain ⟨limit, t0, har⟩ := arith k
  exact ⟨k, hk, hinv, fun payout => ⟨t, pv_exit_gate_zero_im (by simp [im k, hzero]) hadd⟩, limit, t0,
    pv_exit_cap_constructive (pending k) (bounded k) (mature k) har⟩

end Percolator.Verify.AbstractVaultAmmExit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultAmmExit."
