import Percolator.Verify.AbstractCompanionSuiteAmm

/-!
# Percolator vault companion: init, deposit and withdraw checks
-/

namespace Percolator.Verify.AbstractCompanionSuite

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open LeanSVM.Verify.SvmPeel LeanSVM.Verify.MathAuto
open LeanSVM.Math

local macro "step " h:ident " with " v:rcasesPat st:rcasesPat hr:rcasesPat : tactic =>
  `(tactic| obtain ⟨$v, $st, $hr, $h⟩ := (bind_ok_iff ..).mp $h)
local macro "skipStep " h:ident : tactic => `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff ..).mp $h)

section Vault
open PercolatorVault LeanSVM.CPI

/-- A `let x ← if c then a else b` whose continuation `next` was copied into both arms. -/
theorem iteJoin {α β : Type} {c : Prop} [Decidable c] {x y : SolanaM α} {next : α → SolanaM β}
    {s t : SvmState} {v : β} (h : (if c then x >>= next else y >>= next) s = .ok v t) :
    ((if c then x else y) >>= next) s = .ok v t := by
  by_cases hc : c
  all_goals simpa only [hc, ↓reduceIte] using h

private theorem pvOptIxPure (ix : LeanSVM.ByteSlice) (minLen off : UInt64) :
    PureM (OracleAmmMatcher.ammOptIxU64 ix minLen off) := by
  unfold OracleAmmMatcher.ammOptIxU64
  exact PureM.ite _ (fun _ => PureM.loadU64 _ _) (fun _ => PureM.pure _)

theorem percolatorVault_init_pins_authorities {input : Ptr} {s t : SvmState}
    (h : handleInitVault input s = .ok () t) :
    ∃ (vault payer dex pfl auth fee perc matcher : AccountView) (ix : LeanSVM.ByteSlice)
      (prog : Ptr) (delay : UInt64) (zeroed written beforeCpi : SvmState),
      parseStrict8 input PErr.aliasedAccounts s =
        .ok (vault, payer, dex, pfl, auth, fee, perc, matcher, ix, prog) s ∧
      let d := vault.dataPtr
      let bump := s.readU8 (ix.ptr + 1)
      let count := s.readU8 (ix.ptr + 2)
      OracleAmmMatcher.ammOptIxU64 ix (28 + count.toUInt64 * 8 + 8) (28 + count.toUInt64 * 8) s = .ok delay s ∧
      zeroWords d 0 (PvOff.size >>> 3) s = .ok () zeroed ∧
      (d.toNat + PvOff.size.toNat < 2 ^ 64 →
        ∀ x : UInt64, d.toNat + PvOff.totalShares.toNat ≤ x.toNat →
          x.toNat < d.toNat + PvOff.totalShares.toNat + 8 → zeroed.mem x = 0) ∧
      (do
        storeU32 d PvOff.magic MAGIC_PVAULT
        storeU8 d PvOff.pdaBump bump
        storeU8 d PvOff.allowedCount count
        pubkeyCopy (d + PvOff.percProg) perc.keyPtr
        pubkeyCopy (d + PvOff.dex) dex.keyPtr
        pubkeyCopy (d + PvOff.vaultPortfolio) pfl.keyPtr
        pubkeyCopy (d + PvOff.vaultFeeTok) fee.keyPtr
        pubkeyCopy (d + PvOff.allowedMatcherProg) matcher.keyPtr
        storeU64 d PvOff.lockupSlots (s.readU64 (ix.ptr + 4))
        storeU64 d PvOff.depositCap (s.readU64 (ix.ptr + 12))
        storeU64 d PvOff.minDeposit (s.readU64 (ix.ptr + 20))
        storeU64 d PvOff.withdrawDelaySlots delay) zeroed = .ok () written ∧
      copyPvMarketsLoop (d + PvOff.allowedMarkets) (ix.ptr + 28) 0 count.toUInt64 written = .ok () beforeCpi ∧
      cpiInitPvPortfolio perc dex pfl auth vault.keyPtr bump beforeCpi = .ok () t := by
  unfold handleInitVault at h
  obtain ⟨⟨vault, payer, dex, pfl, auth, fee, perc, matcher, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  dsimp only at h
  svm_peel_ext_all h
  obtain ⟨delay, hDelay, h⟩ := (do_bind_pure_ok_iff (pvOptIxPure _ _ _) ..).mp h
  svm_peel_ext_all h
  step h with checked zeroed hZero
  cases checked
  simp only [bind_ok_iff] at h
  obtain ⟨a, z₁, h₁, b, z₂, h₂, c, z₃, h₃, e, z₄, h₄, f, z₅, h₅, g, z₆, h₆, j, z₇, h₇, k, z₈, h₈, l, z₉, h₉,
    m, z₁₀, h₁₀, m', z₁₁, h₁₁', ⟨⟩, written, h₁₁, ⟨⟩, beforeCpi, hMarkets, h⟩ := h
  refine ⟨vault, payer, dex, pfl, auth, fee, perc, matcher, ix, prog, delay, zeroed, written, beforeCpi,
    hp, hDelay, hZero, fun span x hl hh => ?_, ?_, hMarkets, h⟩
  · have hsize : PvOff.size.toNat = 304 := rfl
    have hsh : PvOff.totalShares.toNat = 152 := rfl
    have hn : (PvOff.size >>> 3).toNat = 38 := rfl
    have hzero : (0 : UInt64).toNat = 0 := rfl
    exact (zeroWords_exact _ _ _ _ _ (by omega) hZero).2.1 x (by omega) (by omega)
  · simp only [bind_ok_iff]
    exact ⟨a, z₁, h₁, b, z₂, h₂, c, z₃, h₃, e, z₄, h₄, f, z₅, h₅, g, z₆, h₆, j, z₇, h₇, k, z₈, h₈, l, z₉, h₉,
      m, z₁₀, h₁₀, m', z₁₁, h₁₁', h₁₁⟩

private theorem freshReceiptJoin {α : Type} {magic : UInt32} {receipt : AccountView}
    {a b c d : SolanaM Unit} {existing : SolanaM α} {next : Unit → SolanaM α} {s t : SvmState} {v : α}
    (h : (if (magic == 0) = true then
      AccountView.isSigner receipt >>= fun signed =>
        SolanaM.require signed Err.missingRequiredSignature >>= fun _ =>
          a >>= fun _ => b >>= fun _ => c >>= fun _ => d >>= next
      else existing) s = .ok v t) (other : existing s = .ok v t → ∃ x st, next x st = .ok v t) :
    (magic = 0 → s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧ ∃ x st, next x st = .ok v t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨hn, h⟩
  · replace h := bind_isSigner_ok h
    obtain ⟨hSig, h⟩ := SvmPeel.bind_require_ok h
    (iterate 3 skipStep h)
    obtain ⟨x, st, _, hNext⟩ := (bind_ok_iff ..).mp h
    exact ⟨fun _ => bne_iff_ne.mp hSig, x, st, hNext⟩
  · exact ⟨fun hz => (hn (beq_iff_eq.mpr hz)).elim, other h⟩

/-- `loadFreshPvNav` returns `cap = capital + totalLockedMm` of its final state, and `nav = cap` only when the
    position-PnL scan summed to `0`. -/
theorem freshNav {d mCtx : Ptr} {pfl perc : AccountView} {slot cap nav : UInt64} {mode : UInt8} {s t : SvmState}
    (h : loadFreshPvNav d pfl perc mCtx slot mode s = .ok (cap, nav) t) :
    cap.toNat = (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
      (t.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat ∧
    (nav = cap → ∃ st, scanPvPflPosPnlLoop pfl.dataPtr mCtx slot 0 0 mode s = .ok 0 st) := by
  unfold loadFreshPvNav at h
  svm_peel_ext_all h
  step h with pnl _ hPnl
  svm_peel_ext_all h
  obtain ⟨he, rfl⟩ := (pure_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨MathAuto.toNat_add_eq ‹_›, fun hEq => ⟨_, (by simpa using hEq : pnl = 0) ▸ hPnl⟩⟩

def DepositChecks (input : Ptr) (s : SvmState) : Prop :=
    ∃ (n : UInt64) (vault receipt : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, prog) s ∧ AccountView.nextCursor vault s = .ok receipt s ∧
      (s.readU32 (receipt.dataPtr + PvRecOff.magic) = 0 → s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧
      ∃ (pfl percProg : AccountView) (mCtx : Ptr) (slot cap : UInt64) (navIn navOut : SvmState),
        loadFreshPvNav vault.dataPtr pfl percProg mCtx slot 1 navIn = .ok (cap, cap) navOut ∧
        ∃ scanOut, scanPvPflPosPnlLoop pfl.dataPtr mCtx slot 0 0 1 navIn = .ok 0 scanOut

private theorem depositChecks {input : Ptr} {s t : SvmState}
    (h : handleDepositVault input s = .ok () t) : DepositChecks input s := by
  unfold handleDepositVault at h
  obtain ⟨⟨n, vault, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  dsimp only at h
  svm_peel_step_ext h
  obtain ⟨receipt, hReceipt, h⟩ := bind_pureM_ok h
  svm_peel_ext_all h
  obtain ⟨hSig, _, _, h⟩ := freshReceiptJoin h fun h => by
    (iterate 5 svm_peel_step_ext h)
    exact ⟨(), _, h⟩
  obtain ⟨_, _, h⟩ := (do_bind_pure_ok_iff (pvOptIxPure _ _ _) ..).mp h
  step h with slot _ _
  step h with _ _ _
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp (iteJoin h)
  step h with mCtx _ _
  (iterate 3 skipStep h)
  obtain ⟨⟨cap, nav⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
  step h with _ _ _
  svm_peel_step_ext h
  have hCapEq : nav = cap := hg
  rw [hCapEq] at hNav
  exact ⟨n, vault, receipt, ix, prog, hp, hReceipt, hSig, _, _, mCtx, slot, cap, _, navOut, hNav, (freshNav hNav).2 rfl⟩

/-- The live withdraw payout is the floor `burn * cap / shares`, given the `8` bytes its division may use. -/
theorem liveFloor {burn cap shares live : UInt64} {s t : SvmState} (room : 8 ≤ s.stackSp.toNat)
    (h : (if cap == 0 then pure 0 else mulDiv64 burn cap shares) s = .ok live t) :
    live.toNat = burn.toNat * cap.toNat / shares.toNat := by
  rcases (do_ite_ok_iff ..).mp h with ⟨hc, h⟩ | ⟨-, h⟩
  · obtain ⟨rfl, -⟩ := (pure_ok_iff ..).mp h
    simp [beq_iff_eq.mp hc]
  · exact (Math.mulDiv64_ok_spec _ _ _ _ _ _ room h).2.1

/-- `WithdrawVault`'s `20%` exit gate on a state: no open IM, or `totalIm ≤ (capital + totalLockedMm) / 5`. -/
def PvExitGate (f : Ptr) (t : SvmState) : Prop := t.readU64 (f + PflOff.totalIm) = 0 ∨ (t.readU64 (f +
    PflOff.totalIm)).toNat ≤ ((t.readU64 (f + PflOff.capital)).toNat + (t.readU64 (f + PflOff.totalLockedMm)).toNat) / 5
/-- **`pv_dust_burn_exit_gate_passes`** (Issue #59): with a zero payout the exit gate succeeds and leaves the state
    unchanged for EVERY `totalIm`. Only the `capital + totalLockedMm` sum must fit in a `u64`. -/
theorem pv_dust_burn_exit_gate_passes (f : Ptr) (s : SvmState) (hFit : (s.readU64 (f + PflOff.capital)).toNat +
    (s.readU64 (f + PflOff.totalLockedMm)).toNat < 2 ^ 64) : pvRequireExitGate f 0 s = .ok () s := by
  unfold pvRequireExitGate
  (iterate 3 refine (bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩)
  exact (bind_ok_iff ..).mpr ⟨_, s, (checkedAdd64_ok_iff ..).mpr ⟨hFit, rfl, MathAuto.toNat_add_eq hFit, rfl⟩, rfl⟩

private theorem exitGate {f : Ptr} {out : UInt64} {s t : SvmState} (h : pvRequireExitGate f out s = .ok () t) :
    t = s ∧ (out ≠ 0 → PvExitGate f t) := by
  unfold pvRequireExitGate at h
  svm_symexec h
  subst hpost
  refine ⟨rfl, fun hn => ?_⟩
  rcases hreq with (hz | hz) | hle
  · exact absurd hz hn
  · exact .inl hz
  · exact .inr (by simpa [MathAuto.toNat_add_eq hadd] using UInt64.le_iff_toNat_le.mp hle)

/-- `handleWithdrawVault` share/NAV bounds plus the Issue #59 exit gate, as one chain of the handler's own steps.
    `receipt`, `owner` and `pfl` are the handler's accounts (cursor chain from `vault` at entry state `s`). `out` is
    the queue-capped payout computed from the live `payout`, and `mid` is the state right after the receipt
    bookkeeping. A zero `out` (dust burn) ends in `mid` itself: no Core CPI ran and the gate changed nothing
    (`pv_dust_burn_exit_gate_passes`: it passes for every `totalIm`), so `vaultPfl` equity and `totalIm` are those of
    `mid`. A positive `out` must leave the final state inside `PvExitGate`. -/
def WithdrawChecks (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, prog) s ∧
      ∃ (receipt owner destTok dex pfl percProg : AccountView) (mCtx : Ptr) (slot cap nav out payout : UInt64)
          (navIn freshOut navOut queueIn queueOut afterPre afterBurn mid : SvmState),
        vault.nextCursor s = .ok receipt s ∧ receipt.nextCursor s = .ok owner s ∧ owner.nextCursor s = .ok destTok s ∧
        destTok.nextCursor s = .ok dex s ∧ dex.nextCursor s = .ok pfl s ∧
        loadFreshPvNav vault.dataPtr pfl percProg mCtx slot 0 navIn = .ok (cap, nav) freshOut ∧
        pvCheckDepositSpotAligned vault.dataPtr pfl percProg mCtx true freshOut = .ok () navOut ∧
        let burn := navOut.readU64 (ix.ptr + 1)
        let shares := navOut.readU64 (vault.dataPtr + PvOff.totalShares)
        0 < burn ∧ burn ≤ shares ∧ DEAD_PV_SHARES ≤ shares - burn ∧
        ((cap = 0 ∧ payout = 0 ∧ queueIn = navOut) ∨
          (cap ≠ 0 ∧ mulDiv64 burn cap shares navOut = .ok payout queueIn)) ∧
        (8 ≤ navOut.stackSp.toNat →
          payout.toNat = pvWithdrawPayoutNat burn.toNat shares.toNat cap.toNat ∧ payout.toNat ≤ cap.toNat) ∧
        pvQueuedPayout receipt.dataPtr (queueIn.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots)) burn payout slot
          queueIn = .ok out queueOut ∧
        accruePvReceipt receipt.dataPtr slot queueOut = .ok () afterPre ∧
        storeU64 vault.dataPtr PvOff.totalShares (shares - burn) afterPre = .ok () afterBurn ∧
        pvApplyWithdrawReceipt receipt owner (navOut.readU64 (receipt.dataPtr + PvRecOff.shares) - burn) burn
          afterBurn = .ok () mid ∧
        (out = 0 → t = mid) ∧ (out ≠ 0 → PvExitGate pfl.dataPtr t)

private theorem withdrawChecks {input : Ptr} {s t : SvmState}
    (h : handleWithdrawVault input s = .ok () t) : WithdrawChecks input s t := by
  unfold handleWithdrawVault at h
  obtain ⟨⟨n, vault, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  dsimp only at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨receipt, hReceipt, h⟩ := bind_pureM_ok h
  obtain ⟨owner, hOwner, h⟩ := bind_pureM_ok h
  obtain ⟨destTok, hDest, h⟩ := bind_pureM_ok h
  obtain ⟨dex, hDex, h⟩ := bind_pureM_ok h
  obtain ⟨pfl, hPfl, h⟩ := bind_pureM_ok h
  (iterate 42 skipStep h)
  step h with slot _ _
  (iterate 13 skipStep h)
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp (iteJoin h)
  step h with mCtx _ _
  (iterate 6 skipStep h)
  obtain ⟨⟨cap, nav⟩, freshOut, hNav, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, navOut, hSpot, h⟩ := (bind_ok_iff ..).mp h
  (iterate 3 replace h := SvmPeel.bind_loadU64_ok h)
  obtain ⟨hb, h⟩ := SvmPeel.bind_require_ok h
  svm_norm_guard hb
  obtain ⟨payout, queueIn, hLive, h⟩ := (bind_ok_iff ..).mp (iteJoin h)
  have hPayout : (cap = 0 ∧ payout = 0 ∧ queueIn = navOut) ∨ (cap ≠ 0 ∧ mulDiv64 (navOut.readU64 (ix.ptr + 1)) cap
      (navOut.readU64 (vault.dataPtr + PvOff.totalShares)) navOut = .ok payout queueIn) := by
    rcases (do_ite_ok_iff ..).mp hLive with ⟨hc, hZero⟩ | ⟨hc, hDiv⟩
    · obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hZero
      exact .inl ⟨beq_iff_eq.mp hc, rfl, rfl⟩
    · exact .inr ⟨fun hz => hc (beq_iff_eq.mpr hz), hDiv⟩
  replace h := SvmPeel.bind_loadU64_ok h
  step h with out queueOut hQueue
  obtain ⟨⟨⟩, afterPre, hAccrue, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, afterBurn, hBurn, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, mid, hApply, h⟩ := (bind_ok_iff ..).mp h
  have hBurnTotal :
      (navOut.readU64 (ix.ptr + 1)).toNat ≤ (navOut.readU64 (vault.dataPtr + PvOff.totalShares)).toNat :=
    Nat.le_trans (le_iff_toNat.mp hb.1.1.2) (le_iff_toNat.mp hb.1.2)
  refine ⟨n, vault, ix, prog, hp, receipt, owner, destTok, dex, pfl, _, mCtx, slot, cap, nav, out, payout, _, freshOut,
    navOut, queueIn, queueOut, afterPre, afterBurn, mid, hReceipt, hOwner, hDest, hDex, hPfl, hNav, hSpot, hb.1.1.1,
    le_iff_toNat.mpr hBurnTotal, hb.2, hPayout, fun room => ?_, hQueue, hAccrue, hBurn, hApply, ?_⟩
  · have he : payout.toNat = pvWithdrawPayoutNat (navOut.readU64 (ix.ptr + 1)).toNat
        (navOut.readU64 (vault.dataPtr + PvOff.totalShares)).toNat cap.toNat := by
      have htPos : (navOut.readU64 (vault.dataPtr + PvOff.totalShares)).toNat ≠ 0 := by
        have := lt_iff_toNat.mp hb.1.1.1
        omega
      simpa [pvWithdrawPayoutNat, htPos] using liveFloor room hLive
    exact ⟨he, he ▸ pv_withdraw_le_capital _ _ _ hBurnTotal⟩
  · rcases (do_ite_ok_iff ..).mp h with ⟨hc, h⟩ | ⟨hc, h⟩
    · (iterate 10 skipStep h)
      exact ⟨fun hz => absurd (hz ▸ hc) (by decide), fun hn => (exitGate h).2 hn⟩
    · exact ⟨fun _ => (exitGate h).1, fun hn => absurd (UInt64.pos_iff_ne_zero.mpr hn) hc⟩

theorem percolatorVault_deposit_withdraw_nav_bounds {input : Ptr} {s t : SvmState} :
    (handleDepositVault input s = .ok () t → DepositChecks input s) ∧
    (handleWithdrawVault input s = .ok () t → WithdrawChecks input s t) :=
  ⟨depositChecks, withdrawChecks⟩

end Vault

end Percolator.Verify.AbstractCompanionSuite

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompanionSuite."
