import Percolator.Verify.AbstractVaultSettleStage
import LeanSVM.Verify.Hygiene

/-!
# Vault Op 9 queue decrement, live NAV and spot stage (Issue #198)

`settle_nav_extra` runs `stNav` from the post-clock state `s` up to the spot-aligned state `aligned`. It
exports the lockup and maturity checks read at `s` (`SettleNavPre`), the exact `totalPendingShares`
decrement by the whole queued request, the memory frames (only that one vault word and stack memory change),
the stack budget, the NAV and spot run equations, the trailing-market cursor facts, configuration
preservation and the remaining run of `stB1`.
-/

namespace Percolator.Verify.AbstractVaultSettleNav

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator Percolator.PercolatorVault
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultDeposit
open Percolator.Verify.AbstractVaultWithdrawExists (Accs Plain)
open Percolator.Verify.AbstractVaultSettleStage

private theorem count_pfl_len {data n count : Ptr} {pfl : AccountView} {s t : SvmState}
    (run : pvDepositMktCount data pfl n s = .ok count t) :
    s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size := by
  unfold pvDepositMktCount at run
  svm_symexec +split run
  all_goals assumption

/-- Facts of the Op 9 NAV stage that are read at its entry state `s`: lockup elapsed, a request is queued,
    the request has matured, and the vault aggregate covers it. -/
def SettleNavPre (a : Accs) (slot : UInt64) (s : SvmState) : Prop :=
  (s.readU64 (a.receipt.dataPtr + PvRecOff.lastDepositSlot)).toNat +
    (s.readU64 (a.vault.dataPtr + PvOff.lockupSlots)).toNat ≤ slot.toNat ∧
  0 < (s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat ∧
  s.readU64 (a.receipt.dataPtr + PvRecOff.withdrawUnlockSlot) ≤ slot ∧
  (s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat ≤
    (s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat

/-- **Op 9 NAV stage (Issue #198)**: see the module comment. `u` is the state at the NAV load, `v` the state
    after it and `aligned` the state after the spot check. -/
theorem settle_nav_extra {a : Accs} {n slot : UInt64} {s t : SvmState}
    (valid : SpanValid a.vault.dataPtr PvOff.size)
    (enough : 11 ≤ n.toNat) (bound : n.toNat ≤ 255)
    (room : 2296 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : stNav a n slot s = .ok () t) :
    ∃ (mkt ctx cap nav nm : UInt64) (u v aligned : SvmState),
      SettleNavPre a slot s ∧
      MemStackOr s u (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
      (u.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat =
        (s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat -
          (s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat ∧
      Plain s u ∧ 192 ≤ u.stackSp.toNat ∧ u.stackSp.toNat ≤ s.stackSp.toNat ∧
      loadFreshPvNav a.vault.dataPtr a.vaultPfl a.percProg ctx slot 0 u = .ok (cap, nav) v ∧
      SymExec.SymFrame (fun _ => False) u v ∧ 2080 ≤ v.stackSp.toNat ∧ v.stackSp.toNat ≤ s.stackSp.toNat ∧
      pvCheckDepositSpotAligned a.vault.dataPtr a.vaultPfl a.percProg ctx true v = .ok () aligned ∧
      SymExec.SymFrame (fun _ => False) v aligned ∧
      MathSpecs.StackStep s aligned 2296 ∧
      stB1 a (s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)) slot cap mkt nm aligned = .ok () t ∧
      11 + nm.toNat ≤ n.toNat ∧
      (0 < nm → ∃ w, MemStackOr s w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
        nextCursor a.percProg w = .ok mkt w) ∧
      (∃ w, MemStackOr s w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
        w.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size) ∧
      DepositCfg s aligned := by
  unfold stNav at run
  svm_symexec +split run
  all_goals
    obtain ⟨⟨cap, nav⟩, v, navRun, tail⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, aligned, spotRun, tail⟩ := (bind_ok_iff ..).mp tail
    have pendPos : 0 < (s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat :=
      UInt64.lt_iff_toNat_lt.mp hreq_2
    clear hreq_2
    have hLo := hstack.1
    have hHi := hstack.2
    have navEff := vault_nav_stack (by omega) (Nat.le_trans hHi hi) navRun
    have navFrame := navEff.1
    have count : (v.readU64 (mCtx + 16)).toNat ≤ 255 := by
      have stored : v.readU64 (mCtx + 16) = nMkts := by svm_pres_close
      rw [stored]
      have hSub := u64_sub_toNat_noWrap (a := n) (b := 1) (by
        change 1 ≤ n.toNat
        omega)
      exact deposit_count_bound
        (by
          rw [hSub]
          change n.toNat - 1 ≤ 255
          omega)
        (by
          rw [hSub]
          change 10 ≤ n.toNat - 1
          omega) hpvDepositMktCount
    have loaded : v.readU64 (mCtx + 16) = s₅.readU64 (mCtx + 16) := by svm_pres_close
    have nLo := navEff.2.1
    have nHi := navEff.2.2
    have spotEff := deposit_spot_stack (by omega) (Nat.le_trans nHi (Nat.le_trans hHi hi)) count spotRun
    have nmBound : (if (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) == 0) = true
        then n - 11 else s₅.readU64 (mCtx + 16)).toNat ≤ 255 := by
      split
      · rw [u64_sub_toNat_noWrap (a := n) (b := 11) enough]
        change n.toNat - 11 ≤ 255
        omega
      · rw [← loaded]
        exact count
    have countFit : 11 + (if (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) == 0) = true
        then n - 11 else s₅.readU64 (mCtx + 16)).toNat ≤ n.toNat := by
      have hn := UInt64.le_iff_toNat_le.mp hreq_5
      simp only [beq_iff_eq] at nmBound ⊢
      rw [u64_add_toNat_noWrap (by
        change 11 + _ < 2 ^ 64
        omega)] at hn
      exact hn
    have hLock : (s.readU64 (a.receipt.dataPtr + PvRecOff.lastDepositSlot)).toNat +
        (s.readU64 (a.vault.dataPtr + PvOff.lockupSlots)).toNat ≤ slot.toNat := by
      have hge : (s.readU64 (a.receipt.dataPtr + PvRecOff.lastDepositSlot) +
          s.readU64 (a.vault.dataPtr + PvOff.lockupSlots)).toNat ≤ slot.toNat :=
        UInt64.le_iff_toNat_le.mp hreq
      rw [u64_add_toNat_noWrap hadd] at hge
      exact hge
    have hAlSt : MathSpecs.StackStep s aligned 2296 :=
      ⟨by
        have h1 := Nat.le_trans (Nat.sub_le_sub_right hLo 192) nLo
        have h2 := Nat.le_trans (Nat.sub_le_sub_right h1 2080) spotEff.2.1
        rwa [Nat.sub_sub, Nat.sub_sub] at h2, Nat.le_trans spotEff.2.2 (Nat.le_trans nHi hHi)⟩
    have hPlain : Plain s s₅ := by
      rw [hs₅, hs₄, hs₃, hs₂, hs₁]
      exact ⟨_, _, rfl⟩
    have hCfg : DepositCfg s aligned := by
      have cfgNav := deposit_nav_config navRun
      have cfgSpot := deposit_spot_config (by omega) spotRun
      obtain ⟨_, _, heq⟩ := hPlain
      have pre : DepositCfg s s₅ := by
        rw [heq]
        exact ⟨rfl, rfl⟩
      exact ⟨cfgSpot.1.trans (cfgNav.1.trans pre.1), cfgSpot.2.trans (cfgNav.2.trans pre.2)⟩
    refine ⟨_, _, cap, nav, _, _, v, aligned, ⟨hLock, pendPos, hreq_3, hsub⟩,
      by svm_frame_close, ?_, hPlain, by omega, hHi, navRun, navEff.1, by omega, Nat.le_trans nHi hHi, spotRun,
      spotEff.1, hAlSt, tail, countFit, ?_, ⟨s₁, by svm_frame_close, count_pfl_len hpvDepositMktCount⟩, hCfg⟩
    · have stored : s₅.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
          s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) -
            s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) := by svm_pres_close
      rw [stored, u64_sub_toNat_noWrap hsub]
    · intro positive
      first
      | exact ⟨s₁, by svm_frame_close, hcursor⟩
      | have hpos := UInt64.lt_iff_toNat_lt.mp positive
        have nle := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hc)
        change 11 ≤ n.toNat at enough
        change n.toNat ≤ 11 at nle
        change 0 < _ at hpos
        omega

end Percolator.Verify.AbstractVaultSettleNav

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSettleNav."
