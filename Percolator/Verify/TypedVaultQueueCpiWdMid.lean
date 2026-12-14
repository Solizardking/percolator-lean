import Percolator.Verify.TypedSameSlotPoolVaultWdSteps
import Percolator.Verify.TypedVaultQueueCpiPriv
import Percolator.Verify.TypedVaultQueueCpiStagePriv
import Percolator.Verify.TypedVaultQueueNiSteps
import LeanSVM.Verify.Hygiene

/-!
Pure VM mid-stage lemmas for `PercolatorVault` Op 3 (`WithdrawVault`):
1. `wd_nav_priv_cap`: `hwNav` with `PrivCfg`, `loadFreshPvNav`, `11 + nm ≤ n`, and `mkt` cursor.
2. `pvQueuedPayout_exact`: exact `pvQueuedPayout` evaluation when `0 < delay.toNat` + `PrivCfg`.
3. `wd_b1_exact_queued`: `hwB1` with `PrivCfg`, generic payout bound, AND exact queued payout
   equality `payout.toNat = proratedClaimPayout burn cap tot exitCap pend` when `0 < delay.toNat`.
-/

namespace Percolator.Verify.TypedVaultQueueCpiWdMid

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedShareLedgerVaultDeposit
open Percolator.Verify.TypedShareLedgerVaultWithdraw Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedSameSlotPoolVaultDepCfg
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedVaultQueueCpiPriv Percolator.Verify.TypedVaultQueueCpiStagePriv
open Percolator.Verify.TypedSameSlotPoolVaultWdSteps

/-- `hwNav` preserves `PrivCfg`, runs `loadFreshPvNav`, checks `11 + nm ≤ n`,
and provides the `mkt` cursor when `0 < nm`. -/
theorem wd_nav_priv_cap {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {n slot : UInt64}
    {ix : LeanSVM.ByteSlice} {s t : SvmState}
    (enough : 11 ≤ n.toNat) (bound : n.toNat ≤ 255)
    (room : 2296 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwNav a n ix slot s = .ok () t) :
    ∃ (mkt ctx cap nav nm : UInt64) (u v aligned : SvmState),
      MemStackOr s u (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
      MemStackOr s aligned (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
      192 ≤ u.stackSp.toNat ∧ u.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      loadFreshPvNav a.vault.dataPtr a.vaultPfl a.percProg ctx slot 0 u = .ok (cap, nav) v ∧
      MathSpecs.StackStep s aligned 2296 ∧
      11 + nm.toNat ≤ n.toNat ∧
      (0 < nm → ∃ w, MemStackOr s w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
        AccountView.nextCursor a.percProg w = .ok mkt w) ∧
      PrivCfg s aligned ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwB1 a ix slot cap mkt nm aligned = .ok () t := by
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwNav
    Percolator.Verify.TypedVaultWithdrawExists.hwN2 at run
  svm_symexec +split run
  all_goals
    obtain ⟨⟨cap, nav⟩, v, navRun, tail⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, aligned, spotRun, tail⟩ := (bind_ok_iff ..).mp tail
    have hLo := hstack.1
    have hHi := hstack.2
    have navEff := vault_nav_stack (by omega) (by omega) navRun
    have navFrame := navEff.1
    have count : (v.readU64 (mCtx + 16)).toNat ≤ 255 := by
      have stored : v.readU64 (mCtx + 16) = nMkts := by svm_pres_close
      rw [stored]
      have hSub := u64_sub_toNat_noWrap (a := n) (b := 1) (by change 1 ≤ n.toNat
                                                              omega)
      exact deposit_count_bound
        (by rw [hSub]
            change n.toNat - 1 ≤ 255
            omega)
        (by rw [hSub]
            change 10 ≤ n.toNat - 1
            omega) hpvDepositMktCount
    have spotEff := deposit_spot_stack (by have := navEff.2.1
                                           omega) (by have := navEff.2.2
                                                      omega) count spotRun
    have loaded : v.readU64 (mCtx + 16) = s₅.readU64 (mCtx + 16) := by svm_pres_close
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
      have hn := UInt64.le_iff_toNat_le.mp hreq_3
      simp only [beq_iff_eq] at nmBound ⊢
      rw [u64_add_toNat_noWrap (by change 11 + _ < 2 ^ 64
                                   omega)] at hn
      exact hn
    have hAlSt : MathSpecs.StackStep s aligned 2296 :=
      ⟨by have h1 := Nat.le_trans (Nat.sub_le_sub_right hLo 192) navEff.2.1
          have h2 := Nat.le_trans (Nat.sub_le_sub_right h1 2080) spotEff.2.1
          rwa [Nat.sub_sub, Nat.sub_sub] at h2,
       Nat.le_trans spotEff.2.2 (Nat.le_trans navEff.2.2 hHi)⟩
    have hNavP := loadFreshPvNav_priv navRun
    have hSpotP := spotAligned_priv (by have := navEff.2.1
                                        omega) spotRun
    have hAlPriv : PrivCfg s aligned := by
      have hPre : PrivCfg s s₅ := by
        simp_all only [PrivCfg, SymExec.withStackSp, writeU64_cpiHandler, writeU64_priv,
          dep_write64_linked, and_self]
      exact ⟨hSpotP.1.trans (hNavP.1.trans hPre.1),
        hSpotP.2.1.trans (hNavP.2.1.trans hPre.2.1),
        hSpotP.2.2.trans (hNavP.2.2.trans hPre.2.2)⟩
    refine ⟨_, _, cap, nav, _, _, v, aligned, ?_, ?_, by omega, by omega, navRun, hAlSt,
      countFit, ?_, hAlPriv, tail⟩
    · svm_frame_close
    · have hNAl : MemStackOr _ aligned (fun _ => False) :=
        ((navEff.1.trans spotEff.1).to_memStackOr (by omega)).weaken (fun _ h => h.elim id id)
      exact ((show MemStackOr s _ (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) by
        svm_frame_close).trans_union hNAl).weaken (fun _ h => h.elim id False.elim)
    · intro positive
      first
      | exact ⟨s₁, by svm_frame_close, hcursor⟩
      | have hpos := UInt64.lt_iff_toNat_lt.mp positive
        have nle := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hc)
        change 11 ≤ n.toNat at enough
        change n.toNat ≤ 11 at nle
        change 0 < _ at hpos
        omega

private theorem mulDiv64_priv {a b d q : UInt64} {s t : SvmState}
    (h : Math.mulDiv64 a b d s = .ok q t) : PrivCfg s t := by
  rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ h with rfl | rfl
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- Exact `pvQueuedPayout` evaluation when `0 < delay.toNat` plus `PrivCfg` preservation
for BOTH `delay = 0` and `delay > 0`. -/
theorem pvQueuedPayout_exact {rData delay burn live slot payout : UInt64} {s t : SvmState}
    (room : 16 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvQueuedPayout rData delay burn live slot s = .ok payout t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 16 ∧ PrivCfg s t ∧
    payout.toNat ≤ live.toNat ∧
    (0 < delay.toNat →
      let pend := s.readU64 (rData + PvRecOff.pendingWithdrawShares)
      let exitCap := s.readU64 (rData + PvRecOff.exitCapPayout)
      burn ≤ pend ∧ s.readU64 (rData + PvRecOff.withdrawUnlockSlot) ≤ slot ∧
      payout.toNat = min live.toNat (burn.toNat * exitCap.toNat / pend.toNat)) := by
  unfold pvQueuedPayout at run
  by_cases hDel : delay > 0
  · rw [ite_eq_left hDel] at run
    have hRm : MathSpecs.StackRoom s 16 := ⟨room, hi⟩
    unfold pvExitCapLimit at run
    svm_symexec run
    have hMulP := mulDiv64_priv hmulDiv
    refine ⟨hframe, hstack.mono (by decide), hMulP, ?_, fun _ => ⟨hreq_1, hreq_2, ?_⟩⟩
    · rw [hret]
      split
      · exact Nat.le_refl _
      · rename_i hNle
        exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hNle))
    · rw [hret, ← hmulDiv_2]
      split
      · rename_i hLe
        exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp hLe)).symm
      · rename_i hNle
        exact (Nat.min_eq_right (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hNle)))).symm
  · rw [ite_eq_right hDel] at run
    obtain ⟨hRet, hEq⟩ := (pure_ok_iff ..).mp run
    subst hRet
    subst hEq
    refine ⟨.refl _ _, .refl _ _, ⟨rfl, rfl, rfl⟩, Nat.le_refl _, fun hPos => ?_⟩
    have hLe : delay.toNat ≤ 0 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hDel)
    omega

/-- Full `hwB1` postcondition: `PrivCfg`, `MemStackOr`, `StackStep 24`, share/dead-share
bounds, generic payout bound `payout ≤ burn * cap / tot`, AND exact queued payout equality
`payout = proratedClaimPayout burn cap tot exitCap pend` whenever `0 < delay.toNat`. -/
theorem wd_b1_exact_queued
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {ix : LeanSVM.ByteSlice}
    {slot cap mk nm : UInt64} {s t : SvmState}
    (vspan : SpanValid a.vault.dataPtr PvOff.size)
    (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (room : 32 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwB1 a ix slot cap mk nm s = .ok () t) :
    ∃ (payout : UInt64) (u : SvmState),
      let burn := s.readU64 (ix.ptr + 1)
      let cur := s.readU64 (a.receipt.dataPtr + PvRecOff.shares)
      let tot := s.readU64 (a.vault.dataPtr + PvOff.totalShares)
      MemStackOr s u (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
        inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x) ∧
      MathSpecs.StackStep s u 24 ∧ PrivCfg s u ∧
      0 < burn.toNat ∧ burn.toNat ≤ cur.toNat ∧ cur.toNat ≤ tot.toNat ∧
      DEAD_PV_SHARES.toNat ≤ tot.toNat - burn.toNat ∧
      payout.toNat ≤ burn.toNat * cap.toNat / tot.toNat ∧
      (0 < (s.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots)).toNat →
        let pend := s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)
        let exitCap := s.readU64 (a.receipt.dataPtr + PvRecOff.exitCapPayout)
        burn ≤ pend ∧ s.readU64 (a.receipt.dataPtr + PvRecOff.withdrawUnlockSlot) ≤ slot ∧
        payout.toNat = proratedClaimPayout burn.toNat cap.toNat tot.toNat exitCap.toNat pend.toNat) ∧
      u.readU64 (a.vault.dataPtr + PvOff.totalShares) = tot - burn ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwB2 a burn cur payout mk nm u = .ok () t := by
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwB1 at run
  svm_symexec run 4
  have hBurnPos : 0 < (s.readU64 (ix.ptr + 1)).toNat := UInt64.lt_iff_toNat_lt.mp hreq.1.1.1
  have hBurnCur : (s.readU64 (ix.ptr + 1)).toNat ≤
      (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat :=
    UInt64.le_iff_toNat_le.mp hreq.1.1.2
  have hCurTot : (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat ≤
      (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat :=
    UInt64.le_iff_toNat_le.mp hreq.1.2
  have hBurnTot : s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.vault.dataPtr + PvOff.totalShares) :=
    UInt64.le_trans hreq.1.1.2 hreq.1.2
  have hDead : DEAD_PV_SHARES.toNat ≤
      (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat -
        (s.readU64 (ix.ptr + 1)).toNat := by
    have hD := UInt64.le_iff_toNat_le.mp hreq.2
    rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hBurnTot)] at hD
    exact hD
  have ⟨live, sL, hLFr, hLSt, hLPriv, hLiveEq, hB1b⟩ : ∃ (live : UInt64) (sL : SvmState),
      SymFrame (fun _ => False) s sL ∧ MathSpecs.StackStep s sL 8 ∧ PrivCfg s sL ∧
      live.toNat = (s.readU64 (ix.ptr + 1)).toNat * cap.toNat /
        (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwB1b a slot (s.readU64 (ix.ptr + 1))
        (s.readU64 (a.receipt.dataPtr + PvRecOff.shares))
        (s.readU64 (a.vault.dataPtr + PvOff.totalShares)) live mk nm sL = .ok () t := by
    by_cases hCap0 : cap = 0
    · simp only [hCap0, beq_self_eq_true, ↓reduceIte] at run
      obtain ⟨lv, sL, hPure, hTail⟩ := (bind_ok_iff ..).mp run
      obtain ⟨hLv, hEqS⟩ := (pure_ok_iff ..).mp hPure
      rw [hLv, hEqS] at hTail
      exact ⟨0, s, .refl _ _, .refl _ _, ⟨rfl, rfl, rfl⟩, by simp [hCap0], hTail⟩
    · have hBeq : (cap == 0) = false := beq_false_of_ne hCap0
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at run
      have hRm : MathSpecs.StackRoom s 8 := ⟨by omega, hi⟩
      svm_symexec run
      exact ⟨_, _, hframe, hstack.mono (by decide), mulDiv64_priv hmulDiv, hmulDiv_2, run⟩
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwB1b at hB1b
  obtain ⟨delay, sD, hDel, hB1b⟩ := (bind_ok_iff ..).mp hB1b
  obtain ⟨hDelEq, hSDEq⟩ := (loadU64_ok_iff ..).mp hDel
  rw [hSDEq] at hB1b
  obtain ⟨payout, sP, hQ, hB1b⟩ := (bind_ok_iff ..).mp hB1b
  have hQSpec := pvQueuedPayout_exact (by have := hLSt.1
                                          omega) (Nat.le_trans hLSt.2 hi) hQ
  have hHiP : sP.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    Nat.le_trans hQSpec.2.1.2 (Nat.le_trans hLSt.2 hi)
  have hRdS (off : UInt64) (hFit : off.toNat + 8 ≤ PvOff.size.toNat) :
      sL.readU64 (a.vault.dataPtr + off) = s.readU64 (a.vault.dataPtr + off) := by
    have hSub := vspan.field_noWrap hFit
    exact hLFr.readU64_preserved (by omega) (by omega) (fun _ _ h => h.elim)
  have hRdR (off : UInt64) (hFit : off.toNat + 8 ≤ PvRecOff.size.toNat) :
      sL.readU64 (a.receipt.dataPtr + off) = s.readU64 (a.receipt.dataPtr + off) := by
    have hSub := rspan.field_noWrap hFit
    exact hLFr.readU64_preserved (by omega) (by omega) (fun _ _ h => h.elim)
  have hQExact : 0 < (s.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots)).toNat →
      s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) ∧
      s.readU64 (a.receipt.dataPtr + PvRecOff.withdrawUnlockSlot) ≤ slot ∧
      payout.toNat = proratedClaimPayout (s.readU64 (ix.ptr + 1)).toNat cap.toNat
        (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat
        (s.readU64 (a.receipt.dataPtr + PvRecOff.exitCapPayout)).toNat
        (s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat := by
    intro hDelPos
    have hDPos : 0 < delay.toNat := by
      rw [hDelEq, hRdS PvOff.withdrawDelaySlots (by decide)]
      exact hDelPos
    obtain ⟨hBP, hUS, hPEq⟩ := hQSpec.2.2.2.2 hDPos
    rw [hRdR PvRecOff.pendingWithdrawShares (by decide)] at hBP
    rw [hRdR PvRecOff.withdrawUnlockSlot (by decide)] at hUS
    rw [hRdR PvRecOff.pendingWithdrawShares (by decide),
      hRdR PvRecOff.exitCapPayout (by decide), hLiveEq] at hPEq
    exact ⟨hBP, hUS, hPEq⟩
  unfold accruePvReceipt at hB1b
  svm_symexec +split hB1b
  all_goals
    refine ⟨payout, _, ?_, ((hLSt.trans hQSpec.2.1).trans hstack).mono (by decide), ?_,
      hBurnPos, hBurnCur, hCurTot, hDead, hLiveEq ▸ hQSpec.2.2.2.1, hQExact, by svm_pres_close, hB1b⟩
    · have h1 : MemStackOr s sP (fun _ => False) :=
        ((hLFr.trans hQSpec.1).to_memStackOr hi).weaken (fun _ h => h.elim id id)
      refine (h1.trans_union ?_).weaken (fun _ h => h.elim False.elim id)
      svm_frame_close
    · have hP1 := hQSpec.2.2.1
      simp_all only [PrivCfg, writeU64_cpiHandler, writeU64_priv, dep_write64_linked, and_self]

#print axioms wd_nav_priv_cap
#print axioms pvQueuedPayout_exact
#print axioms wd_b1_exact_queued

end Percolator.Verify.TypedVaultQueueCpiWdMid

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiWdMid."
