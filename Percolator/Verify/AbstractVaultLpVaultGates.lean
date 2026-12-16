import Percolator.Verify.AbstractVaultLpNavMath
import Percolator.Verify.AbstractShareLedgerVaultTraceF

/-!
Compiled `PercolatorVault` handler gates (Issue #131).

Extracts the exact on-chain invariants directly from compiled `handleSetVaultMatcher`,
`handleVaultTakeoverLiquidate`, and `handleWithdrawVault`, with zero assumed frame or
preservation predicates.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpVaultGates

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Verify.AbstractVaultLpNavMath
open Percolator.Verify.AbstractShareLedgerVaultTakeover

/-- Compiled `PercolatorVault.handleSetVaultMatcher` enforces strict one-shot binding
(`vaultPfl.matcherCtx = 0`), vault signer authorization, and verified `OracleAmmMatcher` pinning. -/
theorem setVaultMatcher_compiled_one_shot_gates {input : Ptr} {s t : SvmState}
    (run : handleSetVaultMatcher input s = .ok () t) :
    ∃ (n : UInt64) (vault payer vaultPfl vaultAuthPda percProg mc : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ 6 ≤ n.toNat ∧
      AccountView.nextCursor vault s = .ok payer s ∧
      AccountView.nextCursor payer s = .ok vaultPfl s ∧
      AccountView.nextCursor vaultPfl s = .ok vaultAuthPda s ∧
      AccountView.nextCursor vaultAuthPda s = .ok percProg s ∧
      AccountView.nextCursor percProg s = .ok mc s ∧
      s.readU8 (vault + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU32 (vault.dataPtr + PvOff.magic) = MAGIC_PVAULT ∧
      readPubkey s vaultPfl.keyPtr = readPubkey s (vault.dataPtr + PvOff.vaultPortfolio) ∧
      readPubkey s (AccountView.dataPtr vaultPfl + PflOff.matcherCtx) = Pubkey.zero ∧
      readPubkey s mc.ownerPtr = readPubkey s (vault.dataPtr + PvOff.allowedMatcherProg) ∧
      s.readU64 (mc + ABI.accDataLenOffset) = AmmOff.size ∧
      s.readU32 (mc.dataPtr + 0) = MAGIC_MRET ∧
      readPubkey s (mc.dataPtr + AmmOff.percolatorProg) = readPubkey s (vault.dataPtr + PvOff.percProg) ∧
      readPubkey s (mc.dataPtr + AmmOff.dex) = readPubkey s (vault.dataPtr + PvOff.dex) ∧
      readPubkey s (mc.dataPtr + AmmOff.lpPfl) = readPubkey s (vault.dataPtr + PvOff.vaultPortfolio) := by
  unfold handleSetVaultMatcher at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, pvPubkeyIsZero]
  simp only [u64_add_0] at hreq_17
  exact ⟨n, vault, payer, vaultPfl, vaultAuthPda, percProg, mc, _, progId,
    hparse, UInt64.le_iff_toNat_le.mp hreq, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4,
    hreq_7, hreq_11, hreq_13, Pubkey.mk.injEq .. ▸ ⟨hreq_17.1.1.1, hreq_17.1.1.2, hreq_17.1.2, hreq_17.2⟩,
    hreq_18, hreq_19, hreq_20, hreq_21, hreq_22, hreq_23⟩

/-- Compiled `PercolatorVault.handleVaultTakeoverLiquidate` enforces `ammCtx.paused = 1`
(excluding active AMM vaults), `ammCtx = vaultPfl.matcherCtx`, market allowlist membership,
`pvTakeoverSpotGap`, `pvCheckTakeoverFee`, and the post-takeover `≤ 10%` IM entry cap. -/
theorem takeoverLiquidate_compiled_gates {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) :
    ∃ (vault ammCtx mkt victim fee pfl feed : AccountView)
      (mid gap gapFee preFee preRaw postFee : UInt64) (sGap s1 s2 : SvmState),
      s.readU32 (vault.dataPtr + PvOff.magic) = MAGIC_PVAULT ∧
      readPubkey s pfl.keyPtr = readPubkey s (vault.dataPtr + PvOff.vaultPortfolio) ∧
      readPubkey s ammCtx.keyPtr = readPubkey s (pfl.dataPtr + PflOff.matcherCtx) ∧
      readPubkey s ammCtx.ownerPtr = readPubkey s (vault.dataPtr + PvOff.allowedMatcherProg) ∧
      s.readU64 (ammCtx + ABI.accDataLenOffset) = AmmOff.size ∧
      s.readU32 (ammCtx.dataPtr + 0) = MAGIC_MRET ∧
      s.readU8 (ammCtx.dataPtr + AmmOff.paused) = 1 ∧
      s.readU32 (mkt.dataPtr + MktOff.magic) = MAGIC_MARKET ∧
      readPubkey s (mkt.dataPtr + MktOff.dex) = readPubkey s (vault.dataPtr + PvOff.dex) ∧
      pvTakeoverSpotGap ammCtx.dataPtr mkt.dataPtr feed
        (s.readU64 (mkt.dataPtr + MktOff.marketId)) s = .ok gap sGap ∧
      pvCheckTakeoverFee fee victim.dataPtr mid gapFee preFee preRaw s1 = .ok postFee s2 ∧
      (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
        (t.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
      (t.readU64 (pfl.dataPtr + PflOff.totalIm)).toNat ≤
        ((t.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
          (t.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat) / 10 := by
  obtain ⟨vaultP, pflP, percP, feeP, victimP, trailP, accsP, qtyP, vkP, countP, midP, gapP,
    preFeeP, preRawP, bumpP, postFeeP, s0P, s1P, s2P, s3P, entry, _, _, _, _, _, _, feeRunP, _, tail⟩ :=
    takeover_handler_execution_phases room hi run
  haveI : ∀ d mid i, SvmPeel.PureOp (pvLegRawByMid d mid i) :=
    fun d mid i => ⟨Percolator.Verify.AbstractVaultAmmRewards.pure_pvLegRawByMid d mid i⟩
  unfold handleVaultTakeoverLiquidate at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  obtain ⟨gap, sGap, gapRun, _⟩ := (bind_ok_iff ..).mp run
  cases entry.parsed.symm.trans hparse
  cases entry.cursor0.symm.trans hcursor
  cases entry.cursor1.symm.trans hcursor_1
  cases entry.cursor2.symm.trans hcursor_2
  cases entry.cursor3.symm.trans hcursor_3
  cases entry.cursor4.symm.trans hcursor_4
  cases entry.cursor5.symm.trans hcursor_5
  cases entry.cursor6.symm.trans hcursor_6
  cases entry.cursor7.symm.trans hcursor_7
  cases entry.cursor8.symm.trans hcursor_8
  refine ⟨vaultP, entry.amm, entry.market, victimP, feeP, pflP, feedAcc,
    midP, gap, gapP, preFeeP, preRawP, postFeeP, sGap, s1P, s2P,
    by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
    by assumption, by assumption, by assumption, gapRun, feeRunP, ?_⟩
  svm_symexec +split tail
  all_goals
    subst_vars
    have hLe := UInt64.le_iff_toNat_le.mp ‹(_ : UInt64) ≤ _ / 10›
    rw [UInt64.toNat_div, MathAuto.toNat_add_eq ‹_ + _ < 2 ^ 64›] at hLe
    exact ⟨‹_ + _ < 2 ^ 64›, hLe⟩

/-- Active AMM vaults (`ammCtx.paused = 0`) can NEVER execute `handleVaultTakeoverLiquidate`. -/
theorem amm_vault_cannot_takeover {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNotPaused : ∀ ammCtx : AccountView,
      s.readU32 (ammCtx.dataPtr + 0) = MAGIC_MRET →
      s.readU8 (ammCtx.dataPtr + AmmOff.paused) = 0)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) : False := by
  obtain ⟨_, ammCtx, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hMag, hPaused, _⟩ := takeoverLiquidate_compiled_gates room hi run
  have hZero := hNotPaused ammCtx hMag
  rw [hZero] at hPaused
  exact (by decide : (0 : UInt8) ≠ 1) hPaused

/-- Compiled `hwB1` extracts exact burn bounds, pro-rata payout cap, and non-dilution of remaining
LPs' realized NAV per share, together with the `hwCpi` tail containing `pvRequireExitGate`. -/
theorem withdraw_b1_prorata_and_nondilution
    {a : AbstractVaultWithdrawExists.Accs} {ix : LeanSVM.ByteSlice} {curSlot cap mk nm : UInt64}
    {s t : SvmState} (room : 8 ≤ s.stackSp.toNat)
    (run : AbstractVaultWithdrawExists.hwB1 a ix curSlot cap mk nm s = .ok () t) :
    let burnSh := s.readU64 (ix.ptr + 1)
    let curSh := s.readU64 (a.receipt.dataPtr + PvRecOff.shares)
    let totSh := s.readU64 (a.vault.dataPtr + PvOff.totalShares)
    0 < burnSh.toNat ∧ burnSh.toNat ≤ curSh.toNat ∧ curSh.toNat ≤ totSh.toNat ∧
    DEAD_PV_SHARES.toNat ≤ totSh.toNat - burnSh.toNat ∧
    ∃ (payout : UInt64) (u : SvmState),
      payout.toNat * totSh.toNat ≤ burnSh.toNat * cap.toNat ∧
      payout.toNat ≤ cap.toNat ∧
      NavPerShareNonDecreasing cap.toNat (cap.toNat - payout.toNat) totSh.toNat
        (totSh.toNat - burnSh.toNat) ∧
      AbstractVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t := by
  unfold AbstractVaultWithdrawExists.hwB1 at run
  svm_symexec run
  obtain ⟨⟨⟨hPos, hLeCur⟩, hLeTot⟩, hDead⟩ := hreq
  have hBurnLeTot := UInt64.le_trans hLeCur hLeTot
  have hBurnNat := UInt64.le_iff_toNat_le.mp hBurnLeTot
  have hLive : ∃ (livePayout : UInt64) (sLive : SvmState),
      livePayout.toNat * (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat ≤
        (s.readU64 (ix.ptr + 1)).toNat * cap.toNat ∧
      AbstractVaultWithdrawExists.hwB1b a curSlot (s.readU64 (ix.ptr + 1))
        (s.readU64 (a.receipt.dataPtr + PvRecOff.shares))
        (s.readU64 (a.vault.dataPtr + PvOff.totalShares)) livePayout mk nm sLive = .ok () t := by
    split at run
    · obtain ⟨lp, sL, hp, tail⟩ := (bind_ok_iff ..).mp run
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
      exact ⟨0, sL, by simp, tail⟩
    · obtain ⟨lp, sL, hm, tail⟩ := (bind_ok_iff ..).mp run
      exact ⟨lp, sL, (MathAuto.mulDiv64_lift room hm).2.1 ▸ Nat.div_mul_le_self _ _, tail⟩
  obtain ⟨livePayout, sLive, hLiveMul, run⟩ := hLive
  unfold AbstractVaultWithdrawExists.hwB1b AbstractVaultWithdrawExists.hwB2 at run
  obtain ⟨delay, sDel, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨payout, sPay, hPayRun, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, sAcc, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, sTot, _, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, u, _, cpiRun⟩ := (bind_ok_iff ..).mp run
  have hProRata := Nat.le_trans (Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp
    (AbstractVaultWithdrawPricing.queued_payout_le_live hPayRun))) hLiveMul
  have hPayLeCap : payout.toNat ≤ cap.toNat := Nat.le_of_mul_le_mul_right
    (Nat.le_trans hProRata (Nat.le_trans (Nat.mul_le_mul_right cap.toNat hBurnNat) (Nat.le_of_eq (Nat.mul_comm ..))))
    (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hPos) hBurnNat)
  exact ⟨UInt64.lt_iff_toNat_lt.mp hPos, UInt64.le_iff_toNat_le.mp hLeCur,
    UInt64.le_iff_toNat_le.mp hLeTot, UInt64.toNat_sub_of_le _ _ hBurnLeTot ▸ UInt64.le_iff_toNat_le.mp hDead,
    payout, u, hProRata, hPayLeCap,
    navPerShare_nonDecreasing_of_withdraw hBurnNat hPayLeCap hProRata, cpiRun⟩

#print axioms setVaultMatcher_compiled_one_shot_gates
#print axioms takeoverLiquidate_compiled_gates
#print axioms amm_vault_cannot_takeover
#print axioms withdraw_b1_prorata_and_nondilution

end Percolator.Verify.AbstractVaultLpVaultGates

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpVaultGates."
