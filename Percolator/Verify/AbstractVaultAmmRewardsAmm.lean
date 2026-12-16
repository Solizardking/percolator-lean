import Percolator.Verify.AbstractVaultAmmRewardsQueue
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
namespace Percolator.Verify.AbstractVaultAmmRewards
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open Percolator.PercolatorVault
/-- Effects of the queued-withdrawal payout gate (`delay = 0` pays live vs `delay > 0` cap). -/
def PvQueuedEffects (rData : Ptr) (delay burnSh livePayout curSlot payout : UInt64) (sA : SvmState) : Prop := (delay = 0
  → payout = livePayout) ∧ (0 < delay.toNat → MathSpecs.StackRoom sA 8 → 0 < (sA.readU64 (rData +
  PvRecOff.pendingWithdrawShares)).toNat ∧ burnSh ≤ sA.readU64 (rData + PvRecOff.pendingWithdrawShares) ∧ sA.readU64
  (rData + PvRecOff.withdrawUnlockSlot) ≤ curSlot ∧ payout ≤ livePayout ∧ payout.toNat ≤ burnSh.toNat * (sA.readU64
  (rData + PvRecOff.exitCapPayout)).toNat / (sA.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat)
theorem compiled_pv_queuedPayout_effects {rData : Ptr} {delay burnSh livePayout curSlot payout : UInt64} {sA sB :
  SvmState} (h : pvQueuedPayout rData delay burnSh livePayout curSlot sA = .ok payout sB) : PvQueuedEffects rData delay
  burnSh livePayout curSlot payout sA := by
  unfold pvQueuedPayout at h
  exact ⟨fun hz => ((pure_ok_iff ..).mp (hz ▸ h)).1, fun pos room =>
    compiled_pv_exitCap_gate_and_cap room (by simpa only [show delay > 0 from pos, ↓reduceIte] using h)⟩
/-- Effects of `pvApplyWithdrawReceipt` on a partial withdrawal. -/
def PvWithdrawReceiptEffects (receipt : AccountView) (remSh : UInt64) (sPre sPost : SvmState) : Prop := sPost.readU64
  (dataPtr receipt + PvRecOff.shares) = remSh ∧ sPost.readU64 (dataPtr receipt + PvRecOff.minShares) = (if sPre.readU64
  (dataPtr receipt + PvRecOff.minShares) <= remSh then sPre.readU64 (dataPtr receipt + PvRecOff.minShares) else remSh) ∧
  sPost.readU64 (dataPtr receipt + PvRecOff.minShares) ≤ remSh
def PvWithdrawConcl (input : Ptr) (s : SvmState) : Prop := ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice)
  (progId receipt owner : Ptr) (curSlot : UInt64) (sC : SvmState), Input.parseIxOnly input s = .ok (n, vault, ix,
  progId) s ∧ vault.nextCursor s = .ok receipt s ∧ nextCursor receipt s = .ok owner s ∧ PercolatorVault.getClockSlot s =
  .ok curSlot sC ∧ (24 ≤ sC.stackSp.toNat → (sC.readU64 (dataPtr receipt + PvRecOff.lastDepositSlot)).toNat +
  (sC.readU64 (vault.dataPtr + PvOff.lockupSlots)).toNat ≤ curSlot.toNat ∧ ∃ (vaultPfl percProg : AccountView) (mCtx :
  Ptr) (pre navOut : SvmState) (cap nav : UInt64),
  loadFreshPvNav vault.dataPtr vaultPfl percProg mCtx curSlot 0 pre = .ok
  (cap, nav) navOut ∧ (∃ aligned,
  pvCheckDepositSpotAligned vault.dataPtr vaultPfl percProg mCtx true navOut = .ok () aligned ∧
  (8 ≤ aligned.stackSp.toNat → ∃ (burnSh curSh totSh livePayout delay payout : UInt64) (sA sB sPre
  sPost : SvmState), delay = sA.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots) ∧ 0 < burnSh.toNat ∧ burnSh ≤ curSh ∧
  curSh ≤ totSh ∧ DEAD_PV_SHARES ≤ totSh - burnSh ∧ (cap = 0 → livePayout = 0) ∧ (cap ≠ 0 → livePayout.toNat =
  burnSh.toNat * cap.toNat / totSh.toNat) ∧ pvQueuedPayout (dataPtr receipt) delay burnSh livePayout curSlot sA = .ok
  payout sB ∧ PvQueuedEffects (dataPtr receipt) delay burnSh livePayout curSlot payout sA ∧ pvApplyWithdrawReceipt
  receipt owner (curSh - burnSh) burnSh sPre = .ok () sPost ∧ (curSh - burnSh ≠ 0 → SpanValid (dataPtr receipt)
  PvRecOff.size → MathSpecs.StackRoom sPre 8 → PvWithdrawReceiptEffects receipt (curSh - burnSh) sPre sPost))))
private instance (vData : Ptr) (vaultPfl : AccountView) (n : UInt64) :
    SvmPeel.PureOp (pvDepositMktCount vData vaultPfl n) := by
  unfold pvDepositMktCount
  infer_instance

theorem compiled_pv_withdraw_caps_reward_at_request {input : Ptr} {s s' : SvmState} (h : handleWithdrawVault input s =
  .ok () s') : PvWithdrawConcl input s := by
  unfold handleWithdrawVault at h
  svm_symexec +split h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  all_goals
    obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
    refine ⟨n, vault, ix, progId, receipt, owner, curSlot, sC, hparse, hcursor, hcursor_1, hClk, fun hroom1 => ?_⟩
    svm_symexec h 4
    refine ⟨by svm_u64_arith, ?_⟩
    svm_symexec +split h
  all_goals
    obtain ⟨⟨cap, nav⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨⟨⟩, aligned, hSpot, h⟩ := (bind_ok_iff ..).mp h
    refine ⟨vaultPfl, percProg, mCtx, _, navOut, cap, nav, hNav, aligned, hSpot, fun hroom2 => ?_⟩
    svm_symexec +split h
  all_goals
    obtain ⟨payout, sB, hQ, h⟩ := (bind_ok_iff ..).mp h
    svm_symexec h using [accruePvReceipt]
    obtain ⟨_, sPost, hApp, _⟩ := (bind_ok_iff ..).mp h
    obtain ⟨⟨⟨positive, burnLe⟩, sharesLe⟩, reserve⟩ := ‹((_ > 0 ∧ _ ≤ _) ∧ _ ≤ _) ∧ _ - _ ≥ DEAD_PV_SHARES›
    refine ⟨_, _, _, _, _, payout, _, sB, _, sPost, rfl, positive, burnLe, sharesLe, reserve, fun hz => ?_,
      fun hne => ?_, hQ, compiled_pv_queuedPayout_effects hQ, hApp,
      fun hrem hv hroom => compiled_pv_applyWithdraw_shrinks_minShares hv hroom hrem hApp⟩
  all_goals first | rfl | exact absurd hz ‹¬cap = 0› | exact absurd ‹cap = 0› hne | assumption
private instance (d mid i count : UInt64) : SvmPeel.PureOp (checkPvMarketAllowedLoop d mid i count) := by
  fun_induction checkPvMarketAllowedLoop
  all_goals infer_instance
private theorem legPure (d mid i : UInt64) : SvmPeel.PureOp (pvLegRawByMid d mid i) := by
  fun_induction pvLegRawByMid
  all_goals infer_instance
theorem pure_checkPvMarketAllowedLoop (vData mid i count : UInt64) : PureM (checkPvMarketAllowedLoop vData mid i count)
  := SvmPeel.PureOp.pureM
theorem pure_pvLegRawByMid (pData mid idx : UInt64) : PureM (pvLegRawByMid pData mid idx) := (legPure ..).pureM
theorem compiled_pvCheckTakeoverFee_spec {feeTok : AccountView} {victimData : Ptr} {mid gap preFee preRaw postFee :
  UInt64} {sCpi sChk : SvmState} (h : pvCheckTakeoverFee feeTok victimData mid gap preFee preRaw sCpi = .ok postFee
  sChk) : postFee = sCpi.readU64 (dataPtr feeTok + 64) ∧ preFee ≤ postFee ∧ ∃ (postRaw need : UInt64) (sM : SvmState),
  pvLegRawByMid victimData mid 0 sCpi = .ok postRaw sCpi ∧ postRaw ≤ preRaw ∧ Math.mulDiv64Ceil (preRaw - postRaw) gap
  POS_SCALE sCpi = .ok need sM ∧ need ≤ postFee - preFee := by
  unfold pvCheckTakeoverFee at h
  letI := legPure victimData mid 0
  svm_symexec h
  obtain ⟨_, _, covered, h⟩ := step_bind h
  obtain ⟨need, u, cost, guard⟩ := step_bind covered
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
  exact ⟨rfl, hreq.1, _, need, u, hpvLegRawByMid, hreq.2, cost, of_decide_eq_true ((require_ok_iff ..).mp guard).1⟩
def PvTakeoverFeeConcl (input : Ptr) (s : SvmState) : Prop := ∃ (n : UInt64) (vault : AccountView) (ix :
  LeanSVM.ByteSlice) (progId ammCtx mkt victimPfl vaultFeeTok percProg feedAcc : Ptr) (gap : UInt64) (s₀ : SvmState),
  Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ readPubkey s (keyPtr percProg) = readPubkey s
  (vault.dataPtr + PvOff.percProg) ∧ readPubkey s (keyPtr vaultFeeTok) = readPubkey s (vault.dataPtr +
  PvOff.vaultFeeTok) ∧ s.readU8 (dataPtr ammCtx + OracleAmmMatcher.AmmOff.paused) = 1 ∧ pvTakeoverSpotGap (dataPtr
  ammCtx) (dataPtr mkt) feedAcc (s.readU64 (dataPtr mkt + MktOff.marketId)) s = .ok gap s₀ ∧ readPubkey s₀ (ownerPtr
  victimPfl) = readPubkey s₀ (keyPtr percProg) ∧ s₀.readU64 (victimPfl + ABI.accDataLenOffset) = PflOff.size ∧ (72 ≤
  s₀.stackSp.toNat → ∃ (accs9 trailStart preRaw postFee postRaw need : UInt64) (sPre sCpi sM : SvmState), pvLegRawByMid
  (dataPtr victimPfl) (s.readU64 (dataPtr mkt + MktOff.marketId)) 0 s₀ = .ok preRaw s₀ ∧ cpiTakeoverLiquidateSigned
  percProg accs9 (s₀.readU64 (ix.ptr + 1)) vault.keyPtr (s₀.readU8 (vault.dataPtr + PvOff.pdaBump)) trailStart (n - 13)
  sPre = .ok () sCpi ∧ postFee = sCpi.readU64 (dataPtr vaultFeeTok + 64) ∧ s₀.readU64 (dataPtr vaultFeeTok + 64) ≤
  postFee ∧ pvLegRawByMid (dataPtr victimPfl) (s.readU64 (dataPtr mkt + MktOff.marketId)) 0 sCpi = .ok postRaw sCpi ∧
  postRaw ≤ preRaw ∧ Math.mulDiv64Ceil (preRaw - postRaw) gap POS_SCALE sCpi = .ok need sM ∧ need ≤ postFee - s₀.readU64
  (dataPtr vaultFeeTok + 64))
theorem compiled_pv_takeover_realized_fee_covers_spot_gap {input : Ptr} {s s' : SvmState} (h :
  handleVaultTakeoverLiquidate input s = .ok () s') : PvTakeoverFeeConcl input s := by
  unfold handleVaultTakeoverLiquidate at h
  svm_symexec +split h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, pvPubkeyIsZero]
  obtain ⟨gap, s₀, hGap, h⟩ := (bind_ok_iff ..).mp h
  svm_symexec +split h
  obtain ⟨preRaw, hRaw, h⟩ := (do_bind_pure_ok_iff (legPure _ _ _).pureM ..).mp h
  refine ⟨n, vault, ix, progId, ammCtx, mkt, victimPfl, vaultFeeTok, percProg, feedAcc, gap, s₀, hparse,
    hreq_17, hreq_20, hreq_30, hGap, hreq_35, hreq_36, fun hroom => ?_⟩
  svm_symexec +split h
  all_goals
    obtain ⟨_, sCpi, hCpi, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨postFee, sChk, hChk, _⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hpf, hle, postRaw, need, sM, hRaw2, hrr, hMul, hnd⟩ := compiled_pvCheckTakeoverFee_spec hChk
    exact ⟨_, _, preRaw, postFee, postRaw, need, _, sCpi, sM, hRaw, hCpi, hpf, hle, hRaw2, hrr, hMul, hnd⟩
theorem compiled_pv_setVaultMatcher_pins_lpPfl {input : Ptr} {s s' : SvmState} (h : handleSetVaultMatcher input s = .ok
  () s') : ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId payer vaultPfl vaultAuthPda percProg mc
  : Ptr), Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ vault.nextCursor s = .ok payer s ∧ nextCursor payer
  s = .ok vaultPfl s ∧ nextCursor vaultPfl s = .ok vaultAuthPda s ∧ nextCursor vaultAuthPda s = .ok percProg s ∧
  nextCursor percProg s = .ok mc s ∧ s.readU8 (vault + ABI.accIsSignerOffset) ≠ 0 ∧ readPubkey s (keyPtr vaultPfl) =
  readPubkey s (vault.dataPtr + PvOff.vaultPortfolio) ∧ readPubkey s (ownerPtr mc) = readPubkey s (vault.dataPtr +
  PvOff.allowedMatcherProg) ∧ readPubkey s (dataPtr mc + OracleAmmMatcher.AmmOff.lpPfl) = readPubkey s (vault.dataPtr +
  PvOff.vaultPortfolio) := by
  unfold handleSetVaultMatcher at h
  svm_symexec h using [checkPvVault, PercolatorVault.requireNonDup, pvPubkeyIsZero]
  exact ⟨n, vault, _, progId, payer, vaultPfl, vaultAuthPda, percProg, mc, hparse, hcursor, hcursor_1, hcursor_2,
    hcursor_3, hcursor_4, hreq_7, hreq_13, hreq_18, hreq_23⟩
theorem compiled_pv_initVault_forbids_feeTok_delegate_and_close_auth {input : Ptr} {s s' : SvmState} (h :
  handleInitVault input s = .ok () s') : ∃ (vault payer dex vaultPfl vaultAuthPda vaultFeeTok percProg
  allowedMatcherProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr), Input.parseStrict8 input
  PErr.aliasedAccounts s = .ok (vault, payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg,
  ix, progId) s ∧ s.readU64 (vaultFeeTok + ABI.accDataLenOffset) = 165 ∧ s.readU64 (dataPtr vaultFeeTok + 64) = 0 ∧
  readPubkey s (dataPtr vaultFeeTok + 32) = readPubkey s (keyPtr vaultAuthPda) ∧ s.readU32 (dataPtr vaultFeeTok + 72) =
  0 ∧ s.readU32 (dataPtr vaultFeeTok + 128) = 0 := by
  unfold handleInitVault at h
  svm_symexec +split h using [checkSplTokenOwnerPtr, OracleAmmMatcher.ammOptIxU64]
  all_goals exact ⟨vault, _payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg, ix,
    progId, hparse, hreq_16, hreq_17.2, hreq_19, hreq_20.1, hreq_20.2⟩
open Percolator.OracleAmmMatcher
theorem compiled_amm_reward_counters_spoof_proof_and_capped {d : Ptr} {authMag feedP lpEquity curSlot : UInt64} {s s' :
  SvmState} (hv : SpanValid d AmmOff.size) (hroom : MathSpecs.StackRoom s 8) (h : updateAmmRewardCounters d authMag
  feedP lpEquity curSlot s = .ok () s') : ((authMag = 0 ∨ s.readU64 (d + AmmOff.exitRequestSlot) ≠ 0) → s'.readU64 (d +
  AmmOff.totalFillCount) = s.readU64 (d + AmmOff.totalFillCount) ∧ s'.readU64 (d + AmmOff.totalVolumeQty) = s.readU64 (d
  + AmmOff.totalVolumeQty) ∧ s'.readU64 (d + AmmOff.totalVolumeNotional) = s.readU64 (d + AmmOff.totalVolumeNotional) ∧
  s'.readU64 (d + AmmOff.cumActiveSlots) = s.readU64 (d + AmmOff.cumActiveSlots)) ∧ (s.readU64 (d + AmmOff.minEquity) ≠
  0 → s'.readU64 (d + AmmOff.minEquity) ≠ 0 ∧ s'.readU64 (d + AmmOff.minEquity) ≤ s.readU64 (d + AmmOff.minEquity)) ∧ (0
  < lpEquity → lpEquity < s.readU64 (d + AmmOff.minEquity) → s'.readU64 (d + AmmOff.minEquity) = lpEquity) ∧ (0 <
  lpEquity → s.readU64 (d + AmmOff.minEquity) = 0 → s'.readU64 (d + AmmOff.minEquity) = lpEquity) := by
  unfold updateAmmRewardCounters at h
  svm_symexec +split h
  all_goals refine ⟨fun hcond => ?_, fun hold => ?_, fun hpos hlt => ?_, fun hpos hz => ?_⟩
  all_goals first
    | exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close⟩
    | grind
    | (have e : s'.readU64 (d + AmmOff.minEquity) = s.readU64 (d + AmmOff.minEquity) := by svm_frame_close
       grind)
    | (have e : s₁.readU64 (d + AmmOff.exitRequestSlot) = s.readU64 (d + AmmOff.exitRequestSlot) := by
         svm_frame_close
       grind)
    | (have e : s'.readU64 (d + AmmOff.minEquity) = lpEquity := by svm_frame_close
       grind)
theorem compiled_amm_requestExit_locks_cooldown {input : Ptr} {s s' : SvmState} (hSpLo : 40 < s.stackSp.toNat) (hSpHi :
  s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleRequestAmmExit input s = .ok () s') : ∃ (ctx lpPfl lpOwner :
  AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr), Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx,
  lpPfl, lpOwner, ix, progId) s ∧ s.readU8 (lpOwner + ABI.accIsSignerOffset) ≠ 0 ∧ readPubkey s (keyPtr lpOwner) =
  readPubkey s (dataPtr lpPfl + PflOff.owner) ∧ s.readU8 (dataPtr ctx + AmmOff.paused) = 0 ∧ s.readU64 (dataPtr ctx +
  AmmOff.exitRequestSlot) = 0 ∧ (SpanValid (dataPtr ctx) AmmOff.size → s'.readU64 (dataPtr ctx + AmmOff.exitRequestSlot)
  = s.slot ∧ (s'.readU64 (dataPtr ctx + AmmOff.exitUnlockSlot)).toNat = s.slot.toNat + (s.readU64 (dataPtr ctx +
  AmmOff.cooldownSlots)).toNat) := by
  unfold handleRequestAmmExit at h
  svm_symexec h using [checkAmmExitAuth]
  refine ⟨ctx, lpPfl, lpOwner, _, progId, hparse, hreq_8, hreq_9, hreq_10, hreq_11, fun hv => ⟨by svm_frame_close, ?_⟩⟩
  rw [show s'.readU64 (dataPtr ctx + AmmOff.exitUnlockSlot) = s.slot +
      s₁.readU64 (dataPtr ctx + AmmOff.cooldownSlots) by svm_frame_close,
    MathAuto.toNat_add_eq hadd]
  congr 2
  svm_frame_close
theorem compiled_amm_cancelExit_resets_start_slot {input : Ptr} {s s' : SvmState} (hSpLo : 40 < s.stackSp.toNat) (_hSpHi
  : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleCancelAmmExit input s = .ok () s') : ∃ (ctx lpPfl lpOwner :
  AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr), Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx,
  lpPfl, lpOwner, ix, progId) s ∧ s.readU8 (lpOwner + ABI.accIsSignerOffset) ≠ 0 ∧ readPubkey s (keyPtr lpOwner) =
  readPubkey s (dataPtr lpPfl + PflOff.owner) ∧ s.readU64 (dataPtr ctx + AmmOff.exitRequestSlot) ≠ 0 ∧ (SpanValid
  (dataPtr ctx) AmmOff.size → s'.readU64 (dataPtr ctx + AmmOff.exitRequestSlot) = 0 ∧ s'.readU64 (dataPtr ctx +
  AmmOff.exitUnlockSlot) = 0 ∧ s'.readU64 (dataPtr ctx + AmmOff.startSlot) = s.slot ∧ s'.readU64 (dataPtr ctx +
  AmmOff.lastRewardSlot) = s.slot) := by
  unfold handleCancelAmmExit at h
  svm_symexec h using [checkAmmExitAuth]
  refine ⟨ctx, lpPfl, lpOwner, _, progId, hparse, hreq_8, hreq_9, hreq_10, fun hv =>
    ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, hs₅ ▸ SvmState.readU64_writeU64_same ..⟩⟩
theorem compiled_amm_persistInvLegacy_tracks_inventory_when_decay_zero {sPtr : Ptr} {decaySlots authMag ammInv : UInt64}
  {ammSide : UInt8} {s s' : SvmState} (hv : SpanValid sPtr AmmOff.slotStride) (h : persistAmmInvLegacy sPtr decaySlots
  authMag ammInv ammSide s = .ok () s') : (decaySlots = 0 → 0 < authMag.toNat → s'.readU64 (sPtr +
  AmmSlotOff.lastAmmInv) = ammInv ∧ s'.readU8 (sPtr + AmmSlotOff.lastAmmSide) = ammSide) := by
  unfold persistAmmInvLegacy at h
  svm_symexec +split h
  · exact fun _ _ => ⟨by svm_frame_close, by svm_frame_close⟩
  · exact fun hz hp => absurd (by simp_all : False) id
theorem compiled_amm_exitGate_fails_closed_after_unlock {d : Ptr} {curSlot : UInt64} {s s' : SvmState} (h :
  requireAmmExitOpen d curSlot s = .ok () s') : s.readU64 (d + AmmOff.exitRequestSlot) ≠ 0 → curSlot < s.readU64 (d +
  AmmOff.exitUnlockSlot) := by
  unfold requireAmmExitOpen at h
  svm_peel_branches h
  all_goals simp_all
end Percolator.Verify.AbstractVaultAmmRewards
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultAmmRewards."
