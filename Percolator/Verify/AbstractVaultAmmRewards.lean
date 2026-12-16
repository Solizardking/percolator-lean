import Percolator.Verify.AbstractVaultAmmRewardsAmm
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
namespace Percolator.Verify.AbstractVaultAmmRewards
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open Percolator.PercolatorVault
open Percolator.OracleAmmMatcher
/-- Slot pointer of the `ammCtx` market slot `mSlot`. -/
def pvAmmSlotPtr (ammData : Ptr) (mSlot : UInt64) : Ptr :=
  ammData + OracleAmmMatcher.AmmOff.slotsBase + mSlot * OracleAmmMatcher.AmmOff.slotStride
/-- One `(market, feed)` pair of an open-vault deposit (#95-C): same-slot market, `ammCtx` slot found with a
    non-custom feed, the pinned feed accepted with `feedC <= maxC`, and `markPrice == feedP` exactly. -/
def PvPairAlignedSpec (ammData : Ptr) (mkt feed : AccountView) (curSlot curTs : UInt64) (s : SvmState) : Prop :=
  ∃ (mSlot maxC feedP feedC : UInt64) (s1 s2 s3 : SvmState),
    s.readU64 (mkt.dataPtr + MktOff.lastOracleSlot) = curSlot ∧
    OracleAmmMatcher.findAmmMarketSlotLoop ammData (s.readU64 (mkt.dataPtr + MktOff.marketId)) 0
      (s.readU8 (ammData + OracleAmmMatcher.AmmOff.allowedCount)).toUInt64 s = .ok mSlot s1 ∧
    mSlot < (s.readU8 (ammData + OracleAmmMatcher.AmmOff.allowedCount)).toUInt64 ∧
    s1.readU8 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedType) ≠ OracleAdapter.FEED_CUSTOM ∧
    OracleAdapter.parseOracleFeed feed (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedAccount)
      (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedOwner)
      (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedId)
      (s1.readU8 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedType))
      (s1.readU8 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.flags) &&& 1 != 0) false
      (s1.readU64 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.maxFeedAge)) curSlot curTs s1 =
      .ok (feedP, feedC) s2 ∧
    Math.mulDiv64 feedP (s1.readU64 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.maxConfBps))
      BPS_DEN s2 = .ok maxC s3 ∧
    feedC ≤ maxC ∧ s3.readU64 (mkt.dataPtr + MktOff.markPrice) = feedP

theorem compiled_pvDepositPairAligned_spec {vData ammData : Ptr} {percProg mkt feed : AccountView}
    {curSlot curTs : UInt64} {s t : SvmState}
    (h : pvDepositPairAligned vData ammData percProg mkt feed curSlot curTs false s = .ok () t) :
    PvPairAlignedSpec ammData mkt feed curSlot curTs s := by
  unfold pvDepositPairAligned at h
  simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h
  svm_symexec h using [PercolatorVault.requireNonDup]
  obtain ⟨mSlot, s1, hLoop, h⟩ := step_bind h
  svm_symexec h
  obtain ⟨⟨feedP, feedC⟩, s2, hParse, h⟩ := step_bind h
  obtain ⟨maxC, s3, hMul, h⟩ := step_bind h
  svm_symexec h
  exact ⟨mSlot, maxC, feedP, feedC, s1, s2, s3, hreq_6, hLoop, hreq_8, hreq_9, hParse, hMul, hreq_10, hreq_11⟩

/-- Every one of the next `k` `(market, feed)` pairs (market cursor `mc`, feed cursor `fc`) is live-spot aligned. -/
def PvPairsAligned (vData ammData : Ptr) (percProg : AccountView) (curSlot curTs : UInt64) :
    Nat → UInt64 → UInt64 → SvmState → Prop
  | 0, _, _, _ => True
  | k + 1, mc, fc, s => ∃ (mn fn : UInt64) (s1 s2 s3 : SvmState),
    PvPairAlignedSpec ammData mc fc curSlot curTs s ∧
    pvDepositPairAligned vData ammData percProg mc fc curSlot curTs false s = .ok () s1 ∧
    AccountView.nextCursor mc s1 = .ok mn s2 ∧ AccountView.nextCursor fc s2 = .ok fn s3 ∧
    PvPairsAligned vData ammData percProg curSlot curTs k mn fn s3

theorem compiled_pvDepositPairsLoop_spec {vData ammData : Ptr} {percProg : AccountView} {curSlot curTs : UInt64} :
    ∀ (k : Nat) (rem mc fc : UInt64) (s t : SvmState), rem.toNat = k →
      pvDepositPairsLoop vData ammData percProg mc fc rem curSlot curTs false s = .ok () t →
      PvPairsAligned vData ammData percProg curSlot curTs k mc fc s := by
  intro k
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ => trivial
  | succ k ih =>
    intro rem mc fc s t hk h
    rw [pvDepositPairsLoop] at h
    split at h
    · obtain ⟨_, s1, hPair, h⟩ := step_bind h
      obtain ⟨mn, s2, hMn, h⟩ := step_bind h
      obtain ⟨fn, s3, hFn, h⟩ := step_bind h
      exact ⟨mn, fn, s1, s2, s3, compiled_pvDepositPairAligned_spec hPair, hPair, hMn, hFn,
        ih _ _ _ _ _ (by grind) h⟩
    · grind

theorem pv_getClockSlotAndTs_ok {slot ts : UInt64} {s s' : SvmState}
    (h : OracleAdapter.getClockSlotAndTs s = .ok (slot, ts) s') : slot = s.slot ∧ ts = s.unixTimestamp := by
  unfold OracleAdapter.getClockSlotAndTs at h
  obtain ⟨buf, _, alloc, h⟩ := SymExec.step_bind h
  obtain ⟨_, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  obtain ⟨_, _, _, fields, _, _, h⟩ := SymExec.step_sysGetClock h
  obtain ⟨ok, h⟩ := bind_require_ok h
  svm_peel_all h
  simp_all
/-- Open-vault conclusion of `pvCheckDepositSpotAligned`: bound `ammCtx` plus every `(market, feed)` pair aligned. -/
def PvOpenSpotAlignedConcl (vData : Ptr) (vaultPfl percProg : AccountView) (mCtx : Ptr) (s : SvmState) : Prop :=
  s.readU64 (vaultPfl.dataPtr + PflOff.totalIm) ≠ 0 →
    ∃ (ammCtx feedStart curSlot curTs : UInt64) (sA sB : SvmState),
      pvSkipAccounts (s.readU64 (mCtx + 0)) (s.readU64 (mCtx + 16)) s = .ok ammCtx sA ∧
      readPubkey sA (keyPtr ammCtx) = readPubkey sA (vaultPfl.dataPtr + PflOff.matcherCtx) ∧
      readPubkey sA (ownerPtr ammCtx) = readPubkey sA (vData + PvOff.allowedMatcherProg) ∧
      sA.readU64 (ammCtx + ABI.accDataLenOffset) = OracleAmmMatcher.AmmOff.size ∧
      sA.readU32 (dataPtr ammCtx + 0) = MAGIC_MRET ∧
      nextCursor ammCtx sA = .ok feedStart sA ∧ OracleAdapter.getClockSlotAndTs sA = .ok (curSlot, curTs) sB ∧
      curSlot = sA.slot ∧
      PvPairsAligned vData (dataPtr ammCtx) percProg curSlot curTs (s.readU64 (mCtx + 16)).toNat
        (s.readU64 (mCtx + 0)) feedStart sB

theorem compiled_pvCheckDepositSpotAligned_spec {vData : Ptr} {vaultPfl percProg : AccountView} {mCtx : Ptr}
    {s t : SvmState} (h : pvCheckDepositSpotAligned vData vaultPfl percProg mCtx false s = .ok () t) :
    PvOpenSpotAlignedConcl vData vaultPfl percProg mCtx s := by
  unfold PvOpenSpotAlignedConcl
  intro hc
  unfold pvCheckDepositSpotAligned at h
  svm_symexec +split h using [PercolatorVault.requireNonDup]
  all_goals first | exact absurd ‹_› (by simpa using hc) | skip
  obtain ⟨ammCtx, sA, hSkip, h⟩ := step_bind h
  svm_symexec h using [PercolatorVault.requireNonDup]
  obtain ⟨⟨curSlot, curTs⟩, sB, hClk, h⟩ := step_bind h
  exact ⟨ammCtx, feedStart, curSlot, curTs, sA, sB, hSkip, hreq_1, hreq_2, hreq_3, hreq_4, hcursor, hClk,
    (pv_getClockSlotAndTs_ok hClk).1,
    compiled_pvDepositPairsLoop_spec _ _ _ _ _ _ rfl h⟩

/-- #95-C: every successful `DepositVault` executes `pvDepositMktCount` (establishing `PvMktCountSpec` at `sC`),
    builds `mCtx` via `pvNavCtx nMkts`, passes that same `mCtx` pointer to `loadFreshPvNav` (producing `navOut`)
    and then to `pvCheckDepositSpotAligned` at `navOut`. `PvOpenSpotAlignedConcl` evaluates both the open-inventory
    flag (`vaultPfl.totalIm != 0`) and the trailing `(market, feed)` pair list (`mktStart`, `nMkts`) from `navOut`:
    when open at `navOut`, it pins `ammCtx` (key `== vaultPfl.matcherCtx`, owner `== allowedMatcherProg`,
    `dataLen == AmmOff.size`, `MAGIC_MRET`) and enforces for every one of the `navOut`-read `(market, feed)` pairs:
    same-slot `lastOracleSlot`, a non-custom `ammCtx` slot for the market id, the pinned feed accepted with
    `feedC <= maxC`, and exact zero-lag spot `markPrice == feedP`. Frame preservation of `mCtx` and `totalIm`
    across `loadFreshPvNav` (from `sC`/`pre` to `navOut`) is outside this theorem. -/
theorem handleDepositVault_open_requires_spot_aligned {input : Ptr} {s s' : SvmState}
    (h : handleDepositVault input s = .ok () s') :
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (curSlot : UInt64) (sI sC : SvmState),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
      PercolatorVault.getClockSlot sI = .ok curSlot sC ∧
      ∃ (vaultPfl percProg : AccountView) (mCtx : Ptr) (nMkts totCap : UInt64)
        (sM pre navOut aligned : SvmState),
        pvDepositMktCount vault.dataPtr vaultPfl n sC = .ok nMkts sM ∧ PvMktCountSpec vaultPfl n nMkts sC ∧
        pvNavCtx nMkts percProg sM = .ok mCtx pre ∧
        loadFreshPvNav vault.dataPtr vaultPfl percProg mCtx curSlot 1 pre = .ok (totCap, totCap) navOut ∧
        pvCheckDepositSpotAligned vault.dataPtr vaultPfl percProg mCtx false navOut = .ok () aligned ∧
        PvOpenSpotAlignedConcl vault.dataPtr vaultPfl percProg mCtx navOut := by
  obtain ⟨n, vault, ix, progId, _, _, _, curSlot, sI, sC, hparse, _, _, _, _, _, hClk, vaultPfl, percProg, mCtx,
    nMkts, sM, pre, navOut, aligned, totCap, hCnt, hSpec, hCtx, hNav, hAl, _⟩ :=
    compiled_pv_deposit_updates_minShares_and_startSlot h
  exact ⟨n, vault, ix, progId, curSlot, sI, sC, hparse, hClk, vaultPfl, percProg, mCtx, nMkts, totCap, sM, pre,
    navOut, aligned, hCnt, hSpec, hCtx, hNav, hAl, compiled_pvCheckDepositSpotAligned_spec hAl⟩

/-- Compiled summary for the vault bounty. -/
theorem vault_bounty_not_claimable : (type_of% (fun input s s' => @compiled_pv_requestWithdraw_locks_timer_and_cap input
  s s')) ∧ (type_of% (fun rData burnSh livePayout curSlot payout s s' room (h : pvExitCapLimit rData burnSh livePayout
  curSlot s = .ok payout s') => (compiled_pv_exitCap_gate_and_cap room h).2)) ∧ (type_of% (fun input s s' =>
  @compiled_pv_initVault_forbids_feeTok_delegate_and_close_auth input s s')) ∧ (type_of% (fun input s s' =>
  @compiled_pv_setVaultMatcher_pins_lpPfl input s s')) ∧ (type_of% (fun input s s' =>
  @compiled_pv_takeover_realized_fee_covers_spot_gap input s s')) ∧ (type_of% (fun d curSlot s s' =>
  @compiled_amm_exitGate_fails_closed_after_unlock d curSlot s s')) :=
⟨@compiled_pv_requestWithdraw_locks_timer_and_cap, fun _ _ _ _ _ _ _ hroom h => (compiled_pv_exitCap_gate_and_cap hroom
  h).2, @compiled_pv_initVault_forbids_feeTok_delegate_and_close_auth, @compiled_pv_setVaultMatcher_pins_lpPfl,
  @compiled_pv_takeover_realized_fee_covers_spot_gap, @compiled_amm_exitGate_fails_closed_after_unlock⟩
end Percolator.Verify.AbstractVaultAmmRewards
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultAmmRewards."
