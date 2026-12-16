import Percolator.Verify.AbstractVaultWithdrawFlat
import Percolator.Verify.AbstractCpiWitnessKit
import Percolator.Verify.AbstractVaultWithdrawWitness
import Percolator.Verify.AbstractExactVaultSpecFrame
import Percolator.Verify.AbstractVaultAmmRewards
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.SlotFrameAuto
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractVaultWithdrawSpotSafety
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.Verify.WireAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault Percolator.Verify.AbstractVaultAmmRewards
open Percolator.Verify.AbstractExactVaultSpecFrame (nav_frame)
open Percolator.Verify.AbstractCpiWitnessKit (checkedResult checkedResult_ok stepPost)
export Percolator.Verify.AbstractVaultWithdrawPricing
  (SpotLeg spotEquity spot_equity_eq_mark_nav withdrawal_pool_bounds
    compiled_pricing_le_spot_equity queued_payout_le_live)
export Percolator.Verify.AbstractVaultWithdrawMarket (flat_spot_check)
/-!
Issue #113: withdrawal spot authentication, rejection, conservative payout, and exit availability.
Spot equity here means credited collateral with active adverse mark-to-feed adjustments.
Uncredited positive PnL is excluded. Terminal legs retain the recorded wind-down valuation.
-/
def ActiveSpotCore (ammData : Ptr) (mkt feed : AccountView) (curSlot curTs : UInt64)
    (s : SvmState) (post : UInt64 → SvmState → Prop) : Prop :=
  ∃ (mSlot maxC feedP feedC : UInt64) (s1 s2 s3 : SvmState),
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
    feedC ≤ maxC ∧ post feedP s3
def ActiveSpotSpec (ammData : Ptr) (mkt feed : AccountView) (curSlot curTs : UInt64) (s : SvmState) : Prop :=
  ActiveSpotCore ammData mkt feed curSlot curTs s fun feedP s3 => s3.readU64 (mkt.dataPtr + MktOff.markPrice) = feedP
theorem pair_active_spec {vData ammData : Ptr} {percProg mkt feed : AccountView}
    {curSlot curTs : UInt64} {s t : SvmState}
    (active : s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_ACTIVE)
    (h : pvDepositPairAligned vData ammData percProg mkt feed curSlot curTs true s = .ok () t) :
    ActiveSpotSpec ammData mkt feed curSlot curTs s := by
  unfold pvDepositPairAligned at h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  svm_symexec h using [PercolatorVault.requireNonDup]
  simp only [active, show (STATUS_ACTIVE == STATUS_WINDDOWN || STATUS_ACTIVE == STATUS_RESOLVED) = false
    by decide, Bool.false_eq_true, ↓reduceIte] at h
  svm_symexec h using [PercolatorVault.requireNonDup]
  obtain ⟨mSlot, s1, hLoop, h⟩ := step_bind h
  svm_symexec h 6
  obtain ⟨⟨feedP, feedC⟩, s2, hParse, h⟩ := step_bind h
  obtain ⟨maxC, s3, hMul, h⟩ := step_bind h
  svm_symexec h
  exact ⟨mSlot, maxC, feedP, feedC, s1, s2, s3, hLoop, hreq_8, hreq_9, hParse, hMul, hreq_10, hreq_11⟩
/-- Terminal markets keep their recorded valuation. Active markets authenticate a live, exact spot. -/
def PairSpotSpec (ammData : Ptr) (mkt feed : AccountView) (slot ts : UInt64) (s : SvmState) : Prop :=
  s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_WINDDOWN ∨
  s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_RESOLVED ∨
  s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_ACTIVE ∧ ActiveSpotSpec ammData mkt feed slot ts s
theorem pair_spot_spec {vData ammData : Ptr} {percProg mkt feed : AccountView}
    {slot ts : UInt64} {s t : SvmState}
    (h : pvDepositPairAligned vData ammData percProg mkt feed slot ts true s = .ok () t) :
    PairSpotSpec ammData mkt feed slot ts s := by
  by_cases hw : s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_WINDDOWN
  · exact Or.inl hw
  by_cases hr : s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_RESOLVED
  · exact Or.inr (Or.inl hr)
  have ha : s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_ACTIVE := by
    unfold pvDepositPairAligned at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    svm_symexec h using [PercolatorVault.requireNonDup]
    exact hreq_5
  exact Or.inr (Or.inr ⟨ha, pair_active_spec ha h⟩)
/-- A finite execution trace, including a specification for every pair, indexed by the trailing count. -/
def PairsSpotSpec (vData ammData : Ptr) (percProg : AccountView) (slot ts : UInt64) :
    Nat → UInt64 → UInt64 → SvmState → Prop
  | 0, _, _, _ => True
  | k + 1, mc, fc, s => ∃ mn fn s1 s2 s3,
    PairSpotSpec ammData mc fc slot ts s ∧
    pvDepositPairAligned vData ammData percProg mc fc slot ts true s = .ok () s1 ∧
    nextCursor mc s1 = .ok mn s2 ∧ nextCursor fc s2 = .ok fn s3 ∧
    PairsSpotSpec vData ammData percProg slot ts k mn fn s3
theorem pairs_spot_spec (vData ammData : Ptr) (percProg : AccountView) (slot ts k : UInt64)
    {mc fc : UInt64} {s t : SvmState}
    (h : pvDepositPairsLoop vData ammData percProg mc fc k slot ts true s = .ok () t) :
    PairsSpotSpec vData ammData percProg slot ts k.toNat mc fc s := by
  generalize hn : k.toNat = n at *
  induction n generalizing k mc fc s with
  | zero => trivial
  | succ n ih =>
    have hp : k > 0 := UInt64.lt_iff_toNat_lt.mpr (by simpa only [UInt64.toNat_zero] using (show 0 < k.toNat by omega))
    have hd : (k - 1).toNat = n := by
      rw [u64_sub_toNat_noWrap (by simpa only [UInt64.toNat_one] using (show 1 ≤ k.toNat by omega))]
      change k.toNat - 1 = n
      omega
    rw [pvDepositPairsLoop] at h
    simp only [hp, ↓reduceDIte] at h
    obtain ⟨_, s1, hPair, h⟩ := step_bind h
    obtain ⟨mn, s2, hMn, h⟩ := step_bind h
    obtain ⟨fn, s3, hFn, h⟩ := step_bind h
    exact ⟨mn, fn, s1, s2, s3, pair_spot_spec hPair, hPair, hMn, hFn, ih _ h hd⟩
/-- The guard binds the matcher to this portfolio and validates every trailing market. -/
def OpenSpotTrace (vData : Ptr) (pfl perc : AccountView) (ctx : Ptr) (s : SvmState) : Prop :=
  ∃ amm feed slot ts sA sB,
    pvSkipAccounts (s.readU64 ctx) (s.readU64 (ctx + 16)) s = .ok amm sA ∧
    readPubkey sA (keyPtr amm) = readPubkey sA (pfl.dataPtr + PflOff.matcherCtx) ∧
    readPubkey sA (ownerPtr amm) = readPubkey sA (vData + PvOff.allowedMatcherProg) ∧
    sA.readU64 (amm + ABI.accDataLenOffset) = OracleAmmMatcher.AmmOff.size ∧
    sA.readU32 (dataPtr amm) = MAGIC_MRET ∧
    nextCursor amm sA = .ok feed sA ∧
    OracleAdapter.getClockSlotAndTs sA = .ok (slot, ts) sB ∧
    slot = sA.slot ∧ ts = sA.unixTimestamp ∧
    PairsSpotSpec vData (dataPtr amm) perc slot ts (s.readU64 (ctx + 16)).toNat
      (s.readU64 ctx) feed sB
def OpenSpotSpec (vData : Ptr) (pfl perc : AccountView) (ctx : Ptr) (s : SvmState) : Prop :=
  s.readU64 (pfl.dataPtr + PflOff.totalIm) ≠ 0 → OpenSpotTrace vData pfl perc ctx s
/-- The initial inventory flag selects the authenticated trace reached by the compiled handler. -/
def InputOpenSpotSpec (vData : Ptr) (pfl perc : AccountView) (ctx : Ptr)
    (initial checked : SvmState) : Prop :=
  initial.readU64 (pfl.dataPtr + PflOff.totalIm) ≠ 0 → OpenSpotTrace vData pfl perc ctx checked
theorem check_spot_spec {vData ctx : Ptr} {pfl perc : AccountView} {s t : SvmState}
    (h : pvCheckDepositSpotAligned vData pfl perc ctx true s = .ok () t) :
    OpenSpotSpec vData pfl perc ctx s := by
  intro hopen
  unfold pvCheckDepositSpotAligned at h
  svm_symexec +split h using [PercolatorVault.requireNonDup]
  all_goals first | exact absurd ‹_› (by simpa using hopen) | skip
  obtain ⟨amm, sA, hSkip, h⟩ := step_bind h
  svm_symexec h using [PercolatorVault.requireNonDup]
  obtain ⟨⟨slot, ts⟩, sB, hClk, h⟩ := step_bind h
  simp only [UInt64.add_zero] at hSkip hreq_4 h
  exact ⟨amm, feedStart, slot, ts, sA, sB, hSkip, hreq_1, hreq_2, hreq_3, hreq_4,
    hcursor, hClk, (pv_getClockSlotAndTs_ok hClk).1, (pv_getClockSlotAndTs_ok hClk).2,
    pairs_spot_spec _ _ _ _ _ _ h⟩
theorem mbind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [bind, SolanaM.bind, h]
private theorem context_start_read (s : SvmState) (p mc key k : UInt64)
    (bound : p.toNat + 24 < 2 ^ 64) :
    (((s.writeU64 p mc).writeU64 (p + 8) key).writeU64 (p + 16) k).readU64 p = mc := by
  have p8 : (p + 8).toNat = p.toNat + 8 :=
    u64_add_toNat_noWrap (by simpa only [UInt64.reduceToNat] using (show p.toNat + 8 < 2 ^ 64 by omega))
  have p16 : (p + 16).toNat = p.toNat + 16 :=
    u64_add_toNat_noWrap (by simpa only [UInt64.reduceToNat] using (show p.toNat + 16 < 2 ^ 64 by omega))
  have hle {q : UInt64} (hq : q.toNat ≤ 0xFFFFFFFFFFFFFFF7) : q ≤ 0xFFFFFFFFFFFFFFF7 :=
    UInt64.le_iff_toNat_le.mpr (by simpa only [UInt64.reduceToNat] using hq)
  rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))
        (hle (by omega)) (hle (by omega)),
      SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (UInt64.le_refl _))
        (hle (by omega)) (hle (by omega))]
  exact SvmState.readU64_writeU64_same _ _ _
/-- Necessary condition of the complete compiled handler, including zero payouts and any queue delay. -/
theorem handleWithdrawVault_open_requires_spot_aligned {input : Ptr} {s t : SvmState}
    (h : handleWithdrawVault input s = .ok () t)
    (room : 2000 ≤ s.stackSp.toNat) :
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (receipt owner dest dex pfl auth mint dexVault tok perc : AccountView)
      (ctx slot cap nav : UInt64) (pre navOut aligned : SvmState),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
      nextCursor vault s = .ok receipt s ∧ nextCursor receipt s = .ok owner s ∧
      nextCursor owner s = .ok dest s ∧ nextCursor dest s = .ok dex s ∧
      nextCursor dex s = .ok pfl s ∧ nextCursor pfl s = .ok auth s ∧
      nextCursor auth s = .ok mint s ∧ nextCursor mint s = .ok dexVault s ∧
      nextCursor dexVault s = .ok tok s ∧ nextCursor tok s = .ok perc s ∧
      loadFreshPvNav vault.dataPtr pfl perc ctx slot 0 pre = .ok (cap, nav) navOut ∧
      pvCheckDepositSpotAligned vault.dataPtr pfl perc ctx true navOut = .ok () aligned ∧
      OpenSpotSpec vault.dataPtr pfl perc ctx navOut ∧
      SymFrame (fun p => inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 p) s pre ∧
      SymFrame (fun p => inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 p) s navOut ∧
      (∀ p : Ptr, s.stackSp.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
        (∀ q, inSpan p 8 q → ¬ inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 q) →
        navOut.readU64 p = s.readU64 p) ∧
      (192 ≤ pre.stackSp.toNat → ∀ p : Ptr, pre.stackSp.toNat ≤ p.toNat →
        p.toNat + 8 ≤ 2 ^ 64 → navOut.readU64 p = pre.readU64 p) ∧
      (s.stackSp.toNat ≤ (pfl.dataPtr + PflOff.totalIm).toNat →
        (pfl.dataPtr + PflOff.totalIm).toNat + 8 ≤ 2 ^ 64 →
        (∀ q, inSpan (pfl.dataPtr + PflOff.totalIm) 8 q →
          ¬ inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 q) →
        InputOpenSpotSpec vault.dataPtr pfl perc ctx s navOut) ∧
      ∃ countState k mc,
        SymFrame (fun p => inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 p) s countState ∧
        pvDepositMktCount vault.dataPtr pfl (n - 1) countState = .ok k countState ∧
        (if n > 11 then nextCursor perc else pure 0) countState = .ok mc countState ∧
        ctx = pre.stackSp ∧ pre.readU64 ctx = mc ∧ pre.readU64 (ctx + 16) = k ∧
        navOut.readU64 ctx = mc ∧ navOut.readU64 (ctx + 16) = k := by
  unfold handleWithdrawVault at h
  svm_symexec h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  svm_symexec h using [PercolatorVault.getClockSlot]
  svm_symexec +split h using [pvDepositMktCount]
  all_goals
    obtain ⟨⟨cap, nav⟩, navOut, hNav, h⟩ := step_bind h
    obtain ⟨_, aligned, hSpot, _⟩ := step_bind h
    have clockAlloc : SymFrame (fun _ => False) s s₁ := by
      rw [hs₁]
      exact ⟨fun _ _ => rfl, by simpa only [withStackSp_stackSp] using (show a.toNat ≤ _ by omega), rfl⟩
    have pendingWrite : SymFrame (WSpan (vault.dataPtr + PvOff.totalPendingShares) 8) s₂ s₃ := by
      rw [hs₃]
      exact SymFrame.of_writeU64 _ _ _
    have hs := hstack.1
    have ctxBound : mCtx.toNat + 24 < 2 ^ 64 := by
      have h := s₃.stackSp.toNat_lt
      omega
    have ctx16 : (mCtx + 16).toNat = mCtx.toNat + 16 := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat]
      omega
    have ctxSp : s₇.stackSp = mCtx := by
      simp only [hs₇, hs₆, hs₅, hs₄, withStackSp, SvmState.writeU64, SvmState.writeU32,
        SvmState.writeU16, SvmState.writeU8]
    have nf := (nav_frame (by omega) hNav).1
    have sf : SymFrame (fun p => inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 p) s navOut := by
      svm_frame_close
    refine ⟨n, vault, ix, progId, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda,
      mint, dexVault, tokProg, percProg, mCtx, _, cap, nav, _, navOut, aligned,
      hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4,
      hcursor_5, hcursor_6, hcursor_7, hcursor_8, hcursor_9, hNav, hSpot, check_spot_spec hSpot,
      by svm_frame_close, sf,
      fun p above finish avoid => sf.readU64_preserved above finish avoid,
      fun room p above finish =>
        (nav_frame room hNav).1.readU64_preserved above finish (fun _ _ h => h),
      fun above finish avoid hopen =>
        check_spot_spec hSpot (sf.readU64_preserved above finish avoid ▸ hopen), ?_⟩
    first
      | refine ⟨_, nMkts, mktStart, ?_, hpvDepositMktCount, ?_, ?_, ?_, ?_, ?_, ?_⟩
      | refine ⟨_, nMkts, 0, ?_, hpvDepositMktCount, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · svm_frame_close
    · first
        | simpa only [hc, ↓reduceIte] using hcursor_10
        | simp only [hc, ↓reduceIte, pure_ok_iff, and_self]
    · exact ctxSp.symm
    · simp only [hs₇, hs₆, hs₅, UInt64.add_zero]
      exact context_start_read _ _ _ _ _ ctxBound
    · svm_frame_close
    · rw [nf.readU64_preserved (p := mCtx) (by simp only [ctxSp, Nat.le_refl]) (by omega) (fun _ _ h => h)]
      simp only [hs₇, hs₆, hs₅, UInt64.add_zero]
      exact context_start_read _ _ _ _ _ ctxBound
    · rw [nf.readU64_preserved (p := mCtx + 16) (by
        rw [ctxSp, ctx16]
        omega) (by
        rw [ctx16]
        omega) (fun _ _ h => h)]
      svm_frame_close
theorem dispatch_op3_eq {input : Ptr} {s : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hp : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (ho : s.readU8 (ix.ptr + 0) = 3) (hi : ix.len ≥ 1) :
    PercolatorVault.dispatch input s = handleWithdrawVault input s := by
  unfold dispatch
  rw [mbind_ok hp]
  change (SolanaM.require (decide (ix.len ≥ 1)) Err.invalidInstructionData >>= _) s = _
  rw [mbind_ok (require_succeeds _ _ s (decide_eq_true hi))]
  change (loadU8 ix.ptr 0 >>= _) s = _
  rw [mbind_ok (rfl : loadU8 ix.ptr 0 s = .ok (s.readU8 (ix.ptr + 0)) s)]
  simp only [ho, show ((3 : UInt8) == 0) = false by decide,
    show ((3 : UInt8) == 1) = false by decide, show ((3 : UInt8) == 2) = false by decide,
    show ((3 : UInt8) == 3) = true by decide, Bool.false_eq_true, ↓reduceIte]
/-- Dispatcher opcode 3 has the same complete-handler necessary condition. -/
theorem dispatch_op3_is_handleWithdrawVault {input : Ptr} {s t : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hp : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (ho : s.readU8 (ix.ptr + 0) = 3)
    (h : PercolatorVault.dispatch input s = .ok () t) : handleWithdrawVault input s = .ok () t := by
  unfold dispatch at h
  svm_symexec h
  cases hp.symm.trans hparse
  simpa only [ho, show ((3 : UInt8) == 0) = false by decide,
    show ((3 : UInt8) == 1) = false by decide, show ((3 : UInt8) == 2) = false by decide,
    show ((3 : UInt8) == 3) = true by decide, Bool.false_eq_true, ↓reduceIte] using h
end Percolator.Verify.AbstractVaultWithdrawSpotSafety
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawSpotSafety."
