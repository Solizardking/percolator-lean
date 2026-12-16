import Percolator.PercolatorVault
import Percolator.OracleAmmMatcher
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.LoopAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
namespace Percolator.Verify.AbstractVaultAmmRewards
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
theorem pv_getClockSlot_eq (r : UInt64) (s s' : SvmState) (h : PercolatorVault.getClockSlot s = .ok r s') :
  LeanSVM.getClockSlot s = .ok r s' := by
  simpa only [PercolatorVault.getClockSlot, LeanSVM.getClockSlot, LeanSVM.getClock, bind_ok_iff, require_ok_iff,
    loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using h
def withNavCtx (nMkts percProg : Ptr) (k : Ptr → SolanaM α) : SolanaM α := do
  let mktStart ← if nMkts > 0 then nextCursor percProg else pure 0
  let ctx ← stackAlloc 24
  storeU64 ctx 0 mktStart
  storeU64 ctx 8 (keyPtr percProg)
  storeU64 ctx 16 nMkts
  k ctx
def pvNavCtx (nMkts : UInt64) (percProg : Ptr) : SolanaM Ptr := withNavCtx nMkts percProg pure
/-- First-deposit receipt initialization arm of `handleDepositVault`. -/
def pvInitDepositReceipt (vault receipt depositor : AccountView) : SolanaM Unit := do
  let rData := dataPtr receipt
  SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
  CPI.zeroWords rData 0 (PercolatorVault.PvRecOff.size >>> 3)
  storeU32 rData PercolatorVault.PvRecOff.magic PercolatorVault.MAGIC_PVREC
  pubkeyCopy (rData + PercolatorVault.PvRecOff.vault) (keyPtr vault)
  pubkeyCopy (rData + PercolatorVault.PvRecOff.owner) (keyPtr depositor)
theorem navCtx_bind {n perc : Ptr} {k : Ptr → SolanaM Unit} {s t : SvmState} (h : withNavCtx n perc k s = .ok ()
  t) : ∃ ctx u, pvNavCtx n perc s = .ok ctx u ∧ k ctx u = .ok () t := by
  apply step_bind (m := pvNavCtx n perc)
  unfold pvNavCtx withNavCtx at *
  split at h
  all_goals simp_all only [↓reduceIte, bind_assoc, pure_bind]
open Percolator.PercolatorVault
theorem compiled_pv_accrue_freezes_queued_shares {rData : Ptr} {curSlot : UInt64} {s s' : SvmState} (hv : SpanValid
  rData PvRecOff.size) (h : accruePvReceipt rData curSlot s = .ok () s') (hq : s.readU64 (rData + PvRecOff.shares) =
  s.readU64 (rData + PvRecOff.pendingWithdrawShares)) : s'.readU64 (rData + PvRecOff.cumShareSlots) = s.readU64 (rData +
  PvRecOff.cumShareSlots) ∧ s'.readU64 (rData + PvRecOff.lastAccrualSlot) = curSlot := by
  unfold accruePvReceipt at h
  svm_symexec h
  refine ⟨?_, by svm_frame_close⟩
  rw [show s'.readU64 _ = s₁.readU64 (rData + PvRecOff.cumShareSlots) by svm_frame_close, hs₁]
  grind [SvmState.readU64_writeU64_same, satMul64, PercolatorVault.satAdd64]
theorem compiled_pv_cancelWithdraw_resets_start_slot {input : Ptr} {s s' : SvmState} (hSpLo : 40 < s.stackSp.toNat)
  (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleCancelWithdrawVault input s = .ok () s') : ∃ (vault receipt
  owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr), Input.parseStrict3 input PErr.aliasedAccounts s = .ok
  (vault, receipt, owner, ix, progId) s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ readPubkey s (dataPtr receipt +
  PvRecOff.owner) = readPubkey s (keyPtr owner) ∧ readPubkey s (dataPtr receipt + PvRecOff.vault) = readPubkey s (keyPtr
  vault) ∧ (SpanValid (dataPtr receipt) PvRecOff.size → s'.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares) =
  0 ∧ s'.readU64 (dataPtr receipt + PvRecOff.withdrawRequestSlot) = 0 ∧ s'.readU64 (dataPtr receipt +
  PvRecOff.withdrawUnlockSlot) = 0 ∧ s'.readU64 (dataPtr receipt + PvRecOff.exitCapPayout) = 0 ∧ s'.readU64 (dataPtr
  receipt + PvRecOff.startSlot) = s.slot) := by
  unfold handleCancelWithdrawVault at h
  svm_symexec h using [checkPvVault]
  obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  have ⟨hSlot, _, _, _, _⟩ := DoStep.do_getSlot_ok hSpLo hSpHi (pv_getClockSlot_eq _ _ _ hClk)
  svm_symexec h using [accruePvReceipt]
  exact ⟨vault, receipt, owner, _, progId, hparse, hreq_1, hreq_9, hreq_8, fun hv => ⟨by svm_frame_close,
    by svm_frame_close, by svm_frame_close, by svm_frame_close,
    (by svm_frame_close : s'.readU64 _ = curSlot).trans hSlot⟩⟩
def PvRequestConcl (input : Ptr) (s s' : SvmState) : Prop := ∃ (n : UInt64) (vault : AccountView) (ix :
  LeanSVM.ByteSlice) (progId receipt owner vaultPfl percProg mCtx : Ptr) (sC pre navOut : SvmState) (totCap nav :
  UInt64), Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ vault.nextCursor s = .ok receipt s ∧ nextCursor
  receipt s = .ok owner s ∧ nextCursor owner s = .ok vaultPfl s ∧ nextCursor vaultPfl s = .ok percProg s ∧ s.readU8
  (owner + ABI.accIsSignerOffset) ≠ 0 ∧ 0 < (s.readU64 (ix.ptr + 1)).toNat ∧ s.readU64 (ix.ptr + 1) ≤ s.readU64 (dataPtr
  receipt + PvRecOff.shares) ∧ s.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
  PercolatorVault.getClockSlot s = .ok s.slot sC ∧ pvNavCtx (n - 5) percProg sC = .ok mCtx pre ∧ loadFreshPvNav
  vault.dataPtr vaultPfl percProg mCtx s.slot 2 pre = .ok (totCap, nav) navOut ∧ (SpanValid (dataPtr receipt)
  PvRecOff.size → SpanValid vault.dataPtr PvOff.size → s'.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares) =
  s.readU64 (ix.ptr + 1) ∧ s'.readU64 (dataPtr receipt + PvRecOff.withdrawRequestSlot) = s.slot ∧ (s'.readU64 (dataPtr
  receipt + PvRecOff.withdrawUnlockSlot)).toNat = s.slot.toNat + (s.readU64 (vault.dataPtr +
  PvOff.withdrawDelaySlots)).toNat ∧ (totCap = 0 → (s'.readU64 (dataPtr receipt + PvRecOff.exitCapPayout)).toNat = 0) ∧
  (totCap ≠ 0 → 8 ≤ navOut.stackSp.toNat → (s'.readU64 (dataPtr receipt + PvRecOff.exitCapPayout)).toNat = (s.readU64
  (ix.ptr + 1)).toNat * totCap.toNat / (s.readU64 (vault.dataPtr + PvOff.totalShares)).toNat))
theorem compiled_pv_requestWithdraw_locks_timer_and_cap {input : Ptr} {s s' : SvmState} (hSpLo : 200 < s.stackSp.toNat)
  (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleRequestWithdrawVault input s = .ok () s') : PvRequestConcl
  input s s' := by
  unfold handleRequestWithdrawVault at h
  svm_symexec h using [checkPvVault, PercolatorVault.requireNonDup]
  obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  have ⟨hSlot, _, hSp, hFr, _⟩ := DoStep.do_getSlot_ok (by omega) hSpHi (pv_getClockSlot_eq _ _ _ hClk)
  subst hSlot
  svm_symexec h
  obtain ⟨mCtx, pre, hCtx, h⟩ := navCtx_bind (n := n - 5) (perc := percProg) h
  obtain ⟨⟨totCap, navDep⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
  refine ⟨n, vault, ix, progId, receipt, owner, vaultPfl, percProg, mCtx, sC, pre, navOut, totCap, navDep, hparse,
    hcursor, hcursor_1, hcursor_2, hcursor_3, hreq_6, UInt64.lt_iff_toNat_lt.mp hreq_17.1.1.1,
    hreq_17.1.1.2, hreq_18, hClk, hCtx, hNav, fun hvR hvV => ?_⟩
  rw [show sC.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots) =
      s.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots) by svm_frame_close] at hadd h
  generalize dataPtr receipt = rData at *
  generalize s.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots) = delay at *
  by_cases zero : (totCap == 0) = true
  all_goals simp only [zero, Bool.false_eq_true, ↓reduceIte] at h
  all_goals
    obtain ⟨capPayout, sM, hCap, h⟩ := (bind_ok_iff ..).mp h
    svm_symexec h using [accruePvReceipt, checkedAdd64]
    have eUnl : s'.readU64 (rData + PvRecOff.withdrawUnlockSlot) = s.slot + delay := by svm_frame_close
    have eCap : s'.readU64 (rData + PvRecOff.exitCapPayout) = capPayout := by
      svm_frame_close
    refine ⟨by svm_frame_close, by svm_frame_close, by rw [eUnl, UInt64.toNat_add, Nat.mod_eq_of_lt hadd],
      fun hz => ?_, fun hnz hr => ?_⟩
  · exact eCap ▸ (pure_ok_iff ..).mp hCap |>.1 ▸ rfl
  · exact absurd (beq_iff_eq.mp ‹(totCap == 0) = true›) hnz
  · exact absurd (beq_iff_eq.mpr hz) ‹¬ (totCap == 0) = true›
  · rw [eCap, (Math.mulDiv64_ok_spec _ _ _ _ _ _ hr hCap).2.1]
/-- Effects of `pvApplyDepositReceipt`: latest `startSlot`, smallest `minShares`, exact share growth. -/
def PvDepositEffects (rData vData : Ptr) (curSlot amount mintSh newTotSh : UInt64) (s s' : SvmState) : Prop :=
  (s'.readU64 (rData + PvRecOff.shares)).toNat = (s.readU64 (rData + PvRecOff.shares)).toNat + mintSh.toNat ∧ s'.readU64
  (rData + PvRecOff.startSlot) = curSlot ∧ s'.readU64 (rData + PvRecOff.lastDepositSlot) = curSlot ∧ s'.readU64 (vData +
  PvOff.totalShares) = newTotSh ∧ s'.readU64 (rData + PvRecOff.minShares) = (if s.readU64 (rData + PvRecOff.shares) == 0
  then s.readU64 (rData + PvRecOff.shares) + mintSh else if s.readU64 (rData + PvRecOff.minShares) <= s.readU64 (rData +
  PvRecOff.shares) + mintSh then s.readU64 (rData + PvRecOff.minShares) else s.readU64 (rData + PvRecOff.shares) +
  mintSh) ∧ s'.readU64 (rData + PvRecOff.minShares) ≤ s'.readU64 (rData + PvRecOff.shares) ∧ s'.readU64 (vData +
  PvOff.totalDeposited) = PercolatorVault.satAdd64 (s.readU64 (vData + PvOff.totalDeposited)) amount
theorem compiled_pv_applyDeposit_effects {rData vData : Ptr} {existing : Bool} {curSlot amount mintSh newTotSh : UInt64}
  {s s' : SvmState} (hr : SpanValid rData PvRecOff.size) (hv : SpanValid vData PvOff.size) (hd : spansDisjoint rData
  PvRecOff.size vData PvOff.size) (h : pvApplyDepositReceipt rData vData existing curSlot amount mintSh newTotSh s = .ok
  () s') : PvDepositEffects rData vData curSlot amount mintSh newTotSh s s' := by
  unfold pvApplyDepositReceipt at h
  svm_symexec +split h using [accruePvReceipt]
  all_goals first
    | have a1 : s₂.readU64 (rData + PvRecOff.shares) = s.readU64 (rData + PvRecOff.shares) := by svm_frame_close
      have a2 : s₂.readU64 (rData + PvRecOff.minShares) = s.readU64 (rData + PvRecOff.minShares) := by svm_frame_close
      rw [a1, a2] at hs₈
      rw [a1] at hs₄ hadd
      rw [show s₈.readU64 (vData + PvOff.totalDeposited) = s.readU64 _ by svm_frame_close] at hs₉
    | rw [show s₆.readU64 (vData + PvOff.totalDeposited) = s.readU64 _ by svm_frame_close] at hs₇
  all_goals
    let shares := s.readU64 (rData + PvRecOff.shares) + mintSh
    let floor := s.readU64 (rData + PvRecOff.minShares)
    have eSh : s'.readU64 (rData + PvRecOff.shares) = shares := by svm_frame_close
    have eMin : s'.readU64 (rData + PvRecOff.minShares) =
        (if s.readU64 (rData + PvRecOff.shares) == 0 then shares else min floor shares) := by
      svm_frame_close
    refine ⟨eSh ▸ MathAuto.toNat_add_eq hadd, by svm_frame_close, by svm_frame_close,
      by svm_frame_close, eMin, ?_, by svm_frame_close⟩
    rw [eMin, eSh]
    grind [Std.min_le_right]
/-- `DepositVault` trailing-market count: flat vault keeps `n - 10`, open vault needs `n = 11 + 2k` with `k >= 1`. -/
def PvMktCountSpec (vaultPfl : AccountView) (n nMkts : UInt64) (s : SvmState) : Prop :=
  (s.readU64 (vaultPfl.dataPtr + PflOff.totalIm) = 0 → nMkts = n - 10) ∧
  (s.readU64 (vaultPfl.dataPtr + PflOff.totalIm) ≠ 0 → 13 ≤ n ∧ (n - 11) &&& 1 = 0 ∧ nMkts = (n - 11) >>> 1)

theorem compiled_pvDepositMktCount_spec {vData : Ptr} {vaultPfl : AccountView} {n nMkts : UInt64} {s t : SvmState}
    (h : pvDepositMktCount vData vaultPfl n s = .ok nMkts t) : PvMktCountSpec vaultPfl n nMkts s := by
  unfold pvDepositMktCount at h
  unfold PvMktCountSpec
  svm_symexec +split h
  · exact ⟨fun _ => hret, fun hne => absurd hc hne⟩
  · exact ⟨fun hz => absurd hz hc, fun _ => ⟨hreq_2.1, hreq_2.2, hret⟩⟩
def PvDepositConcl (input : Ptr) (s : SvmState) : Prop := ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice)
  (progId receipt depositor : Ptr) (minOut curSlot : UInt64) (sI sC : SvmState), Input.parseIxOnly input s = .ok (n,
  vault, ix, progId) s ∧ vault.nextCursor s = .ok receipt s ∧ nextCursor receipt s = .ok depositor s ∧ (s.readU32
  (dataPtr receipt + PvRecOff.magic) ≠ 0 → sI = s) ∧ (s.readU32 (dataPtr receipt + PvRecOff.magic) = 0 →
  pvInitDepositReceipt vault receipt depositor s = .ok () sI) ∧ OracleAmmMatcher.ammOptIxU64 ix 17 9 sI = .ok minOut sI
  ∧ PercolatorVault.getClockSlot sI = .ok curSlot sC ∧ ∃ (vaultPfl percProg : AccountView)
  (mCtx : Ptr) (nMkts : UInt64) (sM pre navOut aligned : SvmState) (totCap : UInt64),
  pvDepositMktCount vault.dataPtr vaultPfl n sC = .ok nMkts sM ∧ PvMktCountSpec vaultPfl n nMkts sC ∧
  pvNavCtx nMkts percProg sM = .ok mCtx pre ∧
  loadFreshPvNav vault.dataPtr vaultPfl percProg mCtx curSlot 1 pre =
  .ok (totCap, totCap) navOut ∧ pvCheckDepositSpotAligned vault.dataPtr vaultPfl percProg
  mCtx false navOut = .ok () aligned ∧
  (8 ≤ aligned.stackSp.toNat → ∃ (mintSh
  newTotSh : UInt64) (sPre sPost : SvmState), (aligned.readU64 (vault.dataPtr + PvOff.totalShares) = 0 →
  sPre = aligned) ∧
  (aligned.readU64 (vault.dataPtr + PvOff.totalShares) ≠ 0 → Math.mulDiv64 (s.readU64 (ix.ptr + 1)) (aligned.readU64
  (vault.dataPtr + PvOff.totalShares)) totCap aligned = .ok mintSh sPre) ∧ minOut ≤ mintSh ∧ pvApplyDepositReceipt
  (dataPtr receipt) vault.dataPtr (s.readU32 (dataPtr receipt + PvRecOff.magic) != 0) curSlot (s.readU64 (ix.ptr + 1))
  mintSh newTotSh sPre = .ok () sPost ∧ (SpanValid (dataPtr receipt) PvRecOff.size → SpanValid vault.dataPtr PvOff.size
  → spansDisjoint (dataPtr receipt) PvRecOff.size vault.dataPtr PvOff.size → PvDepositEffects (dataPtr receipt)
  vault.dataPtr curSlot (s.readU64 (ix.ptr + 1)) mintSh newTotSh sPre sPost))
theorem compiled_pv_deposit_updates_minShares_and_startSlot {input : Ptr} {s s' : SvmState} (h : handleDepositVault
  input s = .ok () s') : PvDepositConcl input s := by
  unfold handleDepositVault at h
  svm_symexec h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  split at h
  all_goals rename_i existing
  all_goals first
    | iterate 5 rw [← bind_assoc] at h
      obtain ⟨_, sI, init, h⟩ := step_bind h
      have initialized : pvInitDepositReceipt vault receipt depositor s = .ok () sI := by
        simpa only [pvInitDepositReceipt, bind_assoc] using init
    | svm_symexec h
  all_goals
    obtain ⟨minOut, hOpt, h⟩ := (do_bind_pure_ok_iff (by
      simp only [OracleAmmMatcher.ammOptIxU64, SvmPeel.PureOp.pureM]) ..).mp h
    obtain ⟨curSlot, sC, hClk, h⟩ := step_bind h
    refine ⟨n, vault, ix, progId, receipt, depositor, minOut, curSlot, _, sC, hparse, hcursor, hcursor_1,
      by grind, by grind, hOpt, hClk, ?_⟩
    obtain ⟨nMkts, sM, hCnt, h⟩ := step_bind h
    obtain ⟨mCtx, pre, hCtx, h⟩ := navCtx_bind (n := nMkts) (perc := percProg) h
    obtain ⟨⟨totCap, navDep⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
    replace ⟨_, aligned, hAl, h⟩ := (bind_ok_iff ..).mp h
    svm_symexec h
    refine ⟨vaultPfl, percProg, mCtx, nMkts, sM, pre, navOut, aligned, totCap, hCnt,
      compiled_pvDepositMktCount_spec hCnt, hCtx, ‹navDep = totCap› ▸ hNav, hAl, fun hroom2 => ?_⟩
    subst ‹navDep = totCap›
    svm_symexec +split h
  all_goals
    obtain ⟨_, sPost, hApp, _⟩ := (bind_ok_iff ..).mp h
    refine ⟨_, _, _, sPost, ?_, ?_, by assumption, hApp, fun hr hv hd => compiled_pv_applyDeposit_effects hr hv hd hApp⟩
  all_goals first | exact fun _ => rfl | exact fun _ => ‹_› | exact (absurd · ‹_›) | exact (absurd ‹_› ·)
theorem compiled_pv_exitCap_gate_and_cap {rData : Ptr} {burnSh livePayout curSlot payout : UInt64} {s s' : SvmState}
  (hroom : MathSpecs.StackRoom s 8) (h : pvExitCapLimit rData burnSh livePayout curSlot s = .ok payout s') : 0 <
  (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat ∧ burnSh ≤ s.readU64 (rData +
  PvRecOff.pendingWithdrawShares) ∧ s.readU64 (rData + PvRecOff.withdrawUnlockSlot) ≤ curSlot ∧ payout ≤ livePayout ∧
  payout.toNat ≤ burnSh.toNat * (s.readU64 (rData + PvRecOff.exitCapPayout)).toNat / (s.readU64 (rData +
  PvRecOff.pendingWithdrawShares)).toNat := by
  unfold pvExitCapLimit at h
  svm_peel_branches h using hroom
  svm_u64_arith
theorem compiled_pv_applyWithdraw_shrinks_minShares {receipt owner : AccountView} {remSh burnSh : UInt64} {s s' :
  SvmState} (hr : SpanValid (dataPtr receipt) PvRecOff.size) (hroom : MathSpecs.StackRoom s 8) (hrem : remSh ≠ 0) (h :
  pvApplyWithdrawReceipt receipt owner remSh burnSh s = .ok () s') : s'.readU64 (dataPtr receipt + PvRecOff.shares) =
  remSh ∧ s'.readU64 (dataPtr receipt + PvRecOff.minShares) = (if s.readU64 (dataPtr receipt + PvRecOff.minShares) <=
  remSh then s.readU64 (dataPtr receipt + PvRecOff.minShares) else remSh) ∧ s'.readU64 (dataPtr receipt +
  PvRecOff.minShares) ≤ remSh := by
  unfold pvApplyWithdrawReceipt at h
  svm_symexec +split h using [pvCommitExitQueue]
  all_goals
    let floor := s.readU64 (dataPtr receipt + PvRecOff.minShares)
    have eq : s'.readU64 (dataPtr receipt + PvRecOff.minShares) = min floor remSh := by
      svm_frame_close
    exact ⟨by svm_frame_close, eq, eq ▸ Std.min_le_right⟩
end Percolator.Verify.AbstractVaultAmmRewards
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultAmmRewards."
