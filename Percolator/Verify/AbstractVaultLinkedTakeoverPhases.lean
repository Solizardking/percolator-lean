import Percolator.Verify.AbstractLinkedCfgKeep
import Percolator.Verify.AbstractShareLedgerVaultTakeoverCommitE
import LeanSVM.Verify.Hygiene

/-!
Phases of a successful `PercolatorVault` Op 4 run with the runtime configuration (Issue #176).

`takeover_phases_cfg` is `AbstractShareLedgerVaultTakeover.takeover_handler_commit_phases_core` with two more
facts about the state `s0` at which the liquidation CPI helper runs: the transaction data-allocation counter
and the caller slot privileges are those of the entry state. The linked-CPI replay needs the counter at the
syscall. The CPI-free phases keep the configuration (`kc_pvTakeoverSpotGap`, `kc_pvCheckTakeoverFee`,
`kc_takeoverSweepAccounts`, derived by `AbstractLinkedCfgKeep.kc_derive`).
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverPhases

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractLinkedCfgKeep

kc_derive OracleAmmMatcher.findAmmMarketSlotLoop pvLegRawByMid
kc_derive pvTakeoverSpotGap
kc_derive pvCheckTakeoverFee takeoverSweepAccounts

/-- The counter writes and the entry-cap check that end the handler. -/
def finishBody (vault pfl : AccountView) (preFee postFee : UInt64) : SolanaM Unit := do
  if (← AccountView.isWritable vault) then
    let gained := if postFee > preFee then postFee - preFee else 0
    storeU64 vault.dataPtr PvOff.totalTakeoverCount
      (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverCount) 1)
    storeU64 vault.dataPtr PvOff.totalTakeoverFees
      (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverFees) gained)
  let postCap ← loadU64 pfl.dataPtr PflOff.capital
  let postLock ← loadU64 pfl.dataPtr PflOff.totalLockedMm
  let postIm ← loadU64 pfl.dataPtr PflOff.totalIm
  let postEq ← checkedAdd64 postCap postLock
  SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded

private theorem sweep_branch
    {vault pfl perc fee : AccountView} {dex auth mint dexVault token : AccountView}
    {vk : Ptr} {bump : UInt8} {preFee postFee : UInt64} {s2 t : SvmState}
    (run : (do
      if postFee > preFee then
        let gained := postFee - preFee
        let accs7 ← stackAlloc 56
        storeU64 accs7 0 dex
        storeU64 accs7 8 pfl
        storeU64 accs7 16 auth
        storeU64 accs7 24 fee
        storeU64 accs7 32 mint
        storeU64 accs7 40 dexVault
        storeU64 accs7 48 token
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral gained vk bump 1
      finishBody vault pfl preFee postFee) s2 = .ok () t) :
    ∃ s3,
      ((postFee > preFee ∧ ∃ accs7 u,
        takeoverSweepAccounts dex pfl auth fee mint dexVault token s2 = .ok accs7 u ∧
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 u =
          .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) ∧
      finishBody vault pfl preFee postFee s3 = .ok () t := by
  split at run
  · rename_i gained
    have run' : (takeoverSweepAccounts dex pfl auth fee mint dexVault token >>= fun accs7 =>
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 >>=
        fun _ => finishBody vault pfl preFee postFee) s2 = .ok () t := by
      simpa only [takeoverSweepAccounts, bind_assoc, pure_bind] using run
    obtain ⟨accs7, u, prep, run'⟩ := (bind_ok_iff ..).mp run'
    obtain ⟨_, s3, sweep, finish⟩ := (bind_ok_iff ..).mp run'
    exact ⟨s3, Or.inl ⟨gained, accs7, u, prep, sweep⟩, finish⟩
  · exact ⟨s2, Or.inr ⟨‹_›, rfl⟩, run⟩

theorem takeover_phases_cfg {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) :
    ∃ (vault pfl perc fee victim trail : AccountView) (accs qty vk count mid gap preFee preRaw : Ptr)
      (bump : UInt8) (postFee : UInt64) (s0 s1 s2 s3 : SvmState),
      ∃ entry : TakeoverEntry input s vault pfl perc fee victim,
      count = entry.count - 13 ∧
      MathSpecs.StackStep s s0 200 ∧
      ((0 < count ∧ AccountView.nextCursor entry.feed s0 = .ok trail s0) ∨
        (¬ 0 < count ∧ trail = 0)) ∧
      ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map (fun k => s0.readU64 (accs + k)) =
        [entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault, entry.token, pfl, entry.auth] ∧
      MemStackOr s s0 (fun _ => False) ∧
      (s0.cpiHandler = s.cpiHandler ∧ s0.linkedCalleeProgs = s.linkedCalleeProgs ∧
        s0.txDataAllocated = s.txDataAllocated ∧ s0.callerSlotPrivileges = s.callerSlotPrivileges) ∧
      cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s0 = .ok () s1 ∧
      pvCheckTakeoverFee fee victim.dataPtr mid gap preFee preRaw s1 = .ok postFee s2 ∧
      ((postFee > preFee ∧ ∃ accs7 u,
        takeoverSweepAccounts entry.dex pfl entry.auth fee entry.mint entry.dexVault entry.token s2 =
          .ok accs7 u ∧
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 u =
          .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) ∧
      finishBody vault pfl preFee postFee s3 = .ok () t := by
  unfold handleVaultTakeoverLiquidate at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, pvPubkeyIsZero]
  let entry : TakeoverEntry input s vault vaultPfl percProg vaultFeeTok victimPfl :=
    ⟨n, ix, progId, ammCtx, dex, mkt, mint, dexVault, tokProg, vaultAuthPda, feedAcc,
      hparse, hreq, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6,
      hcursor_7, hcursor_8, hcursor_9, hcursor_10, hcursor_11, fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals assumption, hreq_14, hreq_15, hreq_16⟩
  obtain ⟨gap, g, gapRun, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨gA, gH, gL, gP, _⟩ := (kc_pvTakeoverSpotGap _ _ _ _).keep s gap g gapRun
  have ⟨gapFrame, gapStack⟩ := takeover_spot_stack (by omega) hi gapRun
  svm_symexec +split run
  all_goals
    have prefixStack : MathSpecs.StackStep s g₁₀ 200 := ⟨by
      have := gapStack.1
      have := hstack.1
      omega, by
      have := gapStack.2
      have := hstack.2
      omega⟩
    first
    | have trailing : ((0 < n - 13 ∧ AccountView.nextCursor entry.feed g₁₀ = .ok trailStart g₁₀) ∨
          (¬ 0 < n - 13 ∧ trailStart = 0)) := Or.inl ⟨hc, hcursor_12⟩
    | have trailing : ((0 < n - 13 ∧ AccountView.nextCursor entry.feed g₁₀ = .ok 0 g₁₀) ∨
          (¬ 0 < n - 13 ∧ (0 : Ptr) = 0)) := Or.inr ⟨hc, rfl⟩
    have pointers : ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map
        (fun k => g₁₀.readU64 (accs9 + k)) =
        [dex, mkt, victimPfl, vaultFeeTok, mint, dexVault, tokProg, vaultPfl, vaultAuthPda] := by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals svm_pres_close
    obtain ⟨_, s1, liquidate, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨postFee, s2, feeRun, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨s3, sweepBranch, finish⟩ := sweep_branch run
    refine ⟨vault, vaultPfl, percProg, vaultFeeTok, victimPfl, _, _, _, _, _, _, gap, _, _, _,
      postFee, _, s1, s2, s3, entry, rfl, prefixStack, trailing, pointers,
      by svm_frame_close, ⟨?_, ?_, ?_, ?_⟩, liquidate, feeRun, sweepBranch, finish⟩
    · simp only [*]
      exact gH
    · simp only [*]
      exact gL
    · simp only [*]
      exact gA
    · simp only [*]
      exact gP

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverPhases."
end Percolator.Verify.AbstractVaultLinkedTakeoverPhases
