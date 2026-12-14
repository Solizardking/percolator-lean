import Percolator.Verify.TypedIncClaimOp0Pres
import Percolator.Verify.TypedIncClaimOp1Pres
import Percolator.Verify.TypedIncClaimOp2Pres
import Percolator.Verify.TypedIncClaimOp3Pres
import Percolator.Verify.TypedIncClaimOp4Pres
import Percolator.Verify.TypedIncClaimOp5Pres
import Percolator.Verify.TypedIncClaimOp6Pres
import Percolator.Verify.TypedIncClaimOp7Pres
import Percolator.Verify.TypedIncClaimOp8Pres

/-!
# Compiled-Trace Master Invariant over All 9 Opcodes of `IncentivesModule.dispatch`

Proves that from pool birth (`IncPoolBirth`) across arbitrary interleaved compiled executions of
ALL 9 opcodes of `IncentivesModule.dispatch` (`0..8`), monotonic slot ticks, and Agave-isolated
non-incentives external transactions:
1. The live score sum (unclaimed + claimed) never exceeds `pool.totalScore`.
2. `pool.totalMinted` equals the exact sum of claimed floor-divided payouts (`≤ epochMintCap`).
3. Every live unclaimed checkpoint (and every pair of distinct live unclaimed checkpoints) fits
   within `pool.epochMintCap` without circular premises.
-/

namespace Percolator.Verify.TypedIncClaimTrace

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncClaimMath Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedIncClaimOp4Aux Percolator.Verify.TypedIncClaimCfgFrame
open Percolator.Verify.TypedIncClaimOp0Pres Percolator.Verify.TypedIncClaimOp1Pres
open Percolator.Verify.TypedIncClaimOp2Pres Percolator.Verify.TypedIncClaimOp3Pres
open Percolator.Verify.TypedIncClaimOp4Pres Percolator.Verify.TypedIncClaimOp5Pres
open Percolator.Verify.TypedIncClaimOp6Pres Percolator.Verify.TypedIncClaimOp7Pres
open Percolator.Verify.TypedIncClaimOp8Pres

/-- Exhaustive 9-opcode dispatch decomposition of compiled `IncentivesModule.dispatch`. -/
theorem inc_dispatch_route_cases {input : Ptr} {s sPost : SvmState}
    (hOk : IncentivesModule.dispatch input s = .ok () sPost) :
    handleInitWithGenesisTargets input s = .ok () sPost ∨
    handleInitEpochPool input s = .ok () sPost ∨
    handleSubmitReceipt input s = .ok () sPost ∨
    handleClaimEpoch input s = .ok () sPost ∨
    handleApplyGovProposal input s = .ok () sPost ∨
    handleAllocRecord input s = .ok () sPost ∨
    handleCloseReceiptCheckpoint input s = .ok () sPost ∨
    handleCloseAppliedProposal input s = .ok () sPost ∨
    handleVetoPendingActivation input s = .ok () sPost := by
  unfold IncentivesModule.dispatch at hOk
  obtain ⟨⟨n, a0, ix, pid⟩, s1, hp, h1⟩ := (bind_ok_iff ..).mp hOk
  have hs1 : s1 = s := by
    unfold Input.parseIxOnly at hp
    svm_symexec hp
    exact hpost
  rw [hs1] at h1
  obtain ⟨_, s2, hr, h2⟩ := (bind_ok_iff ..).mp h1
  have hs2 : s2 = s := by
    unfold SolanaM.require at hr
    split at hr
    · exact (SvmStep.ok.inj hr).2.symm
    · cases hr
  rw [hs2] at h2
  obtain ⟨op, s3, hl, h3⟩ := (bind_ok_iff ..).mp h2
  have hs3 : s3 = s := by
    unfold loadU8 at hl
    exact (SvmStep.ok.inj hl).2.symm
  rw [hs3] at h3
  split at h3
  · exact Or.inl h3
  split at h3
  · exact Or.inr (Or.inl h3)
  split at h3
  · exact Or.inr (Or.inr (Or.inl h3))
  split at h3
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  split at h3
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  split at h3
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))
  split at h3
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))))
  split at h3
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))))
  split at h3
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3)))))))
  unfold SolanaM.fail at h3
  cases h3

/-- Initial birth state of an incentive epoch pool immediately after `InitEpochPool`. -/
structure IncPoolBirth (cfg : IncPoolCfg) (c0 : Chain) : Prop where
  wf : cfg.WellFormed
  notSys : cfg.incProg ≠ Pubkey.zero
  notSpl : cfg.incProg ≠ splTokenProgId
  cfgLive : IncCfgLive cfg c0
  poolLive : IncPoolLive cfg c0
  uniquePool : ∀ k, isLivePoolFor cfg c0 k → k = cfg.poolKey
  totalScoreZero : (poolRecord c0 cfg.poolKey).totalScore = 0
  totalMintedZero : (poolRecord c0 cfg.poolKey).totalMinted = 0
  noLiveChks : ∀ k, ¬ isLiveChkFor cfg c0 k
  beforeClaimOpen : c0.slot.toNat < cfgClaimOpenSlot cfg c0

theorem incPoolBirth_inv {cfg : IncPoolCfg} {c0 : Chain} (hB : IncPoolBirth cfg c0) :
    IncPoolLedgerInv cfg [] [] c0 :=
  { cfgLive := hB.cfgLive,
    poolLive := hB.poolLive,
    uniquePool := hB.uniquePool,
    chks :=
      { nodup := List.nodup_nil,
        sound := fun _ h => absurd h (List.not_mem_nil),
        complete := fun k h => absurd h (hB.noLiveChks k) },
    noEarlyClaim := fun _ => rfl,
    scoreSumBound := by simp [unclaimedScoreSum],
    liveClaimedLe := by simp [liveClaimedScoreSum],
    mintedEq := by simp [hB.totalMintedZero, claimedPayoutSum] }

/-- One valid chain transition after pool birth: any compiled `IncentivesModule.dispatch`
    execution (any of opcodes `0..8`), a monotonic slot advance, or an Agave-isolated
    non-incentives external transaction that neither mutates nor fabricates `incProg`-owned state. -/
inductive IncPoolStep (cfg : IncPoolCfg) : Chain → Chain → Prop where
  | incDispatch {c : Chain} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (sPost : SvmState)
      (hBounds : AgaveTxBounds c metas sg ix)
      (hOk : IncentivesModule.dispatch ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
      IncPoolStep cfg c (commitTx c metas sg sPost)
  | slotTick {c : Chain} (newSlot : UInt64) (hMono : c.slot.toNat ≤ newSlot.toNat) :
      IncPoolStep cfg c { c with slot := newSlot }
  | externalTx {c c' : Chain}
      (hMono : c.slot.toNat ≤ c'.slot.toNat)
      (hPres : ∀ k, (c.acctOrEmpty k).owner = cfg.incProg → c'.accts k = c.accts k)
      (hNoNew : ∀ k, (c'.acctOrEmpty k).owner = cfg.incProg → (c.acctOrEmpty k).owner = cfg.incProg) :
      IncPoolStep cfg c c'

/-- Arbitrary interleaved compiled trace starting from pool birth `c0`. -/
inductive IncPoolTrace (cfg : IncPoolCfg) : Chain → Chain → Prop where
  | refl (c : Chain) : IncPoolTrace cfg c c
  | step {c0 c1 c2 : Chain} : IncPoolTrace cfg c0 c1 → IncPoolStep cfg c1 c2 → IncPoolTrace cfg c0 c2

/-- Single-step preservation across all 9 opcodes of compiled `IncentivesModule.dispatch`. -/
theorem inc_dispatch_preserves_inv {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hNotSys : cfg.incProg ≠ Pubkey.zero) (hNotSpl : cfg.incProg ≠ splTokenProgId)
    (hB : AgaveTxBounds c metas sg ix) (inv : IncPoolLedgerInv cfg keys cs c)
    (hOk : IncentivesModule.dispatch ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    ∃ keys' cs', IncPoolLedgerInv cfg keys' cs' (commitTx c metas sg sPost) := by
  rcases inc_dispatch_route_cases hOk with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact ⟨keys, cs, op0_initWithGenesis_preserves_inv hB inv h0⟩
  · exact ⟨keys, cs, op1_initEpochPool_preserves_inv hWf hB inv h1⟩
  · exact op2_submitReceipt_preserves_inv hB inv h2
  · obtain ⟨cs', hInv'⟩ := op3_claimEpoch_preserves_inv hB hNotSpl inv h3
    exact ⟨keys, cs', hInv'⟩
  · exact ⟨keys, cs, op4_applyGov_preserves_inv hB inv h4⟩
  · exact ⟨keys, cs, op5_allocRecord_preserves_inv hB hNotSys inv h5⟩
  · obtain ⟨keys', hInv'⟩ := op6_closeCheckpoint_preserves_inv hB inv h6
    exact ⟨keys', cs, hInv'⟩
  · exact ⟨keys, cs, op7_closeApplied_preserves_inv hB inv h7⟩
  · exact ⟨keys, cs, op8_vetoPending_preserves_inv hB inv h8⟩

theorem inc_pool_step_preserves_inv {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c c' : Chain} (hWf : cfg.WellFormed) (hNotSys : cfg.incProg ≠ Pubkey.zero)
    (hNotSpl : cfg.incProg ≠ splTokenProgId) (inv : IncPoolLedgerInv cfg keys cs c)
    (hStep : IncPoolStep cfg c c') :
    ∃ keys' cs', IncPoolLedgerInv cfg keys' cs' c' := by
  cases hStep with
  | incDispatch metas sg ix sPost hB hOk =>
    exact inc_dispatch_preserves_inv hWf hNotSys hNotSpl hB inv hOk
  | slotTick newSlot hMono =>
    exact ⟨keys, cs, inv_of_unchanged_incProg inv hMono
      (cfgLive_of_same inv.cfgLive id rfl rfl) ⟨inv.poolLive.exists_, rfl, rfl⟩
      (fun _ h => h) (fun _ => Iff.rfl) (fun _ _ => rfl)⟩
  | externalTx hMono hPres hNoNew =>
    have hSame : ∀ k, (c.acctOrEmpty k).owner = cfg.incProg →
        ((c.accts k).isSome = true → (c'.accts k).isSome = true) ∧
        (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
        (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hOwn => by
      have hEq := hPres k hOwn
      refine ⟨fun h => hEq ▸ h, ?_, ?_⟩
      all_goals simp [Chain.acctOrEmpty, hEq]
    have hCfgS := hSame cfg.cfgKey inv.cfgLive.ownerProg
    have hPoolS := hSame cfg.poolKey inv.poolLive.ownerProg
    refine ⟨keys, cs, inv_of_unchanged_incProg inv hMono
      (cfgLive_of_same inv.cfgLive hCfgS.1 hCfgS.2.1 hCfgS.2.2)
      ⟨hPoolS.1 inv.poolLive.exists_, hPoolS.2.1, hPoolS.2.2⟩
      (fun k hLk => ?_) (fun k => ⟨fun hLk => ?_, fun hLk => ?_⟩) (fun k hk => ?_)⟩
    · have ⟨a, ha, hOwnA, _⟩ := hLk.1
      have hOwn' : (c'.acctOrEmpty k).owner = cfg.incProg := by simpa [Chain.acctOrEmpty, ha] using hOwnA
      have hS := hSame k (hNoNew k hOwn')
      exact (isLivePoolFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hLk
    · have ⟨a, ha, hOwnA, _⟩ := hLk
      have hOwn' : (c'.acctOrEmpty k).owner = cfg.incProg := by simpa [Chain.acctOrEmpty, ha] using hOwnA
      have hS := hSame k (hNoNew k hOwn')
      exact (isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hLk
    · have ⟨a, ha, hOwnA, _⟩ := hLk
      have hS := hSame k (by simpa [Chain.acctOrEmpty, ha] using hOwnA)
      exact (isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2).mpr hLk
    · obtain ⟨a, ha, hOwnA, -⟩ := inv.chks.sound k hk
      exact (hSame k (by simpa [Chain.acctOrEmpty, ha] using hOwnA)).2.2

/-- **Master Compiled-Trace Invariant**: every chain reachable from pool birth `c0` across
    arbitrary interleaved compiled `IncentivesModule.dispatch` executions (`0..8`), monotonic slot
    ticks, and Agave-isolated external transactions satisfies `IncPoolLedgerInv`. -/
theorem inc_pool_trace_inv {cfg : IncPoolCfg} {c0 c : Chain}
    (hBirth : IncPoolBirth cfg c0) (hTrace : IncPoolTrace cfg c0 c) :
    ∃ keys cs, IncPoolLedgerInv cfg keys cs c := by
  induction hTrace with
  | refl => exact ⟨[], [], incPoolBirth_inv hBirth⟩
  | step _ hStep ih =>
    obtain ⟨keys, cs, inv⟩ := ih
    exact inc_pool_step_preserves_inv hBirth.wf hBirth.notSys hBirth.notSpl inv hStep

/-- **Deliverable 1a (Score-Sum Invariant)**: in any reachable state from pool birth, the sum of
    scores over all live bound checkpoints (unclaimed + claimed) is `≤ pool.totalScore`. -/
theorem inc_pool_trace_score_sum_bound {cfg : IncPoolCfg} {c0 c : Chain}
    (hBirth : IncPoolBirth cfg c0) (hTrace : IncPoolTrace cfg c0 c) :
    ∃ (keys : List Pubkey) (cs : List Nat), ChkEnumeration cfg keys c ∧
      unclaimedScoreSum c keys + cs.sum ≤ (poolRecord c cfg.poolKey).totalScore.toNat ∧
      liveScoreSum c keys ≤ (poolRecord c cfg.poolKey).totalScore.toNat := by
  obtain ⟨keys, cs, inv⟩ := inc_pool_trace_inv hBirth hTrace
  exact ⟨keys, cs, inv.chks, inv.scoreSumBound, inv.liveScoreSum_le_totalScore⟩

/-- **Deliverable 1b (Minted-Sum Invariant)**: in any reachable state from pool birth,
    `pool.totalMinted` equals the exact sum of claimed payouts and never exceeds `epochMintCap`. -/
theorem inc_pool_trace_minted_eq_sum {cfg : IncPoolCfg} {c0 c : Chain}
    (hBirth : IncPoolBirth cfg c0) (hTrace : IncPoolTrace cfg c0 c) :
    ∃ keys cs, IncPoolLedgerInv cfg keys cs c ∧
      (poolRecord c cfg.poolKey).totalMinted.toNat =
        claimedPayoutSum (poolRecord c cfg.poolKey).epochMintCap.toNat
          (poolRecord c cfg.poolKey).totalScore.toNat cs ∧
      (poolRecord c cfg.poolKey).totalMinted.toNat ≤ (poolRecord c cfg.poolKey).epochMintCap.toNat := by
  obtain ⟨keys, cs, inv⟩ := inc_pool_trace_inv hBirth hTrace
  exact ⟨keys, cs, inv, inv.mintedEq, inv.totalMinted_le_cap⟩

/-- **Deliverable 1c (Non-Circular Cap Headroom)**: for ANY live unclaimed checkpoint `k` in ANY
    reachable state from pool birth, `score ≤ totalScore` and
    `totalMinted + score * cap / totalScore ≤ cap` — derived purely from the trace invariant. -/
theorem inc_pool_trace_unclaimed_fits_cap {cfg : IncPoolCfg} {c0 c : Chain} {k : Pubkey}
    (hBirth : IncPoolBirth cfg c0) (hTrace : IncPoolTrace cfg c0 c)
    (hLive : isLiveChkFor cfg c k) (hUncl : (chkRecord c k).hasClaimed = 0) :
    let score := (chkRecord c k).epochScore.toNat
    let cap := (poolRecord c cfg.poolKey).epochMintCap.toNat
    let tot := (poolRecord c cfg.poolKey).totalScore.toNat
    score ≤ tot ∧ (poolRecord c cfg.poolKey).totalMinted.toNat + score * cap / tot ≤ cap := by
  obtain ⟨keys, cs, inv⟩ := inc_pool_trace_inv hBirth hTrace
  exact inv.unclaimed_fits_cap hLive hUncl

/-- **Derived Two-LP Cap Headroom**: for ANY two distinct live unclaimed checkpoints `chkA ≠ chkB`
    in ANY reachable state from pool birth, `scoreA + scoreB ≤ totalScore` and
    `totalMinted + payoutA + payoutB ≤ cap`. -/
theorem inc_pool_trace_two_unclaimed_fit_cap {cfg : IncPoolCfg} {c0 c : Chain} {chkA chkB : Pubkey}
    (hBirth : IncPoolBirth cfg c0) (hTrace : IncPoolTrace cfg c0 c) (hNe : chkA ≠ chkB)
    (hLA : isLiveChkFor cfg c chkA) (hLB : isLiveChkFor cfg c chkB)
    (hUA : (chkRecord c chkA).hasClaimed = 0) (hUB : (chkRecord c chkB).hasClaimed = 0) :
    let sA := (chkRecord c chkA).epochScore.toNat
    let sB := (chkRecord c chkB).epochScore.toNat
    let cap := (poolRecord c cfg.poolKey).epochMintCap.toNat
    let tot := (poolRecord c cfg.poolKey).totalScore.toNat
    sA + sB ≤ tot ∧
    (poolRecord c cfg.poolKey).totalMinted.toNat + sA * cap / tot + sB * cap / tot ≤ cap := by
  obtain ⟨keys, cs, inv⟩ := inc_pool_trace_inv hBirth hTrace
  exact inv.two_unclaimed_fit_cap hNe hLA hLB hUA hUB

end Percolator.Verify.TypedIncClaimTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimTrace."
