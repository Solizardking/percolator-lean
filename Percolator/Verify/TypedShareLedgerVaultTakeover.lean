import Percolator.Verify.TypedShareLedgerVaultOps

/-!
Composition support for the vault takeover's two direct CPIs and counter update.

The original-slot capacity and protected-byte results below compose actual successful
CPI specifications. The compiled dispatch composition remains explicitly conditional
on the successful takeover handler-to-commit refinement.
-/

namespace Percolator.Verify.TypedShareLedgerVaultTakeover

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps

/-- The syscall facts needed to reuse one immutable transaction layout. -/
structure OriginalSlotCall {ι : Type} (L : OriginalSlotLayout ι)
    (call : CpiCallArgs) (s t : SvmState) : Prop where
  ok : CpiInvokeAuto.SignedCpiCallSpec call s t
  direct : cpiModeOf s (call.inv s) = .direct
  bounded : CpiTxReallocBounded L s.cpiHandler
  binding : ∀ info ∈ (call.inv s).infos, ∃ i, L.Binds info i

/-- Both successful CPIs and the final counter update retain entry-slot capacities. -/
theorem takeover_two_cpis_counter_capacity {ι : Type} {L : OriginalSlotLayout ι}
    {first second : CpiCallArgs} {s0 s1 s2 s3 t : SvmState} (vault : ι)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False))
    (counter : MemStackOr s3 t (inSpan (L.dataPtr vault + PvOff.totalTakeoverFees) 16))
    (before : L.Capacity s0) : L.Capacity t := by
  have capacity := originalSlot_two_cpis_preserve_capacity call1.ok call2.ok
    call1.direct call2.direct call1.bounded call2.bounded call1.binding call2.binding scratch before
  exact originalSlot_capacity_of_takeover_counter_frame vault counter capacity

/-- The branch without a fee sweep also retains entry-slot capacities. -/
theorem takeover_one_cpi_counter_capacity {ι : Type} {L : OriginalSlotLayout ι}
    {call : CpiCallArgs} {s u t : SvmState} (vault : ι)
    (step : OriginalSlotCall L call s u)
    (counter : MemStackOr u t (inSpan (L.dataPtr vault + PvOff.totalTakeoverFees) 16))
    (before : L.Capacity s) : L.Capacity t := by
  have capacity := (originalSlot_cpi_preserves step.ok step.direct step.bounded step.binding before).1
  exact originalSlot_capacity_of_takeover_counter_frame vault counter capacity

/-- A stack-only interval preserves every byte in an original account window. -/
theorem originalSlot_stack_bytes {ι : Type} {L : OriginalSlotLayout ι} {s t : SvmState}
    (frame : MemStackOr s t (fun _ => False)) (i : ι) :
    ∀ x, L.inWindow i x → t.mem x = s.mem x := by
  intro x inside
  apply frame x
  intro hit
  rcases hit with low | impossible
  · have above := L.above i
    exact Nat.not_lt_of_ge (Nat.le_trans above inside.1) low
  · exact impossible

/-- An original slot absent from both writable info sets survives both calls unchanged. -/
theorem takeover_two_cpis_readonly_frame {ι : Type} {L : OriginalSlotLayout ι}
    {first second : CpiCallArgs} {s0 s1 s2 s3 : SvmState} (i : ι)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (before : L.Capacity s0)
    (readonly1 : ∀ info ∈ (first.inv s0).infos, L.Binds info i →
      cpiMetaAllowsWrite s0.mem (first.inv s0) info ≠ true)
    (readonly2 : ∀ info ∈ (second.inv s2).infos, L.Binds info i →
      cpiMetaAllowsWrite s2.mem (second.inv s2) info ≠ true) :
    ∀ x, L.inWindow i x → s3.mem x = s0.mem x := by
  have cap1 := (originalSlot_cpi_preserves call1.ok call1.direct call1.bounded call1.binding before).1
  have cap2 := originalSlot_capacity_of_stack_frame scratch cap1
  have frame1 := originalSlot_cpi_readonly_frame call1.ok call1.direct call1.bounded
    call1.binding before readonly1
  have frame2 := originalSlot_cpi_readonly_frame call2.ok call2.direct call2.bounded
    call2.binding cap2 readonly2
  intro x inside
  exact (frame2 x inside).trans ((originalSlot_stack_bytes scratch i x inside).trans (frame1 x inside))

/-- Owner bytes lie in their original window and outside its lamports cell. -/
theorem originalSlot_owner_region {ι : Type} (L : OriginalSlotLayout ι) (i : ι)
    {x : Ptr} (hit : inSpan (L.ownerPtr i) 32 x) :
    L.inWindow i x ∧ ¬ inSpan (L.lamportsPtr i) 8 x := by
  have owner := L.ownerPtr_toNat i
  have lamports := L.lamportsPtr_toNat i
  unfold inSpan at hit
  rw [owner] at hit
  constructor
  · unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
    change _ ≤ _ ∧ _ < _ + (32 : Nat) at hit
    omega
  · intro lamport
    unfold inSpan at lamport
    rw [lamports] at lamport
    change _ ≤ _ ∧ _ < _ + (32 : Nat) at hit
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at lamport
    omega

/-- One external CPI preserves the owner of a caller-owned original slot. -/
theorem originalSlot_cpi_owned_owner {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState} (i : ι)
    (env : CpiAgaveStrict progId s.cpiHandler) (step : OriginalSlotCall L call s t)
    (before : L.Capacity s) (owner : readPubkey s (L.ownerPtr i) = progId) :
    readPubkey t (L.ownerPtr i) = progId := by
  have frame := originalSlot_cpi_owned_frame env step.ok step.direct step.bounded step.binding before owner
  have same : readPubkey t (L.ownerPtr i) = readPubkey s (L.ownerPtr i) := by
    apply readPubkey_eq_of_memEqRange (by
      rw [L.ownerPtr_toNat]
      have := L.fits i
      omega)
    intro x hit
    have region := originalSlot_owner_region L i hit
    exact frame x region.1 region.2
  exact same.trans owner

/-- Caller-owned bytes survive both calls, except for independently creditable lamports. -/
theorem takeover_two_cpis_owned_frame {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {first second : CpiCallArgs} {s0 s1 s2 s3 : SvmState} (i : ι)
    (env1 : CpiAgaveStrict progId s0.cpiHandler) (env2 : CpiAgaveStrict progId s2.cpiHandler)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (before : L.Capacity s0)
    (owner : readPubkey s0 (L.ownerPtr i) = progId) :
    ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → s3.mem x = s0.mem x := by
  have cap1 := (originalSlot_cpi_preserves call1.ok call1.direct call1.bounded call1.binding before).1
  have cap2 := originalSlot_capacity_of_stack_frame scratch cap1
  have owner1 := originalSlot_cpi_owned_owner i env1 call1 before owner
  have owner2 : readPubkey s2 (L.ownerPtr i) = progId := by
    have same : readPubkey s2 (L.ownerPtr i) = readPubkey s1 (L.ownerPtr i) := by
      apply readPubkey_eq_of_memEqRange (by
        rw [L.ownerPtr_toNat]
        have := L.fits i
        omega)
      intro x hit
      exact originalSlot_stack_bytes scratch i x (originalSlot_owner_region L i hit).1
    exact same.trans owner1
  have frame1 := originalSlot_cpi_owned_frame env1 call1.ok call1.direct call1.bounded
    call1.binding before owner
  have frame2 := originalSlot_cpi_owned_frame env2 call2.ok call2.direct call2.bounded
    call2.binding cap2 owner2
  intro x inside noLamports
  exact (frame2 x inside noLamports).trans
    ((originalSlot_stack_bytes scratch i x inside).trans (frame1 x inside noLamports))

/-- A single external call preserves caller-owned bytes outside the lamports cell. -/
theorem takeover_one_cpi_owned_frame {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState} (i : ι)
    (env : CpiAgaveStrict progId s.cpiHandler) (step : OriginalSlotCall L call s t)
    (before : L.Capacity s) (owner : readPubkey s (L.ownerPtr i) = progId) :
    ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → t.mem x = s.mem x := by
  exact originalSlot_cpi_owned_frame env step.ok step.direct step.bounded step.binding before owner

/-- Counter writes preserve every share-ledger field read from the vault data span. -/
theorem takeover_counter_ledger_reads {ι : Type} {L : OriginalSlotLayout ι}
    {s t : SvmState} (i : ι) (span : SpanValid (L.dataPtr i) PvOff.size)
    (counter : MemStackOr s t (inSpan (L.dataPtr i + PvOff.totalTakeoverFees) 16)) :
    t.readU32 (L.dataPtr i + PvOff.magic) = s.readU32 (L.dataPtr i + PvOff.magic) ∧
    t.readU64 (L.dataPtr i + PvOff.totalShares) = s.readU64 (L.dataPtr i + PvOff.totalShares) ∧
    t.readU64 (L.dataPtr i + PvOff.withdrawDelaySlots) =
      s.readU64 (L.dataPtr i + PvOff.withdrawDelaySlots) ∧
    t.readU64 (L.dataPtr i + PvOff.totalPendingShares) =
      s.readU64 (L.dataPtr i + PvOff.totalPendingShares) := by
  exact vault_takeover_counter_reads span counter

private theorem takeover_scale_pure (a b : UInt64) : PureM (OracleAdapter.scaleU64ToE6 a b) := by
  unfold OracleAdapter.scaleU64ToE6
  exact SvmPeel.PureOp.pureM

private theorem takeover_scale_ceil_pure (a b : UInt64) :
    PureM (OracleAdapter.scaleU64ToE6Ceil a b) := by
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6 a b) :=
    fun a b => ⟨takeover_scale_pure a b⟩
  unfold OracleAdapter.scaleU64ToE6Ceil
  exact SvmPeel.PureOp.pureM

private theorem takeover_div_pure (a b c : UInt64) : PureM (OracleAdapter.divU128By64 a b c) := by
  unfold OracleAdapter.divU128By64
  exact SvmPeel.PureOp.pureM

private theorem takeover_div_ceil_pure (a b c : UInt64) : PureM (OracleAdapter.divU128By64Ceil a b c) := by
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64 a b c) :=
    fun a b c => ⟨takeover_div_pure a b c⟩
  unfold OracleAdapter.divU128By64Ceil
  exact SvmPeel.PureOp.pureM

private theorem takeover_scale128_pure (a b c : UInt64) : PureM (OracleAdapter.scaleU128ToE6 a b c) := by
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6 a b) :=
    fun a b => ⟨takeover_scale_pure a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64 a b c) :=
    fun a b c => ⟨takeover_div_pure a b c⟩
  unfold OracleAdapter.scaleU128ToE6
  exact SvmPeel.PureOp.pureM

private theorem takeover_parse_feed_pure (feed : AccountView) (a b c : Ptr) (ft : UInt8)
    (p q : Bool) (m cs ct : UInt64) :
    PureM (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) := by
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6 a b) :=
    fun a b => ⟨takeover_scale_pure a b⟩
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6Ceil a b) :=
    fun a b => ⟨takeover_scale_ceil_pure a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64 a b c) :=
    fun a b c => ⟨takeover_div_pure a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64Ceil a b c) :=
    fun a b c => ⟨takeover_div_ceil_pure a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.scaleU128ToE6 a b c) :=
    fun a b c => ⟨takeover_scale128_pure a b c⟩
  unfold OracleAdapter.parseOracleFeed
  dsimp only
  repeat'
    first
    | exact SvmPeel.PureOp.pureM
    | refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_
    | refine PureM.ite _ (fun _ => ?_) fun _ => ?_

/-- The live-spot prefix preserves runtime CPI configuration. -/
theorem takeover_spot_config_core {ammData mData : Ptr} {feed : AccountView} {mid gap : UInt64}
    {s t : SvmState} (_room : 128 ≤ s.stackSp.toNat) (_hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvTakeoverSpotGap ammData mData feed mid s = .ok gap t) :
    t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  haveI : ∀ d mid i n, SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid i n) :=
    fun d mid i n => ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d mid i n⟩
  haveI : ∀ feed a b c ft p q m cs ct,
      SvmPeel.PureOp (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) :=
    fun feed a b c ft p q m cs ct => ⟨takeover_parse_feed_pure feed a b c ft p q m cs ct⟩
  let Cfg {α : Type} (m : SolanaM α) : Prop :=
    ∀ s a t, m s = .ok a t → t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs
  have cPure {α : Type} {m : SolanaM α} (h : PureM m) : Cfg m := fun s a t r => by
    rw [h s a t r]
    exact ⟨rfl, rfl⟩
  have cBind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
      (h1 : Cfg m) (h2 : ∀ a, Cfg (f a)) : Cfg (m >>= f) := fun s b t r => by
    obtain ⟨a, u, r1, r2⟩ := (bind_ok_iff ..).mp r
    exact ⟨(h2 a u b t r2).1.trans (h1 s a u r1).1, (h2 a u b t r2).2.trans (h1 s a u r1).2⟩
  have cIte {α : Type} (p : Prop) [Decidable p] {m n : SolanaM α}
      (h1 : p → Cfg m) (h2 : ¬ p → Cfg n) : Cfg (if p then m else n) := by
    split
    · exact h1 ‹p›
    · exact h2 ‹¬ p›
  have cAlloc (sz : Ptr) : Cfg (stackAlloc sz) := fun _ _ _ r => by
    cases r
    exact ⟨rfl, rfl⟩
  have cClock (p : Ptr) : Cfg (sysGetClock p) := fun _ _ _ r => by
    unfold sysGetClock at r
    split at r
    · cases r
      exact ⟨rfl, rfl⟩
    · split at r
      · cases r
      · cases r
        exact ⟨rfl, rfl⟩
  have cMulDiv (a b d : UInt64) : Cfg (Math.mulDiv64 a b d) := fun s q t r => by
    rcases MathSpecs.mulDiv64_state_eq a b d q s t r with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have cMulDivCeil (a b d : UInt64) : Cfg (Math.mulDiv64Ceil a b d) := by
    unfold Math.mulDiv64Ceil
    repeat'
      first
      | exact cPure SvmPeel.PureOp.pureM
      | exact cMulDiv _ _ _
      | refine cBind ?_ (fun _ => ?_)
      | refine cIte _ (fun _ => ?_) (fun _ => ?_)
  have cfg : Cfg (pvTakeoverSpotGap ammData mData feed mid) := by
    unfold pvTakeoverSpotGap OracleAdapter.getClockSlotAndTs
    repeat'
      first
      | exact cPure SvmPeel.PureOp.pureM
      | exact cAlloc _
      | exact cClock _
      | exact cMulDiv _ _ _
      | exact cMulDivCeil _ _ _
      | refine cBind ?_ (fun _ => ?_)
      | refine cIte _ (fun _ => ?_) (fun _ => ?_)
  exact cfg s gap t run

/-- The live-spot prefix consumes stack scratch and leaves all account memory unchanged. -/
theorem takeover_spot_stack {ammData mData : Ptr} {feed : AccountView} {mid gap : UInt64}
    {s t : SvmState} (room : 128 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvTakeoverSpotGap ammData mData feed mid s = .ok gap t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 128 := by
  haveI : ∀ d mid i n, SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid i n) :=
    fun d mid i n => ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d mid i n⟩
  haveI : ∀ feed a b c ft p q m cs ct,
      SvmPeel.PureOp (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) :=
    fun feed a b c ft p q m cs ct => ⟨takeover_parse_feed_pure feed a b c ft p q m cs ct⟩
  unfold pvTakeoverSpotGap at run
  svm_symexec +split run using [OracleAdapter.getClockSlotAndTs]
  all_goals
    refine ⟨?_, hstack.mono (by decide)⟩
    svm_frame_close

/-- A successful handler reaches liquidation after an account-memory-preserving prefix. -/
theorem takeover_handler_liquidate_prefix {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) :
    ∃ (perc : AccountView) (accs qty vk : Ptr) (bump : UInt8)
      (trail : AccountView) (count : UInt64) (u v : SvmState),
      MemStackOr s u (fun _ => False) ∧
      cpiTakeoverLiquidateSigned perc accs qty vk bump trail count u = .ok () v := by
  haveI : ∀ d mid i, SvmPeel.PureOp (pvLegRawByMid d mid i) :=
    fun d mid i => ⟨Percolator.Verify.TypedVaultAmmRewards.pure_pvLegRawByMid d mid i⟩
  unfold handleVaultTakeoverLiquidate at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, pvPubkeyIsZero]
  obtain ⟨gap, g, gapRun, run⟩ := (bind_ok_iff ..).mp run
  have gapEffects := takeover_spot_stack (by omega) hi gapRun
  have gapFrame := gapEffects.1
  have gapStack := gapEffects.2
  svm_symexec +split run
  all_goals
    obtain ⟨_, v, first, _⟩ := (bind_ok_iff ..).mp run
    refine ⟨_, _, _, _, _, _, _, _, v, ?_, first⟩
    svm_frame_close

/-- The liquidation helper reaches its signed syscall, including the trailing-account branch. -/
theorem takeover_liquidate_signed_call {perc : AccountView} {accs : Ptr} {qty : UInt64}
    {vk : Ptr} {bump : UInt8} {trail : AccountView} {count : UInt64} {s t : SvmState}
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    ∃ (buf seed : Ptr) (u : SvmState),
      CpiInvokeAuto.SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, seed, 1⟩ u t := by
  unfold cpiTakeoverLiquidateSigned at run
  iterate 10
    obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    try dsimp only at run
  obtain ⟨buf, u, _, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  iterate 21
    obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    try dsimp only at run
  split at run
  · obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨seed, u, _, tail⟩ := (bind_ok_iff ..).mp run
    exact ⟨buf, seed, u, CpiInvokeAuto.signedCall_of_checked tail⟩
  · obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨seed, u, _, tail⟩ := (bind_ok_iff ..).mp run
    exact ⟨buf, seed, u, CpiInvokeAuto.signedCall_of_checked tail⟩

/-- A successful fee sweep reaches an actual signed syscall with a zero return code. -/
theorem takeover_deposit_signed_call {perc : AccountView} {accs : Ptr} {amount : UInt64}
    {vk : Ptr} {bump : UInt8} {s t : SvmState}
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) :
    ∃ (buf seed : Ptr) (u : SvmState),
      CpiInvokeAuto.SignedCpiCallSpec ⟨buf, buf + 280, 7, seed, 1⟩ u t := by
  rw [Percolator.Verify.TypedVaultWithdrawCpi.body_shape] at run
  unfold Percolator.Verify.TypedVaultWithdrawCpi.vtTail at run
  obtain ⟨buf, u, _, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  iterate 17
    obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    try dsimp only at run
  obtain ⟨seed, u, _, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨buf, seed, u, CpiInvokeAuto.signedCall_of_checked tail⟩

/-- The successful handler suffix writes only the two adjacent takeover counters. -/
theorem takeover_finish_frame {vault : AccountView} {fData : Ptr} {preFee postFee : UInt64}
    {s t : SvmState} (_span : SpanValid (AccountView.dataPtr vault) PvOff.size)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (do
      if (← AccountView.isWritable vault) then
        let gained := if postFee > preFee then postFee - preFee else 0
        storeU64 (AccountView.dataPtr vault) PvOff.totalTakeoverCount
          (PercolatorVault.satAdd64 (← loadU64 (AccountView.dataPtr vault) PvOff.totalTakeoverCount) 1)
        storeU64 (AccountView.dataPtr vault) PvOff.totalTakeoverFees
          (PercolatorVault.satAdd64 (← loadU64 (AccountView.dataPtr vault) PvOff.totalTakeoverFees) gained)
      let postCap ← loadU64 fData PflOff.capital
      let postLock ← loadU64 fData PflOff.totalLockedMm
      let postIm ← loadU64 fData PflOff.totalIm
      let postEq ← checkedAdd64 postCap postLock
      SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s = .ok () t) :
    MemStackOr s t (inSpan (AccountView.dataPtr vault + PvOff.totalTakeoverFees) 16) := by
  svm_symexec +split run
  all_goals svm_frame_close

/-- Decoded infos retain their caller slot pointers even when current data lengths change. -/
theorem originalSlot_expected_infos_bind {ι : Type} {L : OriginalSlotLayout ι}
    {s : SvmState} {p : Ptr} {views : List AccountView}
    (room : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i) :
    ∀ info ∈ expectedCpiInfosList s p views, ∃ i, L.Binds info i := by
  induction views generalizing p with
  | nil => simp [expectedCpiInfosList]
  | cons a rest ih =>
    intro info member
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    simp only [List.length_cons, Nat.mul_succ] at room
    rcases List.mem_cons.mp member with head | tail
    · subst info
      obtain ⟨i, rfl⟩ := slots a List.mem_cons_self
      refine ⟨i, rfl, rfl, rfl, rfl, ?_⟩
      change (p + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
      rw [u64_add_toNat_noWrap (by
        change p.toNat + 16 < 2 ^ 64
        omega)]
      change p.toNat + 16 + 8 ≤ STACK_MEM_HI.toNat
      omega
    · have addr : (p + 56).toNat = p.toNat + 56 :=
        u64_add_ofNat_toNat_noWrap (k := 56) (by omega)
      apply ih (p := p + 56) (by omega) (fun b hb => slots b (List.mem_cons_of_mem a hb)) info tail

/-- A concrete marshaling specification supplies all original-slot bindings. -/
theorem originalSlot_wire_bind {ι : Type} {L : OriginalSlotLayout ι}
    {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i) :
    ∀ info ∈ (call.inv u).infos, ∃ i, L.Binds info i := by
  rw [wire.infos]
  exact originalSlot_expected_infos_bind wire.infosEnd slots

/-- Marshaling and signed invocation preserve the original capacity without reparsing slots. -/
theorem originalSlot_wire_capacity {ι : Type} {L : OriginalSlotLayout ι}
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call u t)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (bounded : CpiTxReallocBounded L u.cpiHandler)
    (before : L.Capacity s) : L.Capacity t := by
  have prep : MemStackOr s u (fun _ => False) := by
    intro x outside
    apply wire.above x
    have above : STACK_MEM_HI.toNat ≤ x.toNat := by
      exact Nat.le_of_not_gt (fun low => outside (Or.inl low))
    omega
  exact (originalSlot_cpi_preserves ok direct bounded (originalSlot_wire_bind wire slots)
    (originalSlot_capacity_of_stack_frame prep before)).1

theorem takeover_deposit_tail_payload_wire_core
    {perc dex pfl auth fee mint dv tok : AccountView} {amount : UInt64} {vk : Ptr} {bump : UInt8}
    {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [dex, pfl, auth, fee, mint, dv, tok], AccWindow a)
    (run : Percolator.Verify.TypedVaultWithdrawCpi.vtTail
      perc dex pfl auth fee mint dv tok IxOp.depositCollateral amount vk bump s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        [(dex, 1, 0), (pfl, 1, 0), (auth, 0, 1), (fee, 1, 0),
          (mint, 0, 0), (dv, 1, 0), (tok, 0, 0)] [dex, pfl, auth, fee, mint, dv, tok] ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1120) = IxOp.depositCollateral ∧
      buf.toNat + 1208 = s.stackSp.toNat := by
  unfold Percolator.Verify.TypedVaultWithdrawCpi.vtTail at run
  obtain ⟨buf, s₁, alloc, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₂, opRun, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₃, amtRun, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₄, hwriteMeta, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₅, hwriteMeta_1, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₆, hwriteMeta_2, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₇, hwriteMeta_3, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₈, hwriteMeta_4, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₉, hwriteMeta_5, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₀, hwriteMeta_6, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₁, hwriteAccountInfo, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₂, hwriteAccountInfo_1, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₃, hwriteAccountInfo_2, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₄, hwriteAccountInfo_3, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₅, hwriteAccountInfo_4, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₆, hwriteAccountInfo_5, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₇, hwriteAccountInfo_6, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₁₈, hwriteInstruction, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨seed, u, seeds, tail⟩ := (bind_ok_iff ..).mp run
  have allocSpec := SplTokenSpecs.stackAlloc_ok (by decide) (by
    change 1208 ≤ s.stackSp.toNat
    omega) alloc
  have hbuf := allocSpec.1
  have bg : CpiScratchBudget s 1208 buf := by
    refine ⟨⟨?_, hi⟩, ?_, hbuf⟩
    · change 1208 ≤ s.stackSp.toNat
      omega
    · exact UInt64.lt_iff_toNat_lt.mpr (by
        change 1208 < s.stackSp.toNat
        omega)
  let L := Percolator.Verify.TypedVaultWithdrawCpi.vtLayout buf dex pfl auth fee mint dv tok
  have fit : L.Fits buf s.stackSp := Percolator.Verify.TypedVaultWithdrawCpi.vt_fits bg ..
  have start : CpiScratchFrame buf s.stackSp s s₁ := by
    rw [allocSpec.2.2]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have bn : buf.toNat + 1208 = s.stackSp.toNat := by
    have := bg.bNat
    change buf.toNat = s.stackSp.toNat - 1208 at this
    omega
  have sc2 := start.step_storeU8 (by
    rw [u64_add_0, bg.off_toNat (k := 1120) (by decide)]
    constructor
    · omega
    · change buf.toNat + 1120 + 1 ≤ s.stackSp.toNat
      omega) opRun
  have sc3 := sc2.step_storeU64 (by
    rw [u64_add_assoc, show (1120 : UInt64) + 1 = 1121 from rfl,
      bg.off_toNat (k := 1121) (by decide)]
    constructor
    · omega
    · change buf.toNat + 1121 + 8 ≤ s.stackSp.toNat
      omega) amtRun
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteMeta_1 hwriteMeta_2 hwriteMeta_3 hwriteMeta_4
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteMeta_5 hwriteMeta_6 hwriteAccountInfo_1
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteAccountInfo_2 hwriteAccountInfo_3
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteAccountInfo_4 hwriteAccountInfo_5 hwriteAccountInfo_6
  have metas : writeMetasList (buf + 40) L.entries s₃ = .ok () s₁₀ := by
    simp only [L, Percolator.Verify.TypedVaultWithdrawCpi.vtLayout,
      Percolator.Verify.TypedVaultWithdrawCpi.vtEntries, writeMetasList,
      u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
    exact ⟨(), s₄, hwriteMeta, (), s₅, hwriteMeta_1, (), s₆, hwriteMeta_2,
      (), s₇, hwriteMeta_3, (), s₈, hwriteMeta_4, (), s₉, hwriteMeta_5,
      (), s₁₀, hwriteMeta_6, True.intro, rfl⟩
  have infos : writeInfosList (buf + 280) L.views s₁₀ = .ok () s₁₇ := by
    simp only [L, Percolator.Verify.TypedVaultWithdrawCpi.vtLayout,
      writeInfosList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
    exact ⟨(), s₁₁, hwriteAccountInfo, (), s₁₂, hwriteAccountInfo_1, (), s₁₃, hwriteAccountInfo_2,
      (), s₁₄, hwriteAccountInfo_3, (), s₁₅, hwriteAccountInfo_4, (), s₁₆, hwriteAccountInfo_5,
      (), s₁₇, hwriteAccountInfo_6, True.intro, rfl⟩
  obtain ⟨wire, _, sc18, outside18⟩ := bg.marshal_metasFirst_within (L := L) (wAll := 1120)
    (kM := 40) (kI := 280) perc ⟨buf + 1120, 9⟩ fit sc3 windows rfl rfl rfl rfl rfl
    (by decide) (by decide) (by exact (by decide : 40 + 16 * 7 ≤ 1120))
    (by exact (by decide : 280 + 56 * 7 ≤ 1120)) metas infos hwriteInstruction
  have sb : (buf + 1136).toNat = buf.toNat + 1136 := bg.off_toNat (by decide)
  obtain ⟨ret, spEq, handlerEq, callerEq, allocEq, slotEq, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 1136) TAG_PV_AUTH vk bump s₁₈ u seed
      (by rw [sb]
          have := s.stackSp.toNat_lt
          omega) seeds
  subst seed
  have traceEq : u.cpiTrace = s₁₈.cpiTrace := by
    cases seeds
    rfl
  have privEq : u.callerSlotPrivileges = s₁₈.callerSlotPrivileges := by
    cases seeds
    rfl
  have scU : CpiScratchFrame buf s.stackSp s u :=
    sc18.stepSpan (p := buf + 1136) (w := 72) (by
      rw [sb]
      omega)
      spEq handlerEq callerEq allocEq slotEq traceEq privEq outside
  have safe {p : Ptr} {w : Nat} (endBound : p.toNat + w ≤ (buf + 1136).toNat) :
      ∀ x, inSpanNat p w x → ¬ inSpanNat (buf + 1136) 72 x := by
    intro x hx hy
    exact Nat.not_lt_of_ge (Nat.le_trans endBound hy.1) hx.2
  have hdr : IxHdrReady s₁₈ buf perc.keyPtr (buf + 40) 7 (buf + 1120) 9 :=
    IxHdrReady.of_write (Nat.le_trans fit.ixBounds.2 hi) hwriteInstruction
  have metas18 : MetasReady s₁₈ L.metasPtr L.entries := by
    refine ⟨Nat.le_trans fit.metasBounds.2 hi, ?_⟩
    have eq := wire.metas
    change decodeCpiMetas s₁₈.mem (s₁₈.readU64 (buf + 8)) (s₁₈.readU64 (buf + 16)).toNat = _ at eq
    rw [hdr.2.2.1, hdr.2.2.2.1] at eq
    exact eq
  have infos18 : InfosReady s s₁₈ L.infosPtr L.views := ⟨wire.infosEnd, wire.infos⟩
  have metasU := metas18.preserve outside (safe (by
    change (buf + 40).toNat + 16 * 7 ≤ (buf + 1136).toNat
    rw [bg.off_toNat (k := 40) (by decide), sb]
    change buf.toNat + 40 + 16 * 7 ≤ buf.toNat + 1136
    omega))
  have infosU := infos18.preserve outside (safe (by
    change (buf + 280).toNat + 56 * 7 ≤ (buf + 1136).toNat
    rw [bg.off_toNat (k := 280) (by decide), sb]
    change buf.toNat + 280 + 56 * 7 ≤ buf.toNat + 1136
    omega))
  have hdrU := hdr.preserve outside (safe (by
    change buf.toNat + 40 ≤ (buf + 1136).toNat
    rw [sb]
    omega))
  have b1120 := bg.off_toNat (k := 1120) (by decide)
  simp only [UInt64.reduceToNat] at b1120
  have payload3 : s₃.mem (buf + 1120) = IxOp.depositCollateral := by
    cases opRun
    cases amtRun
    simp only [u64_add_0, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16,
      SvmState.writeU8, u64_add_assoc, UInt64.reduceAdd]
    have ne (i : UInt64) (h : i ≠ 1120) : ((buf + 1120) == buf + i) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      exact h ((UInt64.add_right_inj buf).mp (beq_iff_eq.mp yes)).symm
    simp only [ne 1121 (by decide), ne 1122 (by decide), ne 1123 (by decide), ne 1124 (by decide),
      ne 1125 (by decide), ne 1126 (by decide), ne 1127 (by decide), ne 1128 (by decide),
      Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  have byte18 : s₁₈.mem (buf + 1120) = s₃.mem (buf + 1120) := by
    apply outside18
    intro hit
    unfold inSpanNat at hit
    simp only [u64_add_0] at hit
    rw [b1120] at hit
    change _ ≤ _ ∧ _ < _ + 1120 at hit
    omega
  have byteU : u.mem (buf + 1120) = s₁₈.mem (buf + 1120) := by
    apply outside
    intro hit
    unfold inSpanNat at hit
    rw [b1120, sb] at hit
    omega
  exact ⟨buf, u, CpiInvokeSpec.of_slices (L := L) scU metasU infosU hdrU,
    signedCall_of_checked tail, scU, byteU.trans (byte18.trans payload3), by
      have := bg.bNat
      change buf.toNat = s.stackSp.toNat - 1208 at this
      omega⟩

/-- The actual seven-account fee-sweep preparation, including the PDA signer bytes. -/
theorem takeover_deposit_tail_wire
    {perc dex pfl auth fee mint dv tok : AccountView} {amount : UInt64} {vk : Ptr} {bump : UInt8}
    {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [dex, pfl, auth, fee, mint, dv, tok], AccWindow a)
    (run : Percolator.Verify.TypedVaultWithdrawCpi.vtTail
      perc dex pfl auth fee mint dv tok IxOp.depositCollateral amount vk bump s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        [(dex, 1, 0), (pfl, 1, 0), (auth, 0, 1), (fee, 1, 0),
          (mint, 0, 0), (dv, 1, 0), (tok, 0, 0)] [dex, pfl, auth, fee, mint, dv, tok] ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u := by
  obtain ⟨buf, u, wire, ok, sc, _, _⟩ := takeover_deposit_tail_payload_wire_core room hi windows run
  exact ⟨buf, u, wire, ok, sc⟩

/-- The compiled fee-sweep helper has the same concrete seven-account wire. -/
theorem takeover_deposit_wire {perc : AccountView} {accs vk : Ptr} {amount : UInt64} {bump : UInt8}
    {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        (Percolator.Verify.TypedVaultWithdrawCpi.vtEntries
          (s.readU64 (accs + 0)) (s.readU64 (accs + 8)) (s.readU64 (accs + 16))
          (s.readU64 (accs + 24)) (s.readU64 (accs + 32))
          (s.readU64 (accs + 40)) (s.readU64 (accs + 48)))
        ([0, 8, 16, 24, 32, 40, 48].map (fun k => s.readU64 (accs + k))) ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u := by
  rw [Percolator.Verify.TypedVaultWithdrawCpi.body_shape] at run
  apply takeover_deposit_tail_wire room hi _ run
  intro a member
  have mapped : a ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map
      (fun k => s.readU64 (accs + k)) := member
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mapped
  exact windows k hk

/-- The actual fee sweep reuses the transaction's entry-slot capacities. -/
theorem takeover_deposit_original_capacity {ι : Type} {L : OriginalSlotLayout ι}
    {perc : AccountView} {accs vk : Ptr} {amount : UInt64} {bump : UInt8} {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (direct : ∀ call u, SignedCpiCallSpec call u t → cpiModeOf u (call.inv u) = .direct)
    (bounded : CpiTxReallocBounded L s.cpiHandler)
    (before : L.Capacity s)
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) :
    L.Capacity t := by
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (s.readU64 (accs + k)) := by
    intro k member
    obtain ⟨i, eq⟩ := slots k member
    rw [eq]
    refine ⟨L.above i, ?_⟩
    have := L.fits i
    omega
  obtain ⟨buf, u, wire, ok, scratch⟩ := takeover_deposit_wire room hi windows run
  apply originalSlot_wire_capacity wire _ hi ok (direct _ _ ok) (scratch.handler ▸ bounded) before
  intro a member
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp member
  exact slots k hk

private theorem takeover_clean_receipt_iff {progId vault k : Pubkey} {c c' : Chain}
    {dirty : Pubkey → Prop} (frame : AgaveAuto.AccountFrame c c' dirty) (clean : ¬ dirty k) :
    VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k := by
  constructor
  · rintro ⟨a', post, owner, size, magic, binding⟩
    cases old : c.accts k with
    | none =>
      have zero := (frame.absent k clean old a' post).2
      change a'.data.size = PvRecOff.size.toNat at size
      rw [zero] at size
      contradiction
    | some a =>
      obtain ⟨b, hb, ho, hd, _⟩ := frame.present k a clean old
      have eq := Option.some.inj (post.symm.trans hb)
      subst b
      exact ⟨a, old, ho ▸ owner, hd ▸ size, hd ▸ magic, hd ▸ binding⟩
  · rintro ⟨a, old, owner, size, magic, binding⟩
    obtain ⟨b, post, ho, hd, _⟩ := frame.present k a clean old
    exact ⟨b, post, ho.trans owner, hd ▸ size, hd ▸ magic, hd ▸ binding⟩

/-- Committing a counter-only frame preserves the complete vault share ledger. -/
theorem takeover_counter_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {a : ChainAcct} {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (nd : b.nonDup j = true) (old : c.accts (b.key j) = some a)
    (size : a.data.size = PvOff.size.toNat)
    (writable : metaIsWritable metas (b.key j) = true)
    (frame : MemStackOr b.sPre t (inSpan (b.dataPtr j.val + PvOff.totalTakeoverFees) 16))
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  have acct : b.acct j = a := AgaveAuto.acctOrEmpty_eq_of_lookup old
  have span : SpanValid (b.dataPtr j.val) PvOff.size := by
    have span := (b.slot_spanValid nd).1
    rw [acct, size] at span
    exact span
  have dataFrame : MemStackOr b.sPre t (b.inDirtyDataSlots [j.val]) := by
    apply frame.weaken
    intro x hit
    refine ⟨j, List.mem_cons_self, nd, ?_⟩
    have inside := span.inSpan_sub (by decide :
      PvOff.totalTakeoverFees.toNat + (16 : UInt64).toNat ≤ PvOff.size.toNat) hit
    change inSpanNat (b.dataPtr j.val) ((b.acct j).data.size + 10240) x
    rw [acct, size]
    refine ⟨inside.1, ?_⟩
    have upper := inside.2
    change x.toNat < (b.dataPtr j.val).toNat + 304 at upper
    change x.toNat < (b.dataPtr j.val).toNat + (304 + 10240)
    omega
  have accounts : AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = b.key j) := by
    apply AgaveAuto.accountFrame_of_avoid b.hB rfl
      (dataFrame.weaken (fun _ hit => b.inDirtyDataSlots_sub_inDirtySlots hit))
    apply AgaveAuto.SlotsAvoid.of_dirtySlots
    intro i member
    have eq : i = j := Fin.ext (by simpa only [List.mem_singleton] using member)
    subst i
    rfl
  obtain ⟨a', post, ownerEq, sizeEq, _, _, _, read32, read64, _⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl dataFrame nd old writable
  have notOld : ¬ VaultRecBound progId vault c (b.key j) := by
    rintro ⟨r, lookup, _, rs, _, _⟩
    have eq := Option.some.inj (old.symm.trans lookup)
    subst r
    rw [size] at rs
    exact (by decide : PvOff.size.toNat ≠ PvRecOff.size.toNat) rs
  have notPost : ¬ VaultRecBound progId vault (commitTx c metas signers t) (b.key j) := by
    rintro ⟨r, lookup, _, rs, _, _⟩
    have eq := Option.some.inj (post.symm.trans lookup)
    subst r
    rw [sizeEq, size] at rs
    exact (by decide : PvOff.size.toNat ≠ PvRecOff.size.toNat) rs
  have receipts (k : Pubkey) :
      VaultRecBound progId vault (commitTx c metas signers t) k ↔ VaultRecBound progId vault c k := by
    by_cases eq : k = b.key j
    · subst k
      exact iff_of_false notPost notOld
    · exact takeover_clean_receipt_iff accounts eq
  have keep := vault_takeover_counter_reads span frame
  have pre32 : b.sPre.readU32 (b.dataPtr j.val) = byteArrayReadU32 a.data 0 := by
    have read := ChainLiveness.serializeTx_slot_readU32_at c metas signers ix progId b.hB
      (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j nd) old 0 (by
        rw [size]
        decide)
    simpa only [u64_add_0, UInt64.reduceToNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs] using read
  have pre64 (off : UInt64) (fit : off.toNat + 8 ≤ a.data.size) :
      b.sPre.readU64 (b.dataPtr j.val + off) = byteArrayReadU64 a.data off.toNat := by
    exact ChainLiveness.serializeTx_slot_readU64_at c metas signers ix progId b.hB
      (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j nd) old off fit
  have magicKeep : t.readU32 (b.dataPtr j.val) = b.sPre.readU32 (b.dataPtr j.val) := by
    simpa only [PvOff.magic, u64_add_0] using keep.1
  have magicEq : byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0 := by
    rw [read32 0 (by
      rw [size]
      decide)]
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using magicKeep.trans pre32
  have wordEq (off : UInt64) (fit : off.toNat + 8 ≤ PvOff.size.toNat)
      (same : t.readU64 (b.dataPtr j.val + off) = b.sPre.readU64 (b.dataPtr j.val + off)) :
      byteArrayReadU64 a'.data off.toNat = byteArrayReadU64 a.data off.toNat := by
    rw [read64 off.toNat (size ▸ fit), UInt64.ofNat_toNat, same, pre64 off (size ▸ fit)]
  have totalEq := wordEq PvOff.totalShares (by decide) keep.2.1
  have pendingEq := wordEq PvOff.totalPendingShares (by decide) keep.2.2.2
  have cleanData (k : Pubkey) (different : k ≠ b.key j) (present : ∃ a, c.accts k = some a) :
      ((commitTx c metas signers t).acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a, lookup⟩ := present
    obtain ⟨a', lookup', _, dataEq, _⟩ := accounts.present k a different lookup
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, AgaveAuto.acctOrEmpty_eq_of_lookup lookup']
    exact dataEq
  have live : isLiveVault progId (commitTx c metas signers t) vault := by
    obtain ⟨v, lookup, vo, vs, vm⟩ := inv.vaultLive
    by_cases eq : vault = b.key j
    · subst vault
      have eq := Option.some.inj (old.symm.trans lookup)
      subst v
      exact ⟨a', post, ownerEq.trans vo, sizeEq.trans vs, magicEq.trans vm⟩
    · obtain ⟨v', lookup', ownerEq, dataEq, _⟩ := accounts.present vault v eq lookup
      exact ⟨v', lookup', ownerEq.trans vo, dataEq ▸ vs, dataEq ▸ vm⟩
  apply vault_ledger_of_fields receipts live
  · by_cases eq : vault = b.key j
    · subst vault
      unfold vaultTotalShares
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup post, AgaveAuto.acctOrEmpty_eq_of_lookup old, totalEq]
    · exact congrArg (fun data => (byteArrayReadU64 data PvOff.totalShares.toNat).toNat)
        (cleanData vault eq inv.vaultPresent)
  · by_cases eq : vault = b.key j
    · subst vault
      unfold vaultTotalPendingShares
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup post, AgaveAuto.acctOrEmpty_eq_of_lookup old, pendingEq]
    · exact congrArg (fun data => (byteArrayReadU64 data PvOff.totalPendingShares.toNat).toNat)
        (cleanData vault eq inv.vaultPresent)
  · intro k member
    have different : k ≠ b.key j := fun eq => notOld (eq ▸ inv.receipts.sound k member)
    obtain ⟨r, lookup, _⟩ := inv.receipts.sound k member
    exact congrArg (fun data => (byteArrayReadU64 data PvRecOff.shares.toNat).toNat)
      (cleanData k different ⟨r, lookup⟩)
  · intro k member
    have different : k ≠ b.key j := fun eq => notOld (eq ▸ inv.receipts.sound k member)
    obtain ⟨r, lookup, _⟩ := inv.receipts.sound k member
    exact congrArg (fun data => (byteArrayReadU64 data PvRecOff.pendingWithdrawShares.toNat).toNat)
      (cleanData k different ⟨r, lookup⟩)
  · exact inv

/-- Concrete marshaling binds every forwarded account to the immutable transaction layout. -/
theorem originalSlot_call_of_wire {ι : Type} {L : OriginalSlotLayout ι}
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i)
    (ok : SignedCpiCallSpec call u t)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (bounded : CpiTxReallocBounded L u.cpiHandler) :
    OriginalSlotCall L call u t := by
  exact ⟨ok, direct, bounded, originalSlot_wire_bind wire slots⟩

/-- The successful fee sweep supplies an original-slot call and its stack-only preparation. -/
theorem takeover_deposit_original_call {ι : Type} {L : OriginalSlotLayout ι}
    {perc : AccountView} {accs vk : Ptr} {amount : UInt64} {bump : UInt8} {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (direct : ∀ call u, SignedCpiCallSpec call u t → cpiModeOf u (call.inv u) = .direct)
    (bounded : CpiTxReallocBounded L s.cpiHandler)
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) :
    ∃ buf u,
      OriginalSlotCall L ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      MemStackOr s u (fun _ => False) ∧ CpiScratchFrame buf s.stackSp s u := by
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (s.readU64 (accs + k)) := by
    intro k member
    obtain ⟨i, eq⟩ := slots k member
    rw [eq]
    refine ⟨L.above i, ?_⟩
    have := L.fits i
    omega
  obtain ⟨buf, u, wire, ok, scratch⟩ := takeover_deposit_wire room hi windows run
  refine ⟨buf, u, originalSlot_call_of_wire wire ?_ ok (direct _ _ ok)
    (scratch.handler ▸ bounded), ?_, scratch⟩
  · intro a member
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp member
    exact slots k hk
  · intro x outside
    apply wire.above x
    have above : STACK_MEM_HI.toNat ≤ x.toNat :=
      Nat.le_of_not_gt (fun low => outside (Or.inl low))
    omega

private def cpiAdvance (p step : Ptr) : Nat → Ptr
  | 0 => p
  | n + 1 => cpiAdvance (p + step) step n

private theorem decode_metas_split (mem : Ptr → UInt8) (p : Ptr) (n m : Nat) :
    decodeCpiMetas mem p (n + m) =
      decodeCpiMetas mem p n ++ decodeCpiMetas mem (cpiAdvance p 16 n) m := by
  induction n generalizing p with
  | zero => simp only [Nat.zero_add, decodeCpiMetas, cpiAdvance, List.nil_append]
  | succ n ih =>
    simp only [Nat.succ_add, decodeCpiMetas, cpiAdvance, List.cons_append, ih]

private theorem decode_infos_split (mem : Ptr → UInt8) (p : Ptr) (n m : Nat) :
    decodeCpiInfos mem p (n + m) =
      decodeCpiInfos mem p n ++ decodeCpiInfos mem (cpiAdvance p 56 n) m := by
  induction n generalizing p with
  | zero => simp only [Nat.zero_add, decodeCpiInfos, cpiAdvance, List.nil_append]
  | succ n ih =>
    simp only [Nat.succ_add, decodeCpiInfos, cpiAdvance, List.cons_append, ih]

private theorem expected_metas_append (xs ys : List MetaEntry) :
    expectedCpiMetasList (xs ++ ys) = expectedCpiMetasList xs ++ expectedCpiMetasList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a, w, sg⟩ := x
    simp only [List.cons_append, expectedCpiMetasList, ih]

private theorem expected_infos_append (s : SvmState) (p : Ptr) (xs ys : List AccountView) :
    expectedCpiInfosList s p (xs ++ ys) =
      expectedCpiInfosList s p xs ++ expectedCpiInfosList s (cpiAdvance p 56 xs.length) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, expectedCpiInfosList, List.length_cons, cpiAdvance, ih]

private theorem metas_ready_append {s : SvmState} {p : Ptr} {xs ys : List MetaEntry}
    (bound : p.toNat + 16 * (xs ++ ys).length ≤ STACK_MEM_HI.toNat)
    (left : MetasReady s p xs) (right : MetasReady s (cpiAdvance p 16 xs.length) ys) :
    MetasReady s p (xs ++ ys) := by
  refine ⟨bound, ?_⟩
  rw [List.length_append, decode_metas_split, left.2, right.2, expected_metas_append]

private theorem infos_ready_append {s u : SvmState} {p : Ptr} {xs ys : List AccountView}
    (bound : p.toNat + 56 * (xs ++ ys).length ≤ STACK_MEM_HI.toNat)
    (left : InfosReady s u p xs) (right : InfosReady s u (cpiAdvance p 56 xs.length) ys) :
    InfosReady s u p (xs ++ ys) := by
  refine ⟨bound, ?_⟩
  rw [List.length_append, decode_infos_split, left.2, right.2, expected_infos_append]

private theorem cpiAdvance_offset (p step : Ptr) (n : Nat) :
    cpiAdvance p step n = p + UInt64.ofNat n * step := by
  induction n generalizing p with
  | zero => simp [cpiAdvance]
  | succ n ih =>
    rw [cpiAdvance, ih]
    simp only [UInt64.ofNat_add, UInt64.ofNat_one, UInt64.add_mul, UInt64.one_mul]
    exact u64_add_assoc .. |>.trans (congrArg (p + ·) (UInt64.add_comm ..))

theorem vault_trail_append {s v z w : SvmState} {buf : Ptr} {trail : AccountView}
    {entries : List MetaEntry} {views : List AccountView}
    {budget infoBase payOff : Ptr} {maxTotal n : Nat}
    (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + infoBase) views)
    (ne : entries.length = n) (nv : views.length = n) (bound : n < maxTotal)
    (hM : 40 + 16 * maxTotal ≤ infoBase.toNat)
    (hI : infoBase.toNat + 56 * maxTotal ≤ payOff.toNat)
    (hP : payOff.toNat ≤ budget.toNat)
    (window : AccWindow trail)
    (rM : writeMeta (buf + UInt64.ofNat (40 + 16 * n)) trail 0 0 v = .ok () z)
    (rI : writeAccountInfo (buf + UInt64.ofNat (infoBase.toNat + 56 * n)) trail z = .ok () w) :
    MetasReady w (buf + 40) (entries ++ [(trail, 0, 0)]) ∧
    InfosReady s w (buf + infoBase) (views ++ [trail]) ∧ CpiScratchFrame buf s.stackSp s w ∧
      ∀ x, (buf + payOff).toNat ≤ x.toNat → w.mem x = v.mem x := by
  have bn : buf.toNat + budget.toNat = s.stackSp.toNat := by
    have bNat := bg.bNat
    have room := bg.room.1
    omega
  have hi := bg.room.2
  have off (k : Ptr) (hk : k.toNat ≤ budget.toNat) : (buf + k).toNat = buf.toNat + k.toNat :=
    bg.off_toNat hk
  have b40 : (buf + 40).toNat = buf.toNat + 40 := off 40 (by
    change 40 ≤ budget.toNat
    omega)
  have bM : (buf + UInt64.ofNat (40 + 16 * n)).toNat = buf.toNat + (40 + 16 * n) :=
    u64_add_ofNat_toNat_noWrap (by
      have := s.stackSp.toNat_lt
      omega)
  have bInfo : (buf + infoBase).toNat = buf.toNat + infoBase.toNat := off infoBase (by omega)
  have bI : (buf + UInt64.ofNat (infoBase.toNat + 56 * n)).toNat =
      buf.toNat + (infoBase.toNat + 56 * n) :=
    u64_add_ofNat_toNat_noWrap (by
      have := s.stackSp.toNat_lt
      omega)
  have mRun : writeMetasList (buf + UInt64.ofNat (40 + 16 * n)) [(trail, 0, 0)] v = .ok () z :=
    bind_unit_ok rM rfl
  have iRun : writeInfosList (buf + UInt64.ofNat (infoBase.toNat + 56 * n)) [trail] z = .ok () w :=
    bind_unit_ok rI rfl
  have scZ := sc.step_writeMetasList (by
    simp only [List.length_cons, List.length_nil]
    rw [bM]
    omega) mRun
  have windowList : ∀ a ∈ [trail], AccWindow a := by
    intro a member
    simpa only [List.mem_singleton.mp member] using window
  have scW := scZ.step_writeInfosList (by
    simp only [List.length_cons, List.length_nil]
    rw [bI]
    omega) hi windowList iRun
  have ms := writeMetasList_ok_spec [(trail, 0, 0)] (buf + UInt64.ofNat (40 + 16 * n)) v z (by
    simp only [List.length_cons, List.length_nil]
    rw [bM]
    have := s.stackSp.toNat_lt
    omega) mRun
  have ispec := writeInfosList_accMem_spec (by
    simp only [List.length_cons, List.length_nil]
    rw [bI]
    omega) windowList (scZ.agreeAccMem hi) iRun
  have metasZ := metas.preserve ms.2.2.2.2.2.2 (by
    intro x hx hy
    unfold inSpanNat at hx hy
    rw [b40, ne] at hx
    rw [bM] at hy
    simp only [List.length_cons, List.length_nil] at hy
    omega)
  have infosZ := infos.preserve ms.2.2.2.2.2.2 (by
    intro x hx hy
    unfold inSpanNat at hx hy
    rw [bInfo, nv] at hx
    rw [bM] at hy
    simp only [List.length_cons, List.length_nil] at hy
    omega)
  have extraM := MetasReady.of_write (by
    simp only [List.length_cons, List.length_nil]
    rw [bM]
    omega) mRun
  have allM : MetasReady z (buf + 40) (entries ++ [(trail, 0, 0)]) := by
    apply metas_ready_append (by
      simp only [List.length_append, List.length_cons, List.length_nil, ne]
      rw [b40]
      omega) metasZ
    rw [ne, cpiAdvance_offset]
    simpa only [u64_add_assoc, UInt64.ofNat_add, UInt64.ofNat_mul,
      UInt64.reduceOfNat, UInt64.mul_comm] using extraM
  have metasW := allM.preserve ispec.2.2.2.2.2.2.2 (by
    intro x hx hy
    unfold inSpanNat at hx hy
    rw [b40] at hx
    simp only [List.length_append, List.length_cons, List.length_nil, ne] at hx
    rw [bI] at hy
    simp only [List.length_cons, List.length_nil] at hy
    omega)
  have infosW := infosZ.preserve ispec.2.2.2.2.2.2.2 (by
    intro x hx hy
    unfold inSpanNat at hx hy
    rw [bInfo, nv] at hx
    rw [bI] at hy
    simp only [List.length_cons, List.length_nil] at hy
    omega)
  have extraI : InfosReady s w (buf + UInt64.ofNat (infoBase.toNat + 56 * n)) [trail] := ⟨by
    simp only [List.length_cons, List.length_nil]
    rw [bI]
    omega, ispec.2.2.2.2.2.2.1⟩
  refine ⟨metasW, ?_, scW, ?_⟩
  · apply infos_ready_append (by
      simp only [List.length_append, List.length_cons, List.length_nil, nv]
      rw [bInfo]
      omega) infosW
    rw [nv, cpiAdvance_offset]
    have hEq : buf + infoBase + UInt64.ofNat n * 56 =
        buf + UInt64.ofNat (infoBase.toNat + 56 * n) := by
      simp only [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.reduceOfNat]
      rw [UInt64.mul_comm, u64_add_assoc]
    rw [hEq]
    exact extraI
  · intro x above
    have bp := off payOff hP
    rw [ispec.2.2.2.2.2.2.2 x (by
      unfold inSpanNat
      rw [bI]
      simp only [List.length_cons, List.length_nil]
      rw [bp] at above
      omega), ms.2.2.2.2.2.2 x (by
      unfold inSpanNat
      rw [bM]
      simp only [List.length_cons, List.length_nil]
      rw [bp] at above
      omega)]

/-- The readonly trail follows the original account cursors before any CPI writeback. -/
inductive TakeoverTrailPath (s : SvmState) : AccountView → List AccountView → Prop where
  | nil (cur) : TakeoverTrailPath s cur []
  | last (cur) (window : AccWindow cur) : TakeoverTrailPath s cur [cur]
  | step {cur next rest} (window : AccWindow cur)
      (cursor : AccountView.nextCursor cur s = .ok next s)
      (tail : TakeoverTrailPath s next (next :: rest)) :
      TakeoverTrailPath s cur (cur :: next :: rest)

/-- The immutable layout includes every nonduplicate transaction slot, including trailing markets. -/
def originalSlotLayoutOfBundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (hCpi : VerifyCpiHandler) :
    OriginalSlotLayout (OriginalSlotIndex (txAccSpecs c metas signers)) :=
  originalSlotLayoutOfValid (b.validInputWithCpi hCpi)

/-- A bounded suffix of a bundle supplies the exact original cursor path used by liquidation. -/
theorem takeover_bundle_trail_path {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (hCpi : VerifyCpiHandler)
    (start count : Nat) (fit : start + count ≤ n)
    (nd : ∀ j : Fin n, start ≤ j.val → j.val < start + count → b.nonDup j = true) :
    TakeoverTrailPath (b.sPreCpi hCpi) (b.slotPtr start)
      ((List.range' start count).map b.slotPtr) := by
  induction count generalizing start with
  | zero => exact .nil _
  | succ count ih =>
    have inside : start < n := by omega
    have nondup : b.nonDup ⟨start, inside⟩ = true := nd ⟨start, inside⟩ (by
      change start ≤ start
      omega) (by
      change start < start + (count + 1)
      omega)
    have slot := b.slot_info (i := ⟨start, inside⟩) nondup
    dsimp only at slot
    have window : AccWindow (b.slotPtr start) := by
      refine ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) slot.1, ?_⟩
      have := slot.2.1
      omega
    cases count with
    | zero => exact .last _ window
    | succ count =>
      simp only [List.range'_succ, List.map_cons]
      have length := b.hLen
      apply TakeoverTrailPath.step window (b.nextCursor_at_cpi hCpi (by omega))
      exact ih (start + 1) (by omega) (fun j lo upper => nd j (by omega) (by omega))

/-- Each trailing view refers to its nonduplicate slot in the same immutable layout. -/
theorem takeover_bundle_trail_slots {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (hCpi : VerifyCpiHandler)
    (start count : Nat) (fit : start + count ≤ n)
    (nd : ∀ j : Fin n, start ≤ j.val → j.val < start + count → b.nonDup j = true) :
    ∀ a ∈ (List.range' start count).map b.slotPtr,
      ∃ j, a = (originalSlotLayoutOfBundle b hCpi).slotPtr j := by
  intro a member
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
  obtain ⟨offset, upper, eq⟩ := List.mem_range'.mp hi
  simp only [Nat.one_mul] at eq
  have lower : start ≤ i := by omega
  have upper : i < start + count := by omega
  have inside : i < n := by omega
  have length := b.hLen
  refine ⟨⟨⟨i, ?_⟩, ?_⟩, rfl⟩
  · rw [txAccSpecs_length]
    omega
  · exact b.hNonDup ⟨i, inside⟩ (nd ⟨i, inside⟩ lower upper)

theorem vault_cursor_scratch {s v : SvmState} {buf cur next : Ptr}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (sc : CpiScratchFrame buf s.stackSp s v) (window : AccWindow cur)
    (cursor : AccountView.nextCursor cur s = .ok next s) :
    AccountView.nextCursor cur v = .ok next v := by
  have agree := sc.agreeAccMem hi
  have byte : v.readU8 cur = s.readU8 cur := agree cur window.1
  have addr : (cur + ABI.accDataLenOffset).toNat = cur.toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (by
      change cur.toNat + 80 < 2 ^ 64
      have := window.2
      omega)
  have word : v.readU64 (cur + ABI.accDataLenOffset) = s.readU64 (cur + ABI.accDataLenOffset) := by
    apply readU64_eq_of_memEqRange (by
      rw [addr]
      have := window.2
      omega)
    intro x hit
    apply agree x
    unfold inSpan at hit
    rw [addr] at hit
    omega
  simp only [AccountView.nextCursor, rawLoadU8, bind, SolanaM.bind, byte] at cursor ⊢
  split at cursor
  all_goals simp_all [rawLoadU64, SolanaM.bind]

theorem vault_trail_loop
    {s v w : SvmState} {buf cur : Ptr} {entries : List MetaEntry} {views trail : List AccountView}
    {budget infoBase mOff iOff payOff i count : UInt64} {nBase maxTrail : Nat}
    (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + infoBase) views)
    (ne : entries.length = nBase + i.toNat) (nv : views.length = nBase + i.toNat)
    (hMax : maxTrail ≤ 16) (countBound : count.toNat ≤ maxTrail)
    (remaining : i.toNat + trail.length = count.toNat)
    (hMO : mOff = UInt64.ofNat (40 + 16 * nBase))
    (hIO : iOff = UInt64.ofNat (infoBase.toNat + 56 * nBase))
    (hM : 40 + 16 * (nBase + maxTrail) ≤ infoBase.toNat)
    (hI : infoBase.toNat + 56 * (nBase + maxTrail) ≤ payOff.toNat)
    (hP : payOff.toNat ≤ budget.toNat)
    (path : TakeoverTrailPath s cur trail)
    (run : appendTrailReadonlyLoop cur (buf + mOff) (buf + iOff) i count v = .ok () w) :
    MetasReady w (buf + 40) (entries ++ trail.map (fun a => (a, 0, 0))) ∧
    InfosReady s w (buf + infoBase) (views ++ trail) ∧ CpiScratchFrame buf s.stackSp s w ∧
      ∀ x, (buf + payOff).toNat ≤ x.toNat → w.mem x = v.mem x := by
  have mkM (idx : UInt64) :
      buf + mOff + idx * 16 = buf + UInt64.ofNat (40 + 16 * (nBase + idx.toNat)) := by
    rw [hMO]
    simp only [Nat.mul_add, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat,
      UInt64.reduceOfNat]
    rw [UInt64.mul_comm idx 16, u64_add_assoc, u64_add_assoc]
  have mkI (idx : UInt64) :
      buf + iOff + idx * 56 = buf + UInt64.ofNat (infoBase.toNat + 56 * (nBase + idx.toNat)) := by
    rw [hIO]
    simp only [Nat.mul_add, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat,
      UInt64.reduceOfNat]
    rw [UInt64.mul_comm idx 56, u64_add_assoc, u64_add_assoc]
  induction path generalizing i entries views v with
  | nil cur =>
    have le : ¬ i < count := by
      apply UInt64.not_lt.mpr
      apply UInt64.le_iff_toNat_le.mpr
      simp only [List.length_nil, Nat.add_zero] at remaining
      omega
    rw [appendTrailReadonlyLoop] at run
    split at run
    · try simp only [le, ite_false] at run
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
      refine ⟨?_, ?_, sc, fun _ _ => rfl⟩
      · simpa only [List.map_nil, List.append_nil] using metas
      · simpa only [List.append_nil] using infos
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
      refine ⟨?_, ?_, sc, fun _ _ => rfl⟩
      · simpa only [List.map_nil, List.append_nil] using metas
      · simpa only [List.append_nil] using infos
  | last cur window =>
    simp only [List.length_cons, List.length_nil] at remaining
    have lt16 : i < 16 := UInt64.lt_iff_toNat_lt.mpr (by
      change i.toNat < 16
      omega)
    have lt : i < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have inc : (i + 1).toNat = i.toNat + 1 := u64_add_ofNat_toNat_noWrap (by
      have bound : i.toNat < 16 := UInt64.lt_iff_toNat_lt.mp lt16
      change i.toNat + 1 < 2 ^ 64
      omega)
    have stop : ¬ i + 1 < count := UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (by omega))
    rw [appendTrailReadonlyLoop] at run
    simp only [lt16, lt, stop, ite_true, ite_false] at run
    obtain ⟨_, z0, req, run⟩ := (bind_ok_iff ..).mp run
    have unchanged : z0 = v := ((require_ok_iff ..).mp req).2
    subst z0
    obtain ⟨_, z, rm, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, w0, ri, done⟩ := (bind_ok_iff ..).mp run
    have unchanged : w0 = w := ((pure_ok_iff ..).mp done).2.symm
    subst w0
    rw [mkM i] at rm
    rw [mkI i] at ri
    exact vault_trail_append bg sc metas infos ne nv (by omega) hM hI hP window rm ri
  | @step cur next rest window cursor path ih =>
    simp only [List.length_cons] at remaining
    have lt16 : i < 16 := UInt64.lt_iff_toNat_lt.mpr (by
      change i.toNat < 16
      omega)
    have lt : i < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have inc : (i + 1).toNat = i.toNat + 1 := u64_add_ofNat_toNat_noWrap (by
      have bound : i.toNat < 16 := UInt64.lt_iff_toNat_lt.mp lt16
      change i.toNat + 1 < 2 ^ 64
      omega)
    have more : i + 1 < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rw [appendTrailReadonlyLoop] at run
    simp only [lt16, lt, more, ite_true] at run
    obtain ⟨_, z0, req, run⟩ := (bind_ok_iff ..).mp run
    have unchanged : z0 = v := ((require_ok_iff ..).mp req).2
    subst z0
    obtain ⟨_, z, rm, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, z1, ri, run⟩ := (bind_ok_iff ..).mp run
    rw [mkM i] at rm
    rw [mkI i] at ri
    obtain ⟨mz, iz, scz, payZ⟩ :=
      vault_trail_append bg sc metas infos ne nv (by omega) hM hI hP window rm ri
    rw [bind_ok_iff] at run
    obtain ⟨next0, z2, nc, run⟩ := run
    rw [vault_cursor_scratch bg.room.2 scz window cursor] at nc
    cases nc
    have result := ih scz mz iz (by
      simp only [List.length_append, List.length_singleton, ne]
      omega) (by
      simp only [List.length_append, List.length_singleton, nv]
      omega) (by
      simp only [List.length_cons]
      omega) run
    simp only [List.map_cons, List.append_assoc, List.singleton_append] at result
    exact ⟨result.1, result.2.1, result.2.2.1, fun x hx => (result.2.2.2 x hx).trans (payZ x hx)⟩

theorem vault_trail_finish
    {s v w u t : SvmState} {buf seed vk totalAccs : Ptr} {perc : AccountView} {bump : UInt8}
    {entries : List MetaEntry} {views : List AccountView}
    {budget infoBase payOff payLen seedOff : Ptr} {maxTotal : Nat}
    (bg : CpiScratchBudget s budget buf)
    (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries)
    (infos : InfosReady s v (buf + infoBase) views)
    (ne : entries.length ≤ maxTotal) (nv : views.length ≤ maxTotal)
    (hM : 40 + 16 * maxTotal ≤ infoBase.toNat)
    (hI : infoBase.toNat + 56 * maxTotal ≤ payOff.toNat)
    (hPS : payOff.toNat < seedOff.toNat)
    (hSB : seedOff.toNat + 72 ≤ budget.toNat)
    (ec : UInt64.ofNat entries.length = totalAccs)
    (vc : UInt64.ofNat views.length = totalAccs)
    (hdrRun : writeInstruction buf perc.keyPtr (buf + 40) totalAccs (buf + payOff) payLen v = .ok () w)
    (seeds : writePvPdaSeeds (buf + seedOff) vk bump w = .ok seed u)
    (tail : (do
      let rc ← sysInvokeSignedC buf (buf + infoBase) totalAccs seed 1
      SolanaM.require (rc == 0) rc) u = .ok () t) :
    CpiInvokeSpec s u ⟨buf, buf + infoBase, totalAccs, buf + seedOff + 56, 1⟩ perc ⟨buf + payOff, payLen⟩
      entries views ∧
    SignedCpiCallSpec ⟨buf, buf + infoBase, totalAccs, buf + seedOff + 56, 1⟩ u t ∧
    CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + payOff) = v.mem (buf + payOff) := by
  have bn : buf.toNat + budget.toNat = s.stackSp.toNat := by
    have bNat := bg.bNat
    have room := bg.room.1
    omega
  have b40 : (buf + 40).toNat = buf.toNat + 40 := bg.off_toNat (by
    change 40 ≤ budget.toNat
    omega)
  have bInfo : (buf + infoBase).toNat = buf.toNat + infoBase.toNat := bg.off_toNat (by omega)
  have bPay : (buf + payOff).toNat = buf.toNat + payOff.toNat := bg.off_toNat (by omega)
  have bSeed : (buf + seedOff).toNat = buf.toNat + seedOff.toNat := bg.off_toNat (by omega)
  have hdrBound : buf.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have := bg.room.2
    omega
  have hdr := IxHdrReady.of_write hdrBound hdrRun
  have hs := writeInstruction_ok_spec buf perc.keyPtr (buf + 40) totalAccs
    (buf + payOff) payLen v w (Nat.le_trans hdrBound (by decide)) hdrRun
  have scW := sc.step_writeInstruction (by omega) hdrRun
  have metasW := metas.preserve hs.2.2.2.2.2.2.2.2.2 (by
    intro x hx hy
    unfold inSpanNat at hx hy
    rw [b40] at hx
    omega)
  have infosW := infos.preserve hs.2.2.2.2.2.2.2.2.2 (by
    intro x hx hy
    unfold inSpanNat at hx hy
    rw [bInfo] at hx
    omega)
  obtain ⟨ret, spEq, handlerEq, callerEq, allocEq, slotEq, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + seedOff) TAG_PV_AUTH vk bump w u seed
      (by rw [bSeed]
          have := s.stackSp.toNat_lt
          omega) seeds
  subst seed
  have traceEq : u.cpiTrace = w.cpiTrace := by
    cases seeds
    rfl
  have privEq : u.callerSlotPrivileges = w.callerSlotPrivileges := by
    cases seeds
    rfl
  have scU := scW.stepSpan (p := buf + seedOff) (w := 72) (by
    rw [bSeed]
    omega)
    spEq handlerEq callerEq allocEq slotEq traceEq privEq outside
  have safe {p : Ptr} {n : Nat} (bound : p.toNat + n ≤ (buf + seedOff).toNat) :
      ∀ x, inSpanNat p n x → ¬ inSpanNat (buf + seedOff) 72 x := by
    intro x hx hy
    exact Nat.not_lt_of_ge (Nat.le_trans bound hy.1) hx.2
  have metasU := metasW.preserve outside (safe (by
    rw [b40, bSeed]
    omega))
  have infosU := infosW.preserve outside (safe (by
    rw [bInfo, bSeed]
    omega))
  have hdrU := hdr.preserve outside (safe (by
    rw [bSeed]
    omega))
  let layout : CpiBufLayout := ⟨buf, buf + 40, buf + infoBase, entries, views, buf + seedOff + 56, 1⟩
  have hdrFinal : IxHdrReady u buf perc.keyPtr (buf + 40)
      (UInt64.ofNat entries.length) (buf + payOff) payLen := by
    rw [ec]
    exact hdrU
  have wire := CpiInvokeSpec.of_slices (L := layout) (program := perc)
    (ix := ⟨buf + payOff, payLen⟩) scU metasU infosU hdrFinal
  have byteW : w.mem (buf + payOff) = v.mem (buf + payOff) := by
    apply hs.2.2.2.2.2.2.2.2.2
    intro hit
    unfold inSpanNat at hit
    rw [bPay] at hit
    omega
  have byteU : u.mem (buf + payOff) = w.mem (buf + payOff) := by
    apply outside
    intro hit
    unfold inSpanNat at hit
    rw [bPay, bSeed] at hit
    omega
  refine ⟨?_, signedCall_of_checked tail, scU, byteU.trans byteW⟩
  simpa only [layout, CpiBufLayout.call, vc] using wire

theorem vault_trail_nondup {specs : List SerializedAccSpec} {ixLen : UInt64}
    {pre s v w : SvmState} {buf budget mOff iOff i count : UInt64} {maxTrail lowBound : Nat}
    (valid : ValidSerializedInput pre ACC_MEM_LO specs ixLen)
    (headers : ∀ j, j < specs.length → lowBound ≤ j →
      s.readU8 (accPtr ACC_MEM_LO specs j) = pre.readU8 (accPtr ACC_MEM_LO specs j) ∧
      AccountView.nextCursor (accPtr ACC_MEM_LO specs j) s = .ok (accPtr ACC_MEM_LO specs (j + 1)) s)
    (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (hMax : maxTrail ≤ 16)
    (hM : mOff.toNat + maxTrail * 16 ≤ budget.toNat)
    (hI : iOff.toNat + maxTrail * 56 ≤ budget.toNat)
    (start remaining : Nat) (lower : lowBound ≤ start) (length : i.toNat + remaining = count.toNat)
    (bound : count.toNat ≤ maxTrail) (fit : start + remaining ≤ specs.length)
    (run : appendTrailReadonlyLoop (accPtr ACC_MEM_LO specs start) (buf + mOff) (buf + iOff)
      i count v = .ok () w) :
    ∀ j, ∀ (_ : start ≤ j) (_ : j < start + remaining), (specs[j]'(by omega)).isDup = false := by
  induction remaining generalizing start i v with
  | zero =>
    intro j low high
    omega
  | succ remaining ih =>
    have startFit : start < specs.length := by omega
    have ilt : i < 16 := UInt64.lt_iff_toNat_lt.mpr (by
      change i.toNat < 16
      omega)
    have more : i < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have inc : (i + 1).toNat = i.toNat + 1 := u64_add_ofNat_toNat_noWrap (by
      change i.toNat + 1 < 2 ^ 64
      omega)
    rw [appendTrailReadonlyLoop] at run
    simp only [ilt, more, dite_true, ite_true] at run
    obtain ⟨_, z, req, run⟩ := (bind_ok_iff ..).mp run
    have marker : v.readU8 (accPtr ACC_MEM_LO specs start) = ABI.nonDupMarker := by
      unfold PercolatorVault.requireNonDup at req
      svm_symexec req
      assumption
    have unchanged : z = v := by
      unfold PercolatorVault.requireNonDup at req
      svm_symexec req
      assumption
    subst z
    have above : STACK_MEM_HI.toNat ≤ (accPtr ACC_MEM_LO specs start).toNat := by
      rw [valid.accPtr_toNat (Nat.le_of_lt startFit)]
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    have atPre : pre.mem (accPtr ACC_MEM_LO specs start) = ABI.nonDupMarker := by
      have agree := sc.agreeAccMem bg.room.2 _ above
      have agreePre := (headers start startFit lower).1
      exact agreePre.symm.trans (agree.symm.trans marker)
    have nd := nonDup_of_marker_on_validInput valid startFit atPre
    let L := originalSlotLayoutOfValid valid
    let idx : OriginalSlotIndex specs := ⟨⟨start, startFit⟩, nd⟩
    have window : AccWindow (accPtr ACC_MEM_LO specs start) := by
      refine ⟨L.above idx, ?_⟩
      have := L.fits idx
      dsimp only [L, idx, originalSlotLayoutOfValid] at this
      omega
    obtain ⟨_, z, rm, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, u, ri, run⟩ := (bind_ok_iff ..).mp run
    have mo : buf + mOff + i * 16 = buf + UInt64.ofNat (mOff.toNat + i.toNat * 16) := by
      simp only [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.reduceOfNat]
      exact u64_add_assoc ..
    have io : buf + iOff + i * 56 = buf + UInt64.ofNat (iOff.toNat + i.toNat * 56) := by
      simp only [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.reduceOfNat]
      exact u64_add_assoc ..
    have off (n : Nat) (hn : n < budget.toNat) :
        (buf + UInt64.ofNat n).toNat = buf.toNat + n := by
      apply u64_add_ofNat_toNat_noWrap
      have bNat := bg.bNat
      have room := bg.room.1
      have hi := bg.room.2
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega
    have mf : (buf + mOff + i * 16).toNat = buf.toNat + mOff.toNat + i.toNat * 16 := by
      rw [mo, off _ (by omega)]
      omega
    have inf : (buf + iOff + i * 56).toNat = buf.toNat + iOff.toNat + i.toNat * 56 := by
      rw [io, off _ (by omega)]
      omega
    have spanM : buf.toNat ≤ (buf + mOff + i * 16).toNat ∧
        (buf + mOff + i * 16).toNat + 16 ≤ s.stackSp.toNat := by
      rw [mf]
      have bNat := bg.bNat
      have room := bg.room.1
      omega
    have spanI : buf.toNat ≤ (buf + iOff + i * 56).toNat ∧
        (buf + iOff + i * 56).toNat + 56 ≤ s.stackSp.toNat := by
      rw [inf]
      have bNat := bg.bNat
      have room := bg.room.1
      omega
    have rmList : writeMetasList (buf + mOff + i * 16)
        [(accPtr ACC_MEM_LO specs start, 0, 0)] v = .ok () z := bind_unit_ok rm rfl
    have riList : writeInfosList (buf + iOff + i * 56)
        [accPtr ACC_MEM_LO specs start] z = .ok () u := bind_unit_ok ri rfl
    have scZ := sc.step_writeMetasList spanM rmList
    have scU := scZ.step_writeInfosList spanI bg.room.2 (by
      intro a member
      simpa only [List.mem_singleton.mp member] using window) riList
    intro j low high
    by_cases same : j = start
    · subst j
      exact nd
    · have next : i + 1 < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
      simp only [next, ite_true] at run
      obtain ⟨cur, z, cursor, tail⟩ := (bind_ok_iff ..).mp run
      have cursorS := (headers start startFit lower).2
      have cursorU := vault_cursor_scratch bg.room.2 scU window cursorS
      rw [cursorU] at cursor
      cases cursor
      exact ih (i := i + 1) scU (start + 1) (by omega) (by omega) (by omega) tail j (by omega) (by omega)

/-- Every successful iteration extends the two arrays inside the 25-account scratch layout. -/
theorem takeover_liquidate_trail_loop_wire
    {s v w : SvmState} {buf cur : Ptr} {entries : List MetaEntry} {views trail : List AccountView}
    {i count : UInt64}
    (bg : CpiScratchBudget s 1928 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + 440) views)
    (ne : entries.length = 9 + i.toNat) (nv : views.length = 9 + i.toNat)
    (countBound : count.toNat ≤ 16) (remaining : i.toNat + trail.length = count.toNat)
    (path : TakeoverTrailPath s cur trail)
    (run : appendTrailReadonlyLoop cur (buf + 184) (buf + 944) i count v = .ok () w) :
    MetasReady w (buf + 40) (entries ++ trail.map (fun a => (a, 0, 0))) ∧
    InfosReady s w (buf + 440) (views ++ trail) ∧ CpiScratchFrame buf s.stackSp s w := by
  obtain ⟨m, i', sc', _⟩ := vault_trail_loop (budget := 1928) (infoBase := 440) (mOff := 184)
    (iOff := 944) (payOff := 1840) (nBase := 9) (maxTrail := 16)
    bg sc metas infos ne nv (by decide) countBound remaining rfl rfl (by decide) (by decide)
    (by decide) path run
  exact ⟨m, i', sc'⟩

/-- The complete loop binds every decoded info to the original transaction slots. -/
theorem takeover_liquidate_trail_loop_binding {ι : Type} {L : OriginalSlotLayout ι}
    {s v w : SvmState} {buf cur : Ptr} {entries : List MetaEntry} {views trail : List AccountView}
    {i count : UInt64}
    (bg : CpiScratchBudget s 1928 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + 440) views)
    (ne : entries.length = 9 + i.toNat) (nv : views.length = 9 + i.toNat)
    (countBound : count.toNat ≤ 16) (remaining : i.toNat + trail.length = count.toNat)
    (path : TakeoverTrailPath s cur trail)
    (baseSlots : ∀ a ∈ views, ∃ j, a = L.slotPtr j)
    (trailSlots : ∀ a ∈ trail, ∃ j, a = L.slotPtr j)
    (run : appendTrailReadonlyLoop cur (buf + 184) (buf + 944) i count v = .ok () w) :
    (∀ info ∈ decodeCpiInfos w.mem (buf + 440) (views ++ trail).length, ∃ j, L.Binds info j) ∧
      CpiScratchFrame buf s.stackSp s w := by
  obtain ⟨_, ready, scratch⟩ := takeover_liquidate_trail_loop_wire bg sc metas infos
    ne nv countBound remaining path run
  refine ⟨?_, scratch⟩
  rw [ready.2]
  apply originalSlot_expected_infos_bind ready.1
  intro a member
  rcases List.mem_append.mp member with base | extra
  · exact baseSlots a base
  · exact trailSlots a extra

private def takeoverBaseViews (s : SvmState) (accs : Ptr) : List AccountView :=
  [0, 8, 16, 24, 32, 40, 48, 56, 64].map (fun k => s.readU64 (accs + k))

private def takeoverBaseEntries (s : SvmState) (accs : Ptr) : List MetaEntry :=
  [(s.readU64 (accs + 0), 1, 0), (s.readU64 (accs + 8), 1, 0),
    (s.readU64 (accs + 16), 1, 0), (s.readU64 (accs + 24), 1, 0),
    (s.readU64 (accs + 32), 0, 0), (s.readU64 (accs + 40), 1, 0),
    (s.readU64 (accs + 48), 0, 0), (s.readU64 (accs + 56), 1, 0),
    (s.readU64 (accs + 64), 0, 1)]

/-- Shared prefix of `cpiTakeoverLiquidateSigned` before the optional trailing-account loop. -/
theorem takeover_liquidate_prefix
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState}
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    ∃ buf s22,
      count.toNat ≤ 16 ∧
      CpiScratchBudget s 1928 buf ∧
      CpiScratchFrame buf s.stackSp s s22 ∧
      MetasReady s22 (buf + 40) (takeoverBaseEntries s accs) ∧
      InfosReady s s22 (buf + 440) (takeoverBaseViews s accs) ∧
      s22.mem (buf + 1840) = IxOp.liquidate ∧
      buf.toNat + 1928 = s.stackSp.toNat ∧
      (do
        if 0 < count then
          appendTrailReadonlyLoop trail ((buf + 40) + 144) ((buf + 440) + 504) 0 count
        writeInstruction buf perc.keyPtr (buf + 40) (9 + count) (buf + 1840) 10
        let seed ← writePvPdaSeeds (buf + 1856) vk bump
        let rc ← sysInvokeSignedC buf (buf + 440) (9 + count) seed 1
        SolanaM.require (rc == 0) rc) s22 = .ok () t := by
  unfold cpiTakeoverLiquidateSigned at run
  obtain ⟨_, z, req, run⟩ := (bind_ok_iff ..).mp run
  have required := (require_ok_iff ..).mp req
  have bound : count.toNat ≤ 16 :=
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true required.1)
  have same : z = s := required.2
  subst z
  iterate 9
    rw [Percolator.Verify.TypedVaultWithdrawCpi.bind_loadU64_eq] at run
  obtain ⟨buf, s1, alloc, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s2, w2, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s3, w3, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s4, w4, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s5, w5, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s6, w6, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s7, w7, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s8, w8, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s9, w9, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s10, w10, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s11, w11, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s12, w12, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s13, w13, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s14, w14, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s15, w15, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s16, w16, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s17, w17, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s18, w18, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s19, w19, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s20, w20, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s21, w21, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s22, w22, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  have allocSpec := SplTokenSpecs.stackAlloc_ok (by decide) (by
    change 1928 ≤ s.stackSp.toNat
    omega) alloc
  have bg : CpiScratchBudget s 1928 buf := by
    refine ⟨⟨?_, hi⟩, ?_, allocSpec.1⟩
    · change 1928 ≤ s.stackSp.toNat
      omega
    · exact UInt64.lt_iff_toNat_lt.mpr (by
        change 1928 < s.stackSp.toNat
        omega)
  have bn : buf.toNat + 1928 = s.stackSp.toNat := by
    have bNat := bg.bNat
    change buf.toNat = s.stackSp.toNat - 1928 at bNat
    omega
  have off (k : Ptr) (hk : k.toNat ≤ 1928) : (buf + k).toNat = buf.toNat + k.toNat :=
    bg.off_toNat hk
  have sc1 : CpiScratchFrame buf s.stackSp s s1 := CpiScratchFrame.of_alloc (by decide) alloc
  have sc2 := sc1.step_storeU8 (by
    rw [u64_add_0, off 1840 (by decide)]
    change buf.toNat ≤ buf.toNat + 1840 ∧ buf.toNat + 1840 + 1 ≤ s.stackSp.toNat
    omega) w2
  have sc3 := sc2.step_storeU8 (by
    rw [u64_add_assoc, show (1840 : Ptr) + 1 = 1841 from rfl, off 1841 (by decide)]
    change buf.toNat ≤ buf.toNat + 1841 ∧ buf.toNat + 1841 + 1 ≤ s.stackSp.toNat
    omega) w3
  have sc4 := sc3.step_storeU64 (by
    rw [u64_add_assoc, show (1840 : Ptr) + 2 = 1842 from rfl, off 1842 (by decide)]
    change buf.toNat ≤ buf.toNat + 1842 ∧ buf.toNat + 1842 + 8 ≤ s.stackSp.toNat
    omega) w4
  simp only [u64_add_assoc, UInt64.reduceAdd] at w6 w7 w8 w9 w10 w11 w12 w13 w14
  simp only [u64_add_assoc, UInt64.reduceAdd] at w15 w16 w17 w18 w19 w20 w21 w22
  have metasRun : writeMetasList (buf + 40) (takeoverBaseEntries s accs) s4 = .ok () s13 := by
    simp only [takeoverBaseEntries, writeMetasList, u64_add_assoc, UInt64.reduceAdd,
      bind_ok_iff, pure_ok_iff]
    exact ⟨(), s5, w5, (), s6, w6, (), s7, w7, (), s8, w8, (), s9, w9, (), s10, w10, (), s11, w11, (), s12,
      w12, (), s13, w13, True.intro, rfl⟩
  have infosRun : writeInfosList (buf + 440) (takeoverBaseViews s accs) s13 = .ok () s22 := by
    simp only [takeoverBaseViews, List.map_cons, List.map_nil, writeInfosList,
      u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
    exact ⟨(), s14, w14, (), s15, w15, (), s16, w16, (), s17, w17, (), s18, w18, (), s19, w19, (), s20, w20,
      (), s21, w21, (), s22, w22, True.intro, rfl⟩
  have baseWindows : ∀ a ∈ takeoverBaseViews s accs, AccWindow a := by
    intro a member
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp member
    exact windows k hk
  have mBound : (buf + 40).toNat + 16 * (takeoverBaseEntries s accs).length ≤ s.stackSp.toNat := by
    rw [off 40 (by decide)]
    change buf.toNat + 40 + 16 * 9 ≤ s.stackSp.toNat
    omega
  have iBound : (buf + 440).toNat + 56 * (takeoverBaseViews s accs).length ≤ s.stackSp.toNat := by
    rw [off 440 (by decide)]
    change buf.toNat + 440 + 56 * 9 ≤ s.stackSp.toNat
    omega
  have sc13 := sc4.step_writeMetasList ⟨by
    rw [off 40 (by decide)]
    change buf.toNat ≤ buf.toNat + 40
    omega, mBound⟩ metasRun
  have sc22 := sc13.step_writeInfosList ⟨by
    rw [off 440 (by decide)]
    change buf.toNat ≤ buf.toNat + 440
    omega, iBound⟩ hi baseWindows infosRun
  have b1840 := off 1840 (by decide)
  simp only [UInt64.reduceToNat] at b1840
  have payload4 : s4.mem (buf + 1840) = IxOp.liquidate := by
    cases w2
    cases w3
    cases w4
    simp only [u64_add_0, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16,
      SvmState.writeU8, u64_add_assoc, UInt64.reduceAdd]
    have ne (i : UInt64) (h : i ≠ 1840) : ((buf + 1840) == buf + i) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      exact h ((UInt64.add_right_inj buf).mp (beq_iff_eq.mp yes)).symm
    simp only [ne 1841 (by decide), ne 1842 (by decide), ne 1843 (by decide), ne 1844 (by decide),
      ne 1845 (by decide), ne 1846 (by decide), ne 1847 (by decide), ne 1848 (by decide),
      ne 1849 (by decide), Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  have ms := writeMetasList_ok_spec (takeoverBaseEntries s accs) (buf + 40) s4 s13
    (Nat.lt_of_le_of_lt (Nat.le_trans mBound hi) (by decide)) metasRun
  have mReady := MetasReady.of_write (Nat.le_trans mBound hi) metasRun
  have iSpec := writeInfosList_accMem_spec (Nat.le_trans iBound hi)
    baseWindows (sc13.agreeAccMem hi) infosRun
  have iReady : InfosReady s s22 (buf + 440) (takeoverBaseViews s accs) :=
    ⟨Nat.le_trans iBound hi, iSpec.2.2.2.2.2.2.1⟩
  have payload13 : s13.mem (buf + 1840) = s4.mem (buf + 1840) := by
    apply ms.2.2.2.2.2.2
    intro hit
    unfold inSpanNat at hit
    rw [off 40 (by decide), b1840] at hit
    change buf.toNat + 40 ≤ buf.toNat + 1840 ∧ buf.toNat + 1840 < buf.toNat + 40 + 16 * 9 at hit
    omega
  have payload22 : s22.mem (buf + 1840) = IxOp.liquidate := by
    have step : s22.mem (buf + 1840) = s13.mem (buf + 1840) := by
      apply iSpec.2.2.2.2.2.2.2
      intro hit
      unfold inSpanNat at hit
      rw [off 440 (by decide), b1840] at hit
      change buf.toNat + 440 ≤ buf.toNat + 1840 ∧ buf.toNat + 1840 < buf.toNat + 440 + 56 * 9 at hit
      omega
    exact step.trans (payload13.trans payload4)
  have mReady22 := mReady.preserve iSpec.2.2.2.2.2.2.2 (by
    intro x hx hy
    unfold inSpanNat at hx hy
    rw [off 40 (by decide)] at hx
    rw [off 440 (by decide)] at hy
    change buf.toNat + 40 ≤ x.toNat ∧ x.toNat < buf.toNat + 40 + 16 * 9 at hx
    change buf.toNat + 440 ≤ x.toNat ∧ x.toNat < buf.toNat + 440 + 56 * 9 at hy
    omega)
  exact ⟨buf, s22, bound, bg, sc22, mReady22, iReady, payload22, bn, run⟩

theorem takeover_liquidate_payload_wire_core
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState} {trails : List AccountView}
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ perc ⟨buf + 1840, 10⟩
        (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (takeoverBaseViews s accs ++ trails) ∧
      SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1840) = IxOp.liquidate ∧
      buf.toNat + 1928 = s.stackSp.toNat := by
  obtain ⟨buf, s22, _, bg, sc22, mReady22, iReady, payload22, bn, run⟩ :=
    takeover_liquidate_prefix room hi windows run
  have lengthE : (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))).length =
      9 + count.toNat := by
    simp only [List.length_append, List.length_map, takeoverBaseEntries, List.length_cons,
      List.length_nil, trailLength]
  have lengthV : (takeoverBaseViews s accs ++ trails).length = 9 + count.toNat := by
    simp only [List.length_append, takeoverBaseViews, List.length_map, List.length_cons,
      List.length_nil, trailLength]
  have castLength : UInt64.ofNat (9 + count.toNat) = 9 + count := by
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
    rfl
  have finish {v : SvmState} (scV : CpiScratchFrame buf s.stackSp s v)
      (mf : MetasReady v (buf + 40)
        (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))))
      (ifinal : InfosReady s v (buf + 440) (takeoverBaseViews s accs ++ trails))
      (payV : v.mem (buf + 1840) = IxOp.liquidate)
      (run : (do
        writeInstruction buf perc.keyPtr (buf + 40) (9 + count) (buf + 1840) 10
        let seed ← writePvPdaSeeds (buf + 1856) vk bump
        let rc ← sysInvokeSignedC buf (buf + 440) (9 + count) seed 1
        SolanaM.require (rc == 0) rc) v = .ok () t) :
      ∃ u, CpiInvokeSpec s u ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩
        perc ⟨buf + 1840, 10⟩
        (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (takeoverBaseViews s accs ++ trails) ∧
        SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ u t ∧
        CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1840) = IxOp.liquidate ∧
        buf.toNat + 1928 = s.stackSp.toNat := by
    obtain ⟨_, w, hdrRun, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨seed, u, seeds, tail⟩ := (bind_ok_iff ..).mp run
    obtain ⟨wire, ok, scU, payU⟩ := vault_trail_finish (budget := 1928) (infoBase := 440)
      (payOff := 1840) (payLen := 10) (seedOff := 1856) (maxTotal := 25)
      bg scV mf ifinal (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by rw [lengthE, castLength]) (by rw [lengthV, castLength]) hdrRun seeds tail
    exact ⟨u, wire, ok, scU, payU.trans payV, bn⟩
  by_cases positive : 0 < count
  · simp only [positive, ite_true] at run
    obtain ⟨_, v, trailRun, run⟩ := (bind_ok_iff ..).mp run
    simp only [u64_add_assoc, UInt64.reduceAdd] at trailRun
    obtain ⟨mf, ifinal, scV, payV⟩ := vault_trail_loop (budget := 1928) (infoBase := 440)
      (mOff := 184) (iOff := 944) (payOff := 1840) (nBase := 9) (maxTrail := 16)
      bg sc22 mReady22 iReady
      (by simp [takeoverBaseEntries]) (by simp [takeoverBaseViews]) (by decide) trailing
      (by simpa only [UInt64.reduceToNat, Nat.zero_add] using trailLength)
      rfl rfl (by decide) (by decide) (by decide) trailPath trailRun
    obtain ⟨u, wire⟩ := finish scV mf ifinal ((payV (buf + 1840) (Nat.le_refl _)).trans payload22) run
    exact ⟨buf, u, wire⟩
  · simp only [positive, ite_false] at run
    have zero : count.toNat = 0 := by
      have := UInt64.not_lt.mp positive
      have bound : count.toNat ≤ 0 := UInt64.le_iff_toNat_le.mp this
      omega
    have empty : trails = [] := List.eq_nil_of_length_eq_zero (trailLength.trans zero)
    obtain ⟨u, wire⟩ := finish sc22 (by simpa only [empty, List.map_nil, List.append_nil] using mReady22)
      (by simpa only [empty, List.append_nil] using iReady) payload22 run
    exact ⟨buf, u, wire⟩

/-- Successful liquidation marshals the base accounts and all sixteen possible trailing accounts. -/
theorem takeover_liquidate_wire
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState} {trails : List AccountView}
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ perc ⟨buf + 1840, 10⟩
        (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (takeoverBaseViews s accs ++ trails) ∧
      SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u := by
  obtain ⟨buf, u, wire, ok, sc, _, _⟩ :=
    takeover_liquidate_payload_wire_core room hi windows trailing trailLength trailPath run
  exact ⟨buf, u, wire, ok, sc⟩

/-- A prepared liquidation includes every trailing account in its original-slot binding. -/
theorem takeover_liquidate_original_call_of_wire {ι : Type} {L : OriginalSlotLayout ι}
    {s u t : SvmState} {buf seed count : Ptr} {perc : AccountView}
    {dex mkt victim fee mint dv tok pfl auth : AccountView} {trail : List AccountView}
    (wire : CpiInvokeSpec s u ⟨buf, buf + 440, 9 + count, seed, 1⟩ perc ⟨buf + 1840, 10⟩
      ([(dex, 1, 0), (mkt, 1, 0), (victim, 1, 0), (fee, 1, 0), (mint, 0, 0),
        (dv, 1, 0), (tok, 0, 0), (pfl, 1, 0), (auth, 0, 1)] ++
          trail.map (fun a => (a, 0, 0)))
      ([dex, mkt, victim, fee, mint, dv, tok, pfl, auth] ++ trail))
    (baseSlots : ∀ a ∈ [dex, mkt, victim, fee, mint, dv, tok, pfl, auth],
      ∃ i, a = L.slotPtr i)
    (trailSlots : ∀ a ∈ trail, ∃ i, a = L.slotPtr i)
    (ok : SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, seed, 1⟩ u t)
    (direct : cpiModeOf u ((⟨buf, buf + 440, 9 + count, seed, 1⟩ : CpiCallArgs).inv u) = .direct)
    (bounded : CpiTxReallocBounded L u.cpiHandler) :
    OriginalSlotCall L ⟨buf, buf + 440, 9 + count, seed, 1⟩ u t := by
  apply originalSlot_call_of_wire wire _ ok direct bounded
  intro a member
  rcases List.mem_append.mp member with base | trailing
  · exact baseSlots a base
  · exact trailSlots a trailing

/-- The actual liquidation call binds its base and trailing infos to the entry layout. -/
theorem takeover_liquidate_original_call {ι : Type} {L : OriginalSlotLayout ι}
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState} {trails : List AccountView}
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (trailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i)
    (direct : ∀ call u, SignedCpiCallSpec call u t → cpiModeOf u (call.inv u) = .direct)
    (bounded : CpiTxReallocBounded L s.cpiHandler)
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    ∃ buf u,
      OriginalSlotCall L ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ u t ∧
      MemStackOr s u (fun _ => False) ∧ CpiScratchFrame buf s.stackSp s u := by
  have window {a : AccountView} (slot : ∃ i, a = L.slotPtr i) : AccWindow a := by
    obtain ⟨i, rfl⟩ := slot
    refine ⟨L.above i, ?_⟩
    have := L.fits i
    omega
  obtain ⟨buf, u, wire, ok, scratch⟩ := takeover_liquidate_wire room hi
    (fun k hk => window (slots k hk)) trailing trailLength trailPath run
  refine ⟨buf, u, originalSlot_call_of_wire wire ?_ ok (direct _ _ ok)
    (scratch.handler ▸ bounded), ?_, scratch⟩
  · intro a member
    rcases List.mem_append.mp member with base | extra
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp base
      exact slots k hk
    · exact trailSlots a extra
  · intro x outside
    apply wire.above x
    have above : STACK_MEM_HI.toNat ≤ x.toNat :=
      Nat.le_of_not_gt (fun low => outside (Or.inl low))
    omega

/-- The actual fee sweep composes with liquidation and the final counter writes. -/
theorem takeover_liquidate_deposit_counter_capacity {ι : Type} {L : OriginalSlotLayout ι}
    {first : CpiCallArgs} {s0 s1 s2 s3 t : SvmState} (vault : ι)
    {perc : AccountView} {accs vk : Ptr} {amount : UInt64} {bump : UInt8}
    (liquidate : OriginalSlotCall L first s0 s1)
    (scratch : MemStackOr s1 s2 (fun _ => False))
    (room : 1209 ≤ s2.stackSp.toNat) (hi : s2.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      ∃ i, s2.readU64 (accs + k) = L.slotPtr i)
    (direct : ∀ call u, SignedCpiCallSpec call u s3 → cpiModeOf u (call.inv u) = .direct)
    (bounded : CpiTxReallocBounded L s2.cpiHandler)
    (deposit : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s2 = .ok () s3)
    (counter : MemStackOr s3 t (inSpan (L.dataPtr vault + PvOff.totalTakeoverFees) 16))
    (before : L.Capacity s0) : L.Capacity t := by
  obtain ⟨buf, u, sweep, prep, _⟩ := takeover_deposit_original_call room hi slots direct bounded deposit
  have between : MemStackOr s1 u (fun _ => False) :=
    (scratch.trans prep).weaken (fun _ hit => hit.elim id id)
  exact takeover_two_cpis_counter_capacity vault liquidate sweep between counter before

/-- Caller-owned vault ledger words survive both original-slot calls and the counter suffix. -/
theorem takeover_two_cpis_counter_ledger_reads {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {first second : CpiCallArgs} {s0 s1 s2 s3 t : SvmState} (vault : ι)
    (env1 : CpiAgaveStrict progId s0.cpiHandler) (env2 : CpiAgaveStrict progId s2.cpiHandler)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (before : L.Capacity s0)
    (owner : readPubkey s0 (L.ownerPtr vault) = progId)
    (span : SpanValid (L.dataPtr vault) PvOff.size)
    (counter : MemStackOr s3 t (inSpan (L.dataPtr vault + PvOff.totalTakeoverFees) 16))
    (size : PvOff.size.toNat ≤ L.capacity vault) :
    t.readU32 (L.dataPtr vault + PvOff.magic) = s0.readU32 (L.dataPtr vault + PvOff.magic) ∧
    t.readU64 (L.dataPtr vault + PvOff.totalShares) = s0.readU64 (L.dataPtr vault + PvOff.totalShares) ∧
    t.readU64 (L.dataPtr vault + PvOff.withdrawDelaySlots) =
      s0.readU64 (L.dataPtr vault + PvOff.withdrawDelaySlots) ∧
    t.readU64 (L.dataPtr vault + PvOff.totalPendingShares) =
      s0.readU64 (L.dataPtr vault + PvOff.totalPendingShares) := by
  have frame := takeover_two_cpis_owned_frame vault env1 env2 call1 call2 scratch before owner
  have data (x : Ptr) (hit : inSpan (L.dataPtr vault) PvOff.size x) : s3.mem x = s0.mem x := by
    have dp := L.dataPtr_toNat vault
    have lp := L.lamportsPtr_toNat vault
    apply frame x
    · unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
      unfold inSpan at hit
      rw [dp] at hit
      change _ ≤ _ ∧ _ < _ + (304 : Nat) at hit
      change 304 ≤ L.origLen vault + 10240 at size
      omega
    · intro lamport
      unfold inSpan at hit lamport
      rw [dp] at hit
      rw [lp] at lamport
      change _ ≤ _ ∧ _ < _ + (304 : Nat) at hit
      change _ ≤ _ ∧ _ < _ + (8 : Nat) at lamport
      omega
  have read32 : s3.readU32 (L.dataPtr vault + PvOff.magic) =
      s0.readU32 (L.dataPtr vault + PvOff.magic) := by
    apply readU32_eq_of_memEqRange (span.field_noWrap (by decide)).2.1
    intro x hit
    exact data x (span.inSpan_sub (by decide) hit)
  have read64 (off : UInt64) (fit : off.toNat + 8 ≤ PvOff.size.toNat) :
      s3.readU64 (L.dataPtr vault + off) = s0.readU64 (L.dataPtr vault + off) := by
    apply readU64_eq_of_memEqRange (span.field_noWrap fit).2.1
    intro x hit
    exact data x (span.inSpan_sub fit hit)
  obtain ⟨magic, total, delay, pending⟩ := takeover_counter_ledger_reads vault span counter
  exact ⟨magic.trans read32, total.trans (read64 _ (by decide)),
    delay.trans (read64 _ (by decide)), pending.trans (read64 _ (by decide))⟩

/-- The thirteen fixed views are retained with their original parse and cursor witnesses. -/
structure TakeoverEntry (input : Ptr) (s : SvmState)
    (vault pfl perc fee victim : AccountView) where
  count : UInt64
  slice : LeanSVM.ByteSlice
  program : Ptr
  (amm dex market mint dexVault token auth feed : AccountView)
  parsed : Input.parseIxOnly input s = .ok (count, vault, slice, program) s
  enough : 13 ≤ count ∧ 9 ≤ slice.len
  cursor0 : AccountView.nextCursor vault s = .ok amm s
  cursor1 : AccountView.nextCursor amm s = .ok dex s
  cursor2 : AccountView.nextCursor dex s = .ok market s
  cursor3 : AccountView.nextCursor market s = .ok victim s
  cursor4 : AccountView.nextCursor victim s = .ok fee s
  cursor5 : AccountView.nextCursor fee s = .ok mint s
  cursor6 : AccountView.nextCursor mint s = .ok dexVault s
  cursor7 : AccountView.nextCursor dexVault s = .ok token s
  cursor8 : AccountView.nextCursor token s = .ok pfl s
  cursor9 : AccountView.nextCursor pfl s = .ok auth s
  cursor10 : AccountView.nextCursor auth s = .ok perc s
  cursor11 : AccountView.nextCursor perc s = .ok feed s
  markers : ∀ a ∈ [vault, amm, dex, market, victim, fee, mint, dexVault, token, pfl, auth, perc, feed],
    s.readU8 a = ABI.nonDupMarker
  owner : readPubkey s vault.ownerPtr = readPubkey s program
  size : s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size
  magic : s.readU32 (vault.dataPtr + PvOff.magic) = MAGIC_PVAULT

/-- Exact stack preparation of the seven-account fee sweep. -/
def takeoverSweepAccounts (dex pfl auth fee mint dexVault token : AccountView) : SolanaM Ptr := do
  let accs ← stackAlloc 56
  storeU64 accs 0 dex
  storeU64 accs 8 pfl
  storeU64 accs 16 auth
  storeU64 accs 24 fee
  storeU64 accs 32 mint
  storeU64 accs 40 dexVault
  storeU64 accs 48 token
  pure accs

/-- Sweep preparation preserves account memory and spends precisely its stack allocation budget. -/
theorem takeover_sweep_accounts_stack {dex pfl auth fee mint dexVault token accs : AccountView}
    {s t : SvmState} (room : 56 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : takeoverSweepAccounts dex pfl auth fee mint dexVault token s = .ok accs t) :
    MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t 56 ∧
      ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => t.readU64 (accs + k)) =
        [dex, pfl, auth, fee, mint, dexVault, token] := by
  unfold takeoverSweepAccounts at run
  svm_symexec run
  refine ⟨?_, hstack, ?_⟩
  · svm_frame_close
  · rw [hret]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals svm_pres_close

/-- Shared phase decomposition including runtime CPI config and market size. -/
theorem takeover_handler_commit_phases_core {input : Ptr} {s t : SvmState}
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
      s0.cpiHandler = s.cpiHandler ∧ s0.linkedCalleeProgs = s.linkedCalleeProgs ∧
      s.readU64 (entry.market + ABI.accDataLenOffset) = MktOff.size ∧
      cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s0 = .ok () s1 ∧
      pvCheckTakeoverFee fee victim.dataPtr mid gap preFee preRaw s1 = .ok postFee s2 ∧
      ((postFee > preFee ∧ ∃ accs7 u,
        takeoverSweepAccounts entry.dex pfl entry.auth fee entry.mint entry.dexVault entry.token s2 =
          .ok accs7 u ∧
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 u =
          .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) ∧
      (do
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
        SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s3 = .ok () t := by
  haveI : ∀ d mid i, SvmPeel.PureOp (pvLegRawByMid d mid i) :=
    fun d mid i => ⟨Percolator.Verify.TypedVaultAmmRewards.pure_pvLegRawByMid d mid i⟩
  unfold handleVaultTakeoverLiquidate at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, pvPubkeyIsZero]
  let entry : TakeoverEntry input s vault vaultPfl percProg vaultFeeTok victimPfl := {
    count := n
    slice := ix
    program := progId
    amm := ammCtx
    dex := dex
    market := mkt
    mint := mint
    dexVault := dexVault
    token := tokProg
    auth := vaultAuthPda
    feed := feedAcc
    parsed := hparse
    enough := hreq
    cursor0 := hcursor
    cursor1 := hcursor_1
    cursor2 := hcursor_2
    cursor3 := hcursor_3
    cursor4 := hcursor_4
    cursor5 := hcursor_5
    cursor6 := hcursor_6
    cursor7 := hcursor_7
    cursor8 := hcursor_8
    cursor9 := hcursor_9
    cursor10 := hcursor_10
    cursor11 := hcursor_11
    markers := by
      intro a member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals assumption
    owner := hreq_14
    size := hreq_15
    magic := hreq_16 }
  obtain ⟨gap, g, gapRun, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨gapHandler, gapLinked⟩ := takeover_spot_config_core (by omega) hi gapRun
  have gapEffects := takeover_spot_stack (by omega) hi gapRun
  have gapFrame := gapEffects.1
  have gapStack := gapEffects.2
  svm_symexec +split run
  all_goals
    have prefixStack : MathSpecs.StackStep s g₁₀ 200 := by
      have low := gapStack.1
      have high := gapStack.2
      have low' := hstack.1
      have high' := hstack.2
      constructor
      · omega
      · omega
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
    split at run
    · rename_i gained
      obtain ⟨accs7, w, alloc, run⟩ := (bind_ok_iff ..).mp run
      try dsimp only at run
      obtain ⟨_, w1, p1, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w2, p2, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w3, p3, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w4, p4, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w5, p5, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w6, p6, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w7, p7, run⟩ := (bind_ok_iff ..).mp run
      have prep : takeoverSweepAccounts dex vaultPfl vaultAuthPda vaultFeeTok mint dexVault tokProg s2 =
          .ok accs7 w7 := by
        simp only [takeoverSweepAccounts, bind_ok_iff, pure_ok_iff]
        exact ⟨accs7, w, alloc, (), w1, p1, (), w2, p2, (), w3, p3, (), w4, p4,
          (), w5, p5, (), w6, p6, (), w7, p7, rfl, rfl⟩
      obtain ⟨_, s3, sweep, finish⟩ := (bind_ok_iff ..).mp run
      refine ⟨vault, vaultPfl, percProg, vaultFeeTok, victimPfl, _, _, _, _, _, _, gap, _, _, _,
        postFee, _, s1, s2, s3, entry, rfl, prefixStack, trailing, pointers,
        ?_, ?_, ?_, ?_, liquidate, feeRun, ?_, ?_⟩
      · svm_frame_close
      · simp only [*]
        exact gapHandler
      · simp only [*]
        exact gapLinked
      · assumption
      · exact Or.inl ⟨gained, accs7, _, prep, sweep⟩
      · simp only [gained, ite_true]
        exact finish
    · rename_i noGain
      refine ⟨vault, vaultPfl, percProg, vaultFeeTok, victimPfl, _, _, _, _, _, _, gap, _, _, _,
        postFee, _, s1, s2, s2, entry, rfl, prefixStack, trailing, pointers,
        ?_, ?_, ?_, ?_, liquidate, feeRun, ?_, ?_⟩
      · svm_frame_close
      · simp only [*]
        exact gapHandler
      · simp only [*]
        exact gapLinked
      · assumption
      · exact Or.inr ⟨noGain, rfl⟩
      · simp only [noGain, ite_false]
        exact run

/-- Successful takeover execution separates both CPI phases from the counter suffix. -/
theorem takeover_handler_execution_phases {input : Ptr} {s t : SvmState}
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
      cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s0 = .ok () s1 ∧
      pvCheckTakeoverFee fee victim.dataPtr mid gap preFee preRaw s1 = .ok postFee s2 ∧
      ((postFee > preFee ∧ ∃ accs7 u,
        takeoverSweepAccounts entry.dex pfl entry.auth fee entry.mint entry.dexVault entry.token s2 =
          .ok accs7 u ∧
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 u =
          .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) ∧
      (do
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
        SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s3 = .ok () t := by
  obtain ⟨vault, pfl, perc, fee, victim, trail, accs, qty, vk, count, mid, gap, preFee, preRaw,
    bump, postFee, s0, s1, s2, s3, entry, h1, h2, h3, h4, h5, _, _, _, h6, h7, h8, h9⟩ :=
    takeover_handler_commit_phases_core room hi run
  exact ⟨vault, pfl, perc, fee, victim, trail, accs, qty, vk, count, mid, gap, preFee, preRaw,
    bump, postFee, s0, s1, s2, s3, entry, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- The realized-fee check changes only stack scratch and spends at most eight bytes. -/
theorem takeover_fee_check_stack {fee : AccountView} {victim mid gap preFee preRaw postFee : Ptr}
    {s t : SvmState} (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvCheckTakeoverFee fee victim mid gap preFee preRaw s = .ok postFee t) :
    MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t 8 := by
  haveI : ∀ d mid i, SvmPeel.PureOp (pvLegRawByMid d mid i) :=
    fun d mid i => ⟨Percolator.Verify.TypedVaultAmmRewards.pure_pvLegRawByMid d mid i⟩
  unfold pvCheckTakeoverFee pvTakeoverFeeCovers at run
  svm_symexec run
  refine ⟨?_, hstack.mono (by decide)⟩
  svm_frame_close

/-- Reverting the compiled takeover handler rolls back its CPI and counter effects. -/
theorem vault_compiled_takeover_reverted_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {error : UInt64} {post : SvmState}
    (run : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId handleVaultTakeoverLiquidate metas signers ix hCpi) := by
  unfold executeChainTxnWithCpi
  dsimp only
  rw [run]
  exact inv

/-- Dispatch composition, with the successful takeover refinement stated explicitly. -/
theorem vault_compiled_nonliquidity_preserves_of_takeover {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (takeover : ∀ t, handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t →
      VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t))
    (opcode : byteArrayRead ix 0 ≠ 2 ∧ byteArrayRead ix 0 ≠ 3)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  by_cases short : ix.size = 0
  · rw [vault_compiled_invalid_eq bounds (Or.inl short)]
    exact inv
  by_cases op4 : byteArrayRead ix 0 = 4
  · have nonempty : 0 < ix.size := by omega
    have parsed :=
      (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
    have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, op4] at read
    unfold executeChainTxnWithCpi
    dsimp only
    cases run : PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix progId hCpi) with
    | err error post => exact inv
    | ok result t =>
      cases result
      exact takeover t (vault_dispatch_takeover_run parsed read run)
  · exact vault_compiled_nontrading_preserves bounds env (Or.inr ⟨opcode.1, opcode.2, op4⟩) inv

end Percolator.Verify.TypedShareLedgerVaultTakeover

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerVaultTakeover."
