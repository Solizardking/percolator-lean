import Percolator.Verify.AbstractRewardAccountCpiInputs

/-!
Native settlement postconditions (`WsettleNative`, `SettlePostNative`) and constructive CPI
proposal / committed-window readback for SPL burn and native wSOL sink settlement.
-/
namespace Percolator.Verify.AbstractRewardAccountNativePost

open LeanSVM LeanSVM.Input LeanSVM.Verify
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardClaimTail Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardAccountCpiInputs

/-- Settlement data and stack writes, plus the two native lamport words. -/
def WsettleNative (cfg ep esc tm sink : AccountView) (x : Ptr) : Prop :=
  Wsettle cfg ep esc tm sink x ∨ Sp (esc + 72) 8 x ∨ Sp (sink + 72) 8 x

/-- Exact native settlement accounting, token movement, lamport movement, and memory frame. -/
def SettlePostNative (cfg ep esc tm sink : AccountView) (t u : SvmState) : Prop :=
  u.readU8 (ep.dataPtr + EpochOff.settled) = 1 ∧
  (u.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat =
    epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat ∧
  (u.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat = 0 ∧
  (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      ((t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat -
        epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat ∧
  (u.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)).toNat =
    min (2 ^ 64 - 1) ((t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)).toNat +
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)).toNat =
    min (2 ^ 64 - 1) ((t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)).toNat +
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat =
    nextReserveRateNat (t.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat ∧
  u.readU64 (ep.dataPtr + EpochOff.claimedQuote) = t.readU64 (ep.dataPtr + EpochOff.claimedQuote) ∧
  u.readU64 (ep.dataPtr + EpochOff.claimedBids) = t.readU64 (ep.dataPtr + EpochOff.claimedBids) ∧
  u.readU64 (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) =
    t.readU64 (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) - t.readU64 (ep.dataPtr + EpochOff.totalBids) ∧
  u.readU64 (sink.dataPtr + SPL_TOKEN_AMOUNT_OFF) =
    t.readU64 (sink.dataPtr + SPL_TOKEN_AMOUNT_OFF) + t.readU64 (ep.dataPtr + EpochOff.totalBids) ∧
  u.readU64 (esc + 72) = t.readU64 (esc + 72) - t.readU64 (ep.dataPtr + EpochOff.totalBids) ∧
  u.readU64 (sink + 72) = t.readU64 (sink + 72) + t.readU64 (ep.dataPtr + EpochOff.totalBids) ∧
  (∀ x, ¬ WsettleNative cfg ep esc tm sink x → u.mem x = t.mem x)

/-- Logs do not affect native settlement accounting or its write footprint. -/
theorem SettlePostNative.logs {cfg ep esc tm sink : AccountView} {s t : SvmState}
    {logs : List String} (post : SettlePostNative cfg ep esc tm sink s t) :
    SettlePostNative cfg ep esc tm sink s { t with logs := logs } := post

/-- The native frame permits each old settlement write. -/
theorem WsettleNative.of_settle {cfg ep esc tm sink : AccountView} {x : Ptr}
    (inside : Wsettle cfg ep esc tm sink x) : WsettleNative cfg ep esc tm sink x :=
  Or.inl inside

/-- Four disjoint eight-byte words sufficient for native transfer readback. -/
structure NativeSinkWordGeometry (src dst : CpiAccountInfo) : Prop where
  sourceAmount : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64
  sinkAmount : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64
  sourceLamports : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64
  sinkLamports : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64
  amounts : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8
  sourceSource : spansDisjoint (src.dataPtr + 64) 8 src.lamportsPtr 8
  sourceSink : spansDisjoint (src.dataPtr + 64) 8 dst.lamportsPtr 8
  sinkSource : spansDisjoint (dst.dataPtr + 64) 8 src.lamportsPtr 8
  sinkSink : spansDisjoint (dst.dataPtr + 64) 8 dst.lamportsPtr 8
  lamports : spansDisjoint src.lamportsPtr 8 dst.lamportsPtr 8

/-- With disjoint serialized words, the native proposal debits the original lamport balance. -/
theorem nativeSink_proposal_debit {mem : UInt64 → UInt8} {src dst : CpiAccountInfo} {amount : UInt64}
    (srcFits : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64) (dstFits : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (lamportsFit : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64) (destLamportsFit : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (srcSeparate : spansDisjoint (src.dataPtr + 64) 8 src.lamportsPtr 8)
    (dstSeparate : spansDisjoint (dst.dataPtr + 64) 8 src.lamportsPtr 8)
    (lamportsSeparate : spansDisjoint dst.lamportsPtr 8 src.lamportsPtr 8) :
    memReadU64 (settlementNativeSinkMem mem src dst amount) src.lamportsPtr =
      memReadU64 mem src.lamportsPtr - amount := by
  unfold settlementNativeSinkMem sinkTokenMem
  rw [memReadU64_writeU64_disjoint _ _ _ _ destLamportsFit lamportsFit lamportsSeparate,
    memReadU64_writeU64_same, memReadU64_writeU64_disjoint _ _ _ _ dstFits lamportsFit dstSeparate,
    memReadU64_writeU64_disjoint _ _ _ _ srcFits lamportsFit srcSeparate]

/-- Exact source-token debit in the native proposal. -/
theorem nativeSink_proposal_sourceAmount {mem : UInt64 → UInt8} {src dst : CpiAccountInfo}
    {amount : UInt64} (g : NativeSinkWordGeometry src dst) :
    memReadU64 (settlementNativeSinkMem mem src dst amount) (src.dataPtr + 64) =
      memReadU64 mem (src.dataPtr + 64) - amount := by
  unfold settlementNativeSinkMem sinkTokenMem
  rw [memReadU64_writeU64_disjoint _ _ _ _ g.sinkLamports g.sourceAmount (spansDisjoint_symm g.sourceSink),
    memReadU64_writeU64_disjoint _ _ _ _ g.sourceLamports g.sourceAmount (spansDisjoint_symm g.sourceSource),
    memReadU64_writeU64_disjoint _ _ _ _ g.sinkAmount g.sourceAmount (spansDisjoint_symm g.amounts),
    memReadU64_writeU64_same]

/-- Exact destination-token credit in the native proposal. -/
theorem nativeSink_proposal_sinkAmount {mem : UInt64 → UInt8} {src dst : CpiAccountInfo}
    {amount : UInt64} (g : NativeSinkWordGeometry src dst) :
    memReadU64 (settlementNativeSinkMem mem src dst amount) (dst.dataPtr + 64) =
      memReadU64 mem (dst.dataPtr + 64) + amount := by
  unfold settlementNativeSinkMem sinkTokenMem
  rw [memReadU64_writeU64_disjoint _ _ _ _ g.sinkLamports g.sinkAmount (spansDisjoint_symm g.sinkSink),
    memReadU64_writeU64_disjoint _ _ _ _ g.sourceLamports g.sinkAmount (spansDisjoint_symm g.sinkSource),
    memReadU64_writeU64_same, memReadU64_writeU64_disjoint _ _ _ _ g.sourceAmount g.sinkAmount g.amounts]

/-- Exact destination-lamport credit in the native proposal. -/
theorem nativeSink_proposal_credit {mem : UInt64 → UInt8} {src dst : CpiAccountInfo}
    {amount : UInt64} (g : NativeSinkWordGeometry src dst) :
    memReadU64 (settlementNativeSinkMem mem src dst amount) dst.lamportsPtr =
      memReadU64 mem dst.lamportsPtr + amount := by
  unfold settlementNativeSinkMem sinkTokenMem
  rw [memReadU64_writeU64_same,
    memReadU64_writeU64_disjoint _ _ _ _ g.sinkAmount g.sinkLamports g.sinkSink,
    memReadU64_writeU64_disjoint _ _ _ _ g.sourceAmount g.sinkLamports g.sourceSink]

/-- Committed writable-window coverage gives exact lamport readback from the proposal. -/
theorem settlementCpiPost_lamports {s : SvmState} {inv : CpiInvocation}
    {proposed : UInt64 → UInt8} {p : Ptr} (fits : p.toNat + 8 ≤ 2 ^ 64)
    (covered : ∀ x, inSpanNat p 8 x →
      ((inv.infos.filterMap (cpiWriteWindowOf s.mem proposed inv · (cpiModeOf s inv))).any
        (·.contains x)) = true) :
    (settlementCpiPost s inv proposed).readU64 p = memReadU64 proposed p := by
  change (settlementCpiPost s inv proposed).readU64 p = ({ SvmState.empty with mem := proposed } : SvmState).readU64 p
  refine readU64_eq_of_mem_agree fits fun x inside => ?_
  change (if _ then proposed x else s.mem x) = proposed x
  rw [covered x inside]
  rfl

/-- Constructive SPL burn execution with exact committed escrow and mint-supply debits. -/
theorem burn_syscall_exact_balances {s : SvmState} {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {inv : CpiInvocation} {src mint auth : CpiAccountInfo} {amount : UInt64}
    (handler : s.cpiHandler = defaultCpiHandler) (input : BurnCpiInput s.mem inv src mint auth amount)
    (runtime : SettlementCpiRuntimeInput s ixPtr infosPtr infosLen seedsPtr seedsLen inv
      (settlementBurnMem s.mem src mint amount))
    (sourceFits : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (supplyFits : (mint.dataPtr + 36).toNat + 8 ≤ 2 ^ 64)
    (separate : spansDisjoint (mint.dataPtr + 36) 8 (src.dataPtr + 64) 8)
    (covered : ∀ p ∈ [src.dataPtr + 64, mint.dataPtr + 36], ∀ x, inSpanNat p 8 x →
      ((inv.infos.filterMap (cpiWriteWindowOf s.mem (settlementBurnMem s.mem src mint amount)
        inv · (cpiModeOf s inv))).any (·.contains x)) = true) :
    let post := settlementCpiPost s inv (settlementBurnMem s.mem src mint amount)
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 post ∧
      post.readU64 (src.dataPtr + 64) = memReadU64 s.mem (src.dataPtr + 64) - amount ∧
      post.readU64 (mint.dataPtr + 36) = memReadU64 s.mem (mint.dataPtr + 36) - amount := by
  refine ⟨settlementBurn_syscall_succeeds handler input runtime, ?_, ?_⟩
  · rw [settlementCpiPost_lamports sourceFits (covered _ (by simp))]
    unfold settlementBurnMem
    rw [memReadU64_writeU64_disjoint _ _ _ _ supplyFits sourceFits separate, memReadU64_writeU64_same]
  · rw [settlementCpiPost_lamports supplyFits (covered _ (by simp))]
    unfold settlementBurnMem
    rw [memReadU64_writeU64_same]

/-- Successful native CPI execution with all four exact committed balance changes. -/
theorem nativeSink_syscall_exact_balances {s : SvmState} {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {inv : CpiInvocation} {src mint dst auth : CpiAccountInfo} {amount : UInt64}
    (handler : s.cpiHandler = defaultCpiHandler) (input : SinkCpiInput s.mem inv src mint dst auth amount)
    (native : memReadU32 s.mem (src.dataPtr + 109) ≠ 0)
    (runtime : SettlementCpiRuntimeInput s ixPtr infosPtr infosLen seedsPtr seedsLen inv
      (settlementNativeSinkMem s.mem src dst amount))
    (g : NativeSinkWordGeometry src dst)
    (covered : ∀ p ∈ [src.dataPtr + 64, dst.dataPtr + 64, src.lamportsPtr, dst.lamportsPtr],
      ∀ x, inSpanNat p 8 x →
        ((inv.infos.filterMap (cpiWriteWindowOf s.mem (settlementNativeSinkMem s.mem src dst amount)
          inv · (cpiModeOf s inv))).any (·.contains x)) = true) :
    let post := settlementCpiPost s inv (settlementNativeSinkMem s.mem src dst amount)
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 post ∧
      post.readU64 (src.dataPtr + 64) = memReadU64 s.mem (src.dataPtr + 64) - amount ∧
      post.readU64 (dst.dataPtr + 64) = memReadU64 s.mem (dst.dataPtr + 64) + amount ∧
      post.readU64 src.lamportsPtr = memReadU64 s.mem src.lamportsPtr - amount ∧
      post.readU64 dst.lamportsPtr = memReadU64 s.mem dst.lamportsPtr + amount :=
  ⟨settlementNativeSink_syscall_succeeds handler input native runtime,
    (settlementCpiPost_lamports g.sourceAmount (covered _ (by simp))).trans (nativeSink_proposal_sourceAmount g),
    (settlementCpiPost_lamports g.sinkAmount (covered _ (by simp))).trans (nativeSink_proposal_sinkAmount g),
    (settlementCpiPost_lamports g.sourceLamports (covered _ (by simp))).trans
      (nativeSink_proposal_debit g.sourceAmount g.sinkAmount g.sourceLamports g.sinkLamports
        g.sourceSource g.sinkSource (spansDisjoint_symm g.lamports)),
    (settlementCpiPost_lamports g.sinkLamports (covered _ (by simp))).trans (nativeSink_proposal_credit g)⟩

end Percolator.Verify.AbstractRewardAccountNativePost

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardAccountNativePost."
