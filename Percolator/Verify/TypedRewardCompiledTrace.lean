import Percolator.Verify.TypedRewardTraceInv

/-!
Compiled initialization, settlement, and claim accounting discharge.

Settlement preserves epoch accounting words using its actual stores, independently of the
coarse whole-account footprint. Trace constructors contain no accounting-effect certificates.
Start and bid effect extraction remains open, so the trace currently covers initialization,
settlement, claims, transaction rollback, slot ticks, and unsolicited SPL donations.
-/
namespace Percolator.Verify.TypedRewardCompiledTrace

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedReduceOnlyForwardStep
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardModuleSpecs
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedReduceOnlyForward
open Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardClaimTail

/-- The actual handler selected by the compiled five-opcode dispatcher. -/
def compiledHandler (op : UInt8) (input : Ptr) : SolanaM Unit :=
  if op == 0 then handleInitReward input
  else if op == 1 then handleStartEpoch input
  else if op == 2 then handleSubmitBid input
  else if op == 3 then handleSettleEpoch input
  else if op == 4 then handleClaimQuote input
  else SolanaM.fail PErr.invalidInstruction

theorem dispatch_eq_compiledHandler {input : Ptr} {s : SvmState} {cfg : AccountView}
    {op : UInt8} (entry : DispatchAt input s cfg op) :
    RewardModule.dispatch input s = compiledHandler op input s := by
  unfold RewardModule.dispatch
  simp only [Bind.bind, SolanaM.bind, entry.parse]
  simp [SolanaM.require, entry.len, loadU8, rawLoadU8, SolanaM.pure,
    entry.op, compiledHandler]

theorem compiled_init_iff {input : Ptr} {s t : SvmState} {cfg : AccountView}
    (entry : DispatchAt input s cfg 0) :
    RewardModule.dispatch input s = .ok () t ↔ handleInitReward input s = .ok () t := by
  rw [dispatch_eq_compiledHandler entry]
  rfl

theorem compiled_start_iff {input : Ptr} {s t : SvmState} {cfg : AccountView}
    (entry : DispatchAt input s cfg 1) :
    RewardModule.dispatch input s = .ok () t ↔ handleStartEpoch input s = .ok () t := by
  rw [dispatch_eq_compiledHandler entry]
  rfl

theorem compiled_bid_iff {input : Ptr} {s t : SvmState} {cfg : AccountView}
    (entry : DispatchAt input s cfg 2) :
    RewardModule.dispatch input s = .ok () t ↔ handleSubmitBid input s = .ok () t := by
  rw [dispatch_eq_compiledHandler entry]
  rfl

theorem compiled_settle_iff {input : Ptr} {s t : SvmState} {cfg : AccountView}
    (entry : DispatchAt input s cfg 3) :
    RewardModule.dispatch input s = .ok () t ↔ handleSettleEpoch input s = .ok () t := by
  rw [dispatch_eq_compiledHandler entry]
  rfl

theorem compiled_claim_iff {input : Ptr} {s t : SvmState} {cfg : AccountView}
    (entry : DispatchAt input s cfg 4) :
    RewardModule.dispatch input s = .ok () t ↔ handleClaimQuote input s = .ok () t := by
  rw [dispatch_eq_compiledHandler entry]
  rfl

/-- Address conditions used by the existing initialization stamp theorem. -/
structure InitGeometry (cfg perc dex mkt : AccountView) : Prop where
  room : cfg.dataPtr.toNat + 400 < 2 ^ 64
  percDisjoint : spansDisjoint cfg.dataPtr 400 perc.keyPtr 32
  dexDisjoint : spansDisjoint cfg.dataPtr 400 dex.keyPtr 32
  mktDisjoint : spansDisjoint cfg.dataPtr 400 mkt.keyPtr 32
  percAccount : ACC_MEM_LO.toNat ≤ perc.keyPtr.toNat
  dexAccount : ACC_MEM_LO.toNat ≤ dex.keyPtr.toNat
  mktAccount : ACC_MEM_LO.toNat ≤ mkt.keyPtr.toNat
  percFits : perc.keyPtr.toNat + 32 ≤ 2 ^ 64
  dexFits : dex.keyPtr.toNat + 32 ≤ 2 ^ 64
  mktFits : mkt.keyPtr.toNat + 32 ≤ 2 ^ 64

/-- Initialization's three accounting zeros are derived from the compiled handler stamp. -/
theorem initStamp_effect {s t : SvmState} {l : Layout}
    {dex mkt perc pda qm : AccountView} {ix : LeanSVM.ByteSlice}
    (stamp : InitStamp s t l.cfg dex mkt perc pda qm ix)
    (geo : InitGeometry l.cfg perc dex mkt) : InitEffect l t := by
  rcases stamp with ⟨_, _, _, _, _, _, _, _, _, stamp⟩
  have fields := stamp geo.room geo.percDisjoint geo.dexDisjoint geo.mktDisjoint
    geo.percAccount geo.dexAccount geo.mktAccount geo.percFits geo.dexFits geo.mktFits
  rcases fields with ⟨_, _, _, _, _, _, active, rollover, pending, _, _⟩
  exact ⟨active, rollover, pending⟩

/-- Fresh initialization supplies the invariant, without assuming any accounting postcondition. -/
theorem compiled_init_establishes_inv {input : Ptr} {s t : SvmState} {l : Layout}
    (entry : DispatchAt input s l.cfg 0)
    (room : StackRoom s 144)
    (run : RewardModule.dispatch input s = .ok () t) :
    s.readU32 (l.cfg.dataPtr + 0) = 0 ∧
      ∃ dex mkt perc pda qm ix,
        ix = entry.ix ∧ InitStamp s t l.cfg dex mkt perc pda qm ix ∧
        (InitGeometry l.cfg perc dex mkt → RewardTraceInv l.init t) := by
  have handler := (compiled_init_iff entry).mp run
  obtain ⟨n, cfg, dex, mkt, perc, pda, qm, pid, ix, parse, _, _, _, fresh, stamp⟩ :=
    rewardModule_init_pins_authorities input s t room.1 room.2 handler
  have same := entry.parse.symm.trans parse
  cases same
  exact ⟨fresh, dex, mkt, perc, pda, qm, entry.ix, rfl, stamp,
    fun geo => init_preserves (initStamp_effect stamp geo)⟩

/-- An already initialized cfg cannot produce a successful opcode-zero dispatch. -/
theorem compiled_init_rejects_initialized {input : Ptr} {s : SvmState} {l : Layout}
    (entry : DispatchAt input s l.cfg 0) (room : StackRoom s 144)
    (initialized : s.readU32 (l.cfg.dataPtr + 0) ≠ 0) :
    ∃ code failed, RewardModule.dispatch input s = .err code failed := by
  cases run : RewardModule.dispatch input s with
  | ok value t =>
    cases value
    exact (initialized (compiled_init_establishes_inv entry room run).1).elim
  | err code failed => exact ⟨code, failed, rfl⟩

/-- Transaction rollback retains the original invariant even when execution changed a failed state. -/
theorem compiled_revert_preserves_inv {input : Ptr} {s failed : SvmState} {l : Layout}
    {code : UInt64} (h : RewardTraceInv l s)
    (run : RewardModule.dispatch input s = .err code failed) :
    RewardChainStep l s l s ∧ RewardTraceInv l s :=
  ⟨.revert input code run, rewardChainStep_preserves_inv h (.revert input code run)⟩

theorem compiled_initialized_preserves_inv {input : Ptr} {s : SvmState} {l : Layout}
    (h : RewardTraceInv l s) (entry : DispatchAt input s l.cfg 0) (room : StackRoom s 144)
    (initialized : s.readU32 (l.cfg.dataPtr + 0) ≠ 0) :
    ∃ code failed, RewardModule.dispatch input s = .err code failed ∧ RewardTraceInv l s := by
  obtain ⟨code, failed, run⟩ := compiled_init_rejects_initialized entry room initialized
  exact ⟨code, failed, run, (compiled_revert_preserves_inv h run).2⟩

/-- Invalid opcodes reject and are the identity after transaction rollback. -/
theorem compiled_invalid_preserves_inv {input : Ptr} {s : SvmState} {l : Layout}
    {n : UInt64} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (h : RewardTraceInv l s)
    (parse : parseIxOnly input s = .ok (n, l.cfg, ix, pid) s)
    (len : decide (ix.len ≥ 1) = true) (op : 5 ≤ (s.readU8 ix.ptr).toNat) :
    RewardModule.dispatch input s = .err PErr.invalidInstruction s ∧ RewardTraceInv l s := by
  have run := reward_dispatch_rejects_ge_five parse len op
  exact ⟨run, (compiled_revert_preserves_inv h run).2⟩

/-- A read lies outside the possible write footprint and does not wrap. -/
structure ReadOutside (W : Ptr → Prop) (p : Ptr) (size : Nat) : Prop where
  fits : p.toNat + size ≤ 2 ^ 64
  disjoint : ∀ x, Sp p size x → ¬ W x

theorem ReadOutside.read64 {W : Ptr → Prop} {p : Ptr} {s t : SvmState}
    (geo : ReadOutside W p 8) (frame : ∀ x, ¬ W x → t.mem x = s.mem x) :
    t.readU64 p = s.readU64 p :=
  readU64_eq_of_mem_agree geo.fits fun x hx => frame x (geo.disjoint x hx)

/-- Pre-state address separation for every field represented by `readEpoch`. -/
structure EpochReadsOutside (W : Ptr → Prop) (ep : AccountView) (rs : List AccountView) : Prop where
  pot : ReadOutside W (ep.dataPtr + EpochOff.quotePot) 8
  total : ReadOutside W (ep.dataPtr + EpochOff.totalBids) 8
  virt : ReadOutside W (ep.dataPtr + EpochOff.virtBids) 8
  paid : ReadOutside W (ep.dataPtr + EpochOff.quotePaid) 8
  claimedBids : ReadOutside W (ep.dataPtr + EpochOff.claimedBids) 8
  claimedQuote : ReadOutside W (ep.dataPtr + EpochOff.claimedQuote) 8
  receipts : ∀ r ∈ rs, ReadOutside W (r.dataPtr + BidOff.amount) 8

theorem EpochReadsOutside.epoch_eq {W : Ptr → Prop} {ep : AccountView}
    {rs : List AccountView} {s t : SvmState} (geo : EpochReadsOutside W ep rs)
    (frame : ∀ x, ¬ W x → t.mem x = s.mem x) : readEpoch t ep rs = readEpoch s ep rs := by
  have receipts : rs.map (fun r => (t.readU64 (r.dataPtr + BidOff.amount)).toNat) =
      rs.map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat) := by
    apply List.map_congr_left
    intro r hr
    rw [(geo.receipts r hr).read64 frame]
  unfold readEpoch
  rw [geo.pot.read64 frame, geo.total.read64 frame, geo.virt.read64 frame,
    geo.paid.read64 frame, geo.claimedBids.read64 frame, geo.claimedQuote.read64 frame, receipts]

/-- The two ranges of epoch accounting words that settlement never writes. -/
abbrev PreservedEpochField (off : UInt64) : Prop :=
  (48 ≤ off.toNat ∧ off.toNat + 8 ≤ 72) ∨ (96 ≤ off.toNat ∧ off.toNat + 8 ≤ 112)

theorem settleWrites_preserves_epoch_field (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState) (W : Ptr → Prop)
    (qPot qp tot _virt r off : UInt64)
    (field : (48 ≤ off.toNat ∧ off.toNat + 8 ≤ 72) ∨
      (96 ≤ off.toNat ∧ off.toNat + 8 ≤ 112))
    (hFrW1 : FrW t z1 (fun x => W x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hWep : ∀ x, Sp ep.dataPtr 112 x → ¬ W x) :
    (settleWrites cfg ep t z1 qPot qp tot r).readU64 (ep.dataPtr + off) =
    t.readU64 (ep.dataPtr + off) :=
  settlePostEpWord cfg ep esc tm tp au sink G t z1 W qPot qp tot r off
    (by omega) (by omega) (by omega) hFrW1 hWep

/-- The handler's epoch stores preserve the pot, virtual and real bids, and both claim counters. -/
def FineSettlePost (cfg ep esc tm sink : AccountView) (s t : SvmState) : Prop :=
  SettlePost cfg ep esc tm sink s t ∧
    ∀ off, PreservedEpochField off →
      t.readU64 (ep.dataPtr + off) = s.readU64 (ep.dataPtr + off)

theorem settleTail2_succeeds_fine (cfg ep esc tm tp au sink : AccountView)
    (epId qPot tot virt qp : UInt64) (t z : SvmState) (W : Ptr → Prop)
    (G : GeoS cfg ep au esc tm tp sink) (hFr : FrW t z W)
    (hWsub : ∀ x, W x → Wsettle cfg ep esc tm sink x)
    (hWcfg : ∀ x, Sp cfg.dataPtr 400 x → ¬ W x)
    (hWep : ∀ x, Sp ep.dataPtr 112 x → ¬ W x)
    (room8 : StackRoom z 8)
    (hQp : qPot = t.readU64 (ep.dataPtr + EpochOff.quotePot))
    (hTot : tot = t.readU64 (ep.dataPtr + EpochOff.totalBids))
    (hVirt : virt = t.readU64 (ep.dataPtr + EpochOff.virtBids))
    (hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hLe : qp.toNat ≤ qPot.toNat)
    (hVirt3 : virt.toNat + 3 < 2 ^ 64)
    (rollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (qPot.toNat - qp.toNat) < 2 ^ 64)
    (pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat < 2 ^ 64) :
    ∃ u, settleTail2 cfg ep epId qPot tot virt qp z = .ok () u ∧
      FineSettlePost cfg ep esc tm sink t u :=
  settleTail2_succeeds_fine_core cfg ep esc tm tp au sink epId qPot tot virt qp t z W G hFr hWsub
    hWcfg hWep room8 hQp hTot hVirt hqp hLe hVirt3 rollFit pendFit

theorem settleSink_finish_fine (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t w : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink) (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hw : FrW t w (fun x => x.toNat < STACK_MEM_HI.toNat ∨
      transferBalanceWrites esc sink x) ∧ StackRoom w 8) :
    ∃ u, settleTail2 cfg ep (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r w = .ok () u ∧
      FineSettlePost cfg ep esc tm sink t u :=
  settleSink_finish_fine_core n cfg ep esc tm tp au sink t w G I r hrNat hw

theorem settleSink_succeeds_fine (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z2 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta t z2) (hRoom2 : StackRoom z2 457)
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hbN : t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0)
    (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) :
    ∃ u, settleSinkProg n cfg ep esc tm tp au sink
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧
      FineSettlePost cfg ep esc tm sink t u :=
  settleSink_succeeds_fine_core n cfg ep esc tm tp au sink t z2 G I hFrW2 hMetaT2 hRoom2 htotN hbN r hrNat

theorem settleBurn_succeeds_fine (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z2 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta t z2) (hRoom2 : StackRoom z2 457)
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hb : t.readU8 (cfg.dataPtr + RewOff.burnMode) = 0)
    (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) :
    ∃ u, settleBurnProg cfg ep esc tm tp au
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧
      FineSettlePost cfg ep esc tm sink t u :=
  settleBurn_succeeds_fine_core n cfg ep esc tm tp au sink t z2 G I hFrW2 hMetaT2 hRoom2 htotN hb r hrNat

theorem settleZero_succeeds_fine (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z1 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hRoom1 : StackRoom z1 8)
    (htot0 : (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat = 0) :
    ∃ u, settleTail2 cfg ep
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) 0 z1 = .ok () u ∧
      FineSettlePost cfg ep esc tm sink t u :=
  settleZero_succeeds_fine_core n cfg ep esc tm tp au sink t z1 G I hFrW1 hRoom1 htot0

theorem settleMid_succeeds_fine (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z1 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMeta1 : TailMeta t z1) (hRoom1 : StackRoom z1 8) (hRoom465 : StackRoom z1 465) :
    ∃ u, settleMid n cfg ep esc tm tp au z1 = .ok () u ∧
      FineSettlePost cfg ep esc tm sink t u :=
  settleMid_succeeds_fine_core n cfg ep esc tm tp au sink t z1 G I hFrW1 hMeta1 hRoom1 hRoom465

theorem settleTail_succeeds_fine (n : UInt64) (cfg ep esc tm tp au sink : AccountView) (t : SvmState)
    (G : GeoS cfg ep au esc tm tp sink) (I : SettleIn t n cfg ep esc tm tp au sink) :
    ∃ u, settleTail n cfg ep esc tm tp au t = .ok () u ∧ FineSettlePost cfg ep esc tm sink t u :=
  settleTail_succeeds_fine_core n cfg ep esc tm tp au sink t G I

theorem handleSettleEpoch_exists_fine {input : Ptr} {s : SvmState} {n : UInt64}
    {cfg ep au esc tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok esc s)
    (c4 : AccountView.nextCursor esc s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s n cfg ep au esc tm tp pid)
    (geo : GeoS cfg ep au esc tm tp sink) (inputs : SettleIn s n cfg ep esc tm tp au sink) :
    ∃ u, RewardModule.handleSettleEpoch input s = .ok () u ∧ FineSettlePost cfg ep esc tm sink s u ∧
      WritesWithinAt (Wsettle cfg ep esc tm sink) (RewardModule.handleSettleEpoch input) s :=
  handleSettleEpoch_exists_fine_core parse c1 c2 c3 c4 c5 guards geo inputs

structure SettleAccountGeometry (l : Layout) (ep tm sink : AccountView) : Prop where
  quote : ReadOutside (Wsettle l.cfg ep l.targetEscrow tm sink)
    (l.quoteVault.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
  receipts : ∀ r ∈ l.activeReceipts,
    ReadOutside (Wsettle l.cfg ep l.targetEscrow tm sink) (r.dataPtr + BidOff.amount) 8
  oldData : ∀ p ∈ l.settledEpochs, EpochReadsOutside (Wsettle l.cfg ep l.targetEscrow tm sink) p.1 p.2
  oldFlags : ∀ p ∈ l.settledEpochs,
    ReadOutside (Wsettle l.cfg ep l.targetEscrow tm sink) (p.1.dataPtr + EpochOff.settled) 1

theorem SettleAccountGeometry.frame {l : Layout} {ep tm sink : AccountView} {s t : SvmState}
    (geo : SettleAccountGeometry l ep tm sink)
    (post : FineSettlePost l.cfg ep l.targetEscrow tm sink s t) :
    SettleFrame l ep s t := by
  have frame := post.1.2.2.2.2.2.2.2.2.2.2
  constructor
  · constructor
    · intro p hp
      exact (geo.oldData p hp).epoch_eq frame
    · intro p hp
      have flag := geo.oldFlags p hp
      exact frame _ (flag.disjoint _ ⟨Nat.le_refl _, by omega⟩)
  · exact geo.quote.read64 frame
  · exact post.2 _ (by decide)
  · exact post.2 _ (by decide)
  · exact post.2 _ (by decide)
  · intro r hr
    exact (geo.receipts r hr).read64 frame

/-- Successful compiled settlement discharges its accounting frame from actual handler stores. -/
theorem compiled_settle_discharge {input : Ptr} {s t : SvmState} {l : Layout}
    {ep au tm tp sink : AccountView}
    (h : RewardTraceInv l s) (entry : DispatchAt input s l.cfg 3)
    (active : l.activeEpoch = some ep)
    (c1 : AccountView.nextCursor l.cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok l.targetEscrow s)
    (c4 : AccountView.nextCursor l.targetEscrow s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s entry.n l.cfg ep au l.targetEscrow tm tp entry.pid)
    (geo : GeoS l.cfg ep au l.targetEscrow tm tp sink)
    (layout : SettleAccountGeometry l ep tm sink)
    (ready : SettleReady s entry.n l.cfg ep l.targetEscrow tm tp au sink)
    (run : RewardModule.dispatch input s = .ok () t) :
    SettlePost l.cfg ep l.targetEscrow tm sink s t ∧
      RewardChainStep l s (l.settle ep) t ∧ RewardTraceInv (l.settle ep) t := by
  obtain ⟨u, handler, post, _⟩ := handleSettleEpoch_exists_fine entry.parse c1 c2 c3 c4 c5
    guards geo (ready.to_inputs h active)
  have eq := handler.symm.trans ((compiled_settle_iff entry).mp run)
  cases eq
  have step : RewardChainStep l s (l.settle ep) t :=
    .settle input entry run active post.1 (layout.frame post)
  exact ⟨post.1, step, rewardChainStep_preserves_inv h step⟩

/-- Claim writes only receipt closure, accounting counters, stack, and token balances. -/
def Wclaim (cfg ep rc bd qv dt : AccountView) (x : Ptr) : Prop :=
  x.toNat < STACK_MEM_HI.toNat ∨ Wepoch cfg ep rc bd x ∨ transferBalanceWrites qv dt x

theorem claimTail_succeeds_framed (cfg ep rc bd au qv dt qm tp : AccountView)
    (epId totBids bidAmt payout : UInt64) (t : SvmState) (G : Geo cfg ep rc bd au qv dt qm tp)
    (hLam : (t.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (t.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (sw : SweepIn t cfg ep totBids bidAmt payout)
    (room : 0 < payout.toNat → StackRoom t 449) (hp : 0 < payout.toNat → PosIn t cfg ep au qv dt qm tp payout) :
    ∃ u, claimTail cfg ep rc bd au qv dt qm tp epId totBids bidAmt payout t = .ok () u ∧
      TailPost cfg ep rc bd qv dt t u totBids bidAmt payout ∧ FrW t u (Wclaim cfg ep rc bd qv dt) :=
  claimTail_succeeds_mem cfg ep rc bd au qv dt qm tp epId totBids bidAmt payout t G hLam sw room hp

theorem handleClaimQuote_exists_framed {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {cfg ep rc bd au qv dt qm tp : AccountView}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (h0 : cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3)
    (h4 : au = accPtr ACC_MEM_LO accs 4) (h5 : qv = accPtr ACC_MEM_LO accs 5)
    (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) cfg ep rc bd au qv dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen))
    (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat + (s.readU64 (rc + ABI.accLamportsOffset)).toNat <
      2 ^ 64)
    (sw0 : ¬ (0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat ∧
        0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
      SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) 0)
    (fit : 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat + (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat <
        2 ^ 64 ∧ floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
          (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat <
          2 ^ 64)
    (swPos : ∀ r : UInt64, 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) r)
    (pos : ∀ r : UInt64, 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      0 < r.toNat → PosIn s cfg ep au qv dt qm tp r) :
    ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧ ClaimPost cfg ep rc bd qv dt s u ∧
      FrW s u (Wclaim cfg ep rc bd qv dt) :=
  handleClaimQuote_exists_mem valid len h0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam sw0 fit swPos pos

theorem handleClaimQuote_exists_from_inv_framed {l : Layout} {s : SvmState} (h : RewardTraceInv l s)
    {ep rc bd au dt qm tp : AccountView} {rs : List AccountView}
    (epoch : (ep, rs) ∈ l.settledEpochs) (receipt : rc ∈ rs)
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (h0 : l.cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3)
    (h4 : au = accPtr ACC_MEM_LO accs 4) (h5 : l.quoteVault = accPtr ACC_MEM_LO accs 5)
    (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) l.cfg ep rc bd au l.quoteVault dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen))
    (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (s.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (denomFit : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
      (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64)
    (credit : (splBalance s dt).toNat + (readEpoch s ep rs).payout
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat < 2 ^ 64)
    (spl0 : ConstructiveAuto.TransferInputsGeneral s tp l.quoteVault qm dt au 0
      (s.readU8 (l.cfg.dataPtr + RewOff.quoteDecimals)))
    (base : s.cpiBaselineMem = none) (linked : s.linkedCalleeProgs = [])
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey s l.cfg.keyPtr)
      (s.readU8 (l.cfg.dataPtr + RewOff.pdaBump))) s.callerProgramId = pubkeyToBytes (accKey s au))
    (off : ConcreteIsOffCurvePda (accKey s au)) :
    ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧ ClaimPost l.cfg ep rc bd l.quoteVault dt s u ∧
      FrW s u (Wclaim l.cfg ep rc bd l.quoteVault dt) :=
  handleClaimQuote_exists_from_inv_mem h epoch receipt valid len h0 h1 h2 h3 h4 h5 h6 h7 h8 G room
    lam denomFit credit spl0 base linked callerLen pda off


/-- Layout separation for the exact claim footprint, including all retained receipt amounts. -/
structure ClaimAccountGeometry (l : Layout) (ep rc bd dt : AccountView)
    (before after : List (AccountView × List AccountView)) (pre post : List AccountView) : Prop where
  split : l.settledEpochs = before ++ (ep, pre ++ rc :: post) :: after
  activeQuote : ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (l.cfg.dataPtr + RewOff.activeQuote) 8
  target : ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt)
    (l.targetEscrow.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8
  activeData : ∀ a, l.activeEpoch = some a →
    EpochReadsOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) a l.activeReceipts
  activeFlag : ∀ a, l.activeEpoch = some a →
    ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (a.dataPtr + EpochOff.settled) 1
  others : ∀ p ∈ before ++ after,
    EpochReadsOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) p.1 p.2
  flags : ∀ p ∈ before ++ after,
    ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (p.1.dataPtr + EpochOff.settled) 1
  pot : ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (ep.dataPtr + EpochOff.quotePot) 8
  total : ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (ep.dataPtr + EpochOff.totalBids) 8
  virt : ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (ep.dataPtr + EpochOff.virtBids) 8
  paid : ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (ep.dataPtr + EpochOff.quotePaid) 8
  flag : ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (ep.dataPtr + EpochOff.settled) 1
  receipts : ∀ r ∈ pre ++ post,
    ReadOutside (Wclaim l.cfg ep rc bd l.quoteVault dt) (r.dataPtr + BidOff.amount) 8

/-- Recover the accounting effect from the compiled tail postcondition and its byte frame. -/
theorem claimPost_effect {l : Layout} {ep rc bd dt : AccountView} {s t : SvmState}
    {before after : List (AccountView × List AccountView)} {pre post : List AccountView}
    (h : RewardTraceInv l s) (geo : ClaimAccountGeometry l ep rc bd dt before after pre post)
    (denomFit : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
      (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64)
    (result : ClaimPost l.cfg ep rc bd l.quoteVault dt s t)
    (frame : FrW s t (Wclaim l.cfg ep rc bd l.quoteVault dt)) :
    ∃ f : ClaimEffect l ep rc s t,
      f.layout = { l with settledEpochs := before ++ (ep, pre ++ post) :: after } := by
  let e := readEpoch s ep (pre ++ rc :: post)
  let b := (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
  have epoch : (ep, pre ++ rc :: post) ∈ l.settledEpochs := by
    rw [geo.split]
    exact List.mem_append_right _ List.mem_cons_self
  have receipt : rc ∈ pre ++ rc :: post := List.mem_append_right _ List.mem_cons_self
  have member : b ∈ e.unclaimed := List.mem_map_of_mem receipt
  have bounds := h.claim_bounds epoch member
  change e.claimedBids + b ≤ e.totalBids ∧ e.claimedQuote + e.payout b ≤ e.quotePaid ∧
    e.payout b ≤ (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat ∧
    e.payout b ≤ (splBalance s l.quoteVault).toNat at bounds
  have remaining := h.epoch_backing epoch
  change e.remaining ≤ (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat at remaining
  have payoutLt : e.payout b < 2 ^ 64 :=
    Nat.lt_of_le_of_lt bounds.2.2.2 (splBalance s l.quoteVault).toNat_lt
  let payout := UInt64.ofNat (e.payout b)
  have pay : payout.toNat = e.payout b := UInt64.toNat_ofNat_of_lt payoutLt
  have tail : TailPost l.cfg ep rc bd l.quoteVault dt s t
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)) (s.readU64 (rc.dataPtr + BidOff.amount)) payout := by
    by_cases positive : 0 < b ∧ 0 < e.totalBids
    · apply result.2.2.2.2.1 positive.1 positive.2
      rw [pay, u64_add_toNat_noWrap denomFit]
      unfold Epoch.payout batchPayoutNat floorMulDiv
      rw [ite_eq_right (by omega : e.totalBids + e.virtBids ≠ 0)]
      rfl
    · have zero : b = 0 := by
        have bound := bounds.1
        omega
      have payZero : payout = 0 := by
        apply UInt64.toNat_inj.mp
        rw [pay]
        simp [Epoch.payout, zero, batchPayoutNat]
      rw [payZero]
      exact result.2.2.2.2.2 positive
  rcases tail with ⟨closed, _, _, bids, claimed, _, pending, rollover, _, quotePos, quoteZero, _⟩
  have bidsFit : (s.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat + b < 2 ^ 64 :=
    Nat.lt_of_le_of_lt bounds.1 (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat_lt
  have bidsNat : (t.readU64 (ep.dataPtr + EpochOff.claimedBids)).toNat = e.claimedBids + b := by
    rw [bids, u64_add_toNat_noWrap bidsFit]
    rfl
  have claimedNat : (t.readU64 (ep.dataPtr + EpochOff.claimedQuote)).toNat =
      if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids then e.quotePaid
        else e.claimedQuote + e.payout b := by
    change _ = (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids then _ else _)
    change _ = e.claimedQuote + payout.toNat +
      (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids
        then e.quotePaid - (e.claimedQuote + payout.toNat) else 0) at claimed
    rw [pay] at claimed
    split
    · rename_i last
      rw [ite_eq_left last] at claimed
      have bound := bounds.2.1
      omega
    · rename_i last
      rw [ite_eq_right last] at claimed
      omega
  have amounts : (pre ++ post).map (fun r => (t.readU64 (r.dataPtr + BidOff.amount)).toNat) =
      (pre ++ post).map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat) := by
    apply List.map_congr_left
    intro r hr
    rw [(geo.receipts r hr).read64 frame]
  refine ⟨⟨before, after, pre, post, geo.split, geo.activeQuote.read64 frame,
    fun a ha => (geo.activeData a ha).epoch_eq frame, ?_, geo.target.read64 frame,
    fun p hp => (geo.others p hp).epoch_eq frame, ?_, ?_, ?_, closed, ?_, ?_, ?_⟩, rfl⟩
  · intro a ha
    have flag := geo.activeFlag a ha
    exact frame _ (flag.disjoint _ ⟨Nat.le_refl _, by omega⟩)
  · intro p hp
    have flag := geo.flags p hp
    exact frame _ (flag.disjoint _ ⟨Nat.le_refl _, by omega⟩)
  · unfold readEpoch Epoch.close
    rw [geo.pot.read64 frame, geo.total.read64 frame, geo.virt.read64 frame,
      geo.paid.read64 frame, bidsNat, claimedNat, amounts]
    rfl
  · exact (frame _ (geo.flag.disjoint _ ⟨Nat.le_refl _, by omega⟩)).trans (h.epochs _ epoch).2
  · by_cases positive : 0 < payout.toNat
    · have balance := (quotePos positive).1
      have debit : payout.toNat ≤ (splBalance s l.quoteVault).toNat := by
        rw [pay]
        exact bounds.2.2.2
      rw [balance, u64_sub_toNat_noWrap debit, pay]
      exact Nat.sub_add_cancel bounds.2.2.2
    · have zero : payout = 0 := UInt64.toNat_inj.mp (by
        change payout.toNat = 0
        omega)
      rw [(quoteZero zero).1]
      have p0 : e.payout b = 0 := by
        rw [← pay, zero]
        rfl
      change (splBalance s l.quoteVault).toNat + e.payout b = _
      rw [p0, Nat.add_zero]
  · change (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat + e.payout b +
      (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids then e.remaining - e.payout b else 0) = _
    change (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat =
      (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat -
        (payout.toNat + (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids
          then e.quotePaid - (e.claimedQuote + payout.toNat) else 0)) at pending
    rw [pay] at pending
    unfold Epoch.remaining at *
    simp only [← Nat.sub_sub] at pending
    by_cases last : 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids
    · rw [ite_eq_left last] at pending ⊢
      omega
    · rw [ite_eq_right last] at pending ⊢
      omega
  · change (t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat =
      (s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids then e.remaining - e.payout b else 0)
    change (t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat =
      (s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        (if 0 < e.totalBids ∧ e.claimedBids + b = e.totalBids
          then e.quotePaid - (e.claimedQuote + payout.toNat) else 0) at rollover
    rw [pay, ← Nat.sub_sub] at rollover
    exact rollover

/-- Serialized claim entry and pre-state runtime requirements, without an effect certificate. -/
structure CompiledClaimInput (s : SvmState) (l : Layout) (ep rc bd au dt qm tp : AccountView)
    (before after : List (AccountView × List AccountView)) (pre post : List AccountView) where
  accs : List SerializedAccSpec
  ixLen : UInt64
  valid : ValidSerializedInput s ACC_MEM_LO accs ixLen
  len : 9 ≤ accs.length
  h0 : l.cfg = accPtr ACC_MEM_LO accs 0
  h1 : ep = accPtr ACC_MEM_LO accs 1
  h2 : rc = accPtr ACC_MEM_LO accs 2
  h3 : bd = accPtr ACC_MEM_LO accs 3
  h4 : au = accPtr ACC_MEM_LO accs 4
  h5 : l.quoteVault = accPtr ACC_MEM_LO accs 5
  h6 : dt = accPtr ACC_MEM_LO accs 6
  h7 : qm = accPtr ACC_MEM_LO accs 7
  h8 : tp = accPtr ACC_MEM_LO accs 8
  G : ClaimGuards s (UInt64.ofNat accs.length) l.cfg ep rc bd au l.quoteVault dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen)
  room : StackRoom s 457
  lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (s.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64
  denomFit : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
      (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64
  credit : (splBalance s dt).toNat + (readEpoch s ep (pre ++ rc :: post)).payout
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat < 2 ^ 64
  spl0 : ConstructiveAuto.TransferInputsGeneral s tp l.quoteVault qm dt au 0
      (s.readU8 (l.cfg.dataPtr + RewOff.quoteDecimals))
  base : s.cpiBaselineMem = none
  linked : s.linkedCalleeProgs = []
  callerLen : s.callerProgramId.length = 32
  pda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey s l.cfg.keyPtr)
      (s.readU8 (l.cfg.dataPtr + RewOff.pdaBump))) s.callerProgramId = pubkeyToBytes (accKey s au)
  off : ConcreteIsOffCurvePda (accKey s au)
  entry : DispatchAt ACC_MEM_LO s l.cfg 4
  accounts : ClaimAccountGeometry l ep rc bd dt before after pre post

/-- Claim accounting is extracted from the successful compiled handler and its exact frame. -/
theorem compiled_claim_discharge {s t : SvmState} {l : Layout} {ep rc bd au dt qm tp : AccountView}
    {before after : List (AccountView × List AccountView)} {pre post : List AccountView}
    (h : RewardTraceInv l s) (inputs : CompiledClaimInput s l ep rc bd au dt qm tp before after pre post)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    RewardChainStep l s { l with settledEpochs := before ++ (ep, pre ++ post) :: after } t := by
  have epoch : (ep, pre ++ rc :: post) ∈ l.settledEpochs := by
    rw [inputs.accounts.split]
    exact List.mem_append_right _ List.mem_cons_self
  have receipt : rc ∈ pre ++ rc :: post := List.mem_append_right _ List.mem_cons_self
  obtain ⟨u, handler, postcondition, frame⟩ := handleClaimQuote_exists_from_inv_framed h epoch receipt
    inputs.valid inputs.len inputs.h0 inputs.h1 inputs.h2 inputs.h3 inputs.h4 inputs.h5 inputs.h6
    inputs.h7 inputs.h8 inputs.G inputs.room inputs.lam inputs.denomFit inputs.credit inputs.spl0
    inputs.base inputs.linked inputs.callerLen inputs.pda inputs.off
  have eq := handler.symm.trans ((compiled_claim_iff inputs.entry).mp run)
  cases eq
  obtain ⟨effect, layout⟩ := claimPost_effect h inputs.accounts inputs.denomFit postcondition frame
  rw [← layout]
  exact .claim ACC_MEM_LO inputs.entry run effect

/-- Account and runtime prerequisites for a settlement execution, with no accounting certificates. -/
structure CompiledSettleInput (input : Ptr) (s : SvmState) (l : Layout)
    (ep au tm tp sink : AccountView) where
  entry : DispatchAt input s l.cfg 3
  active : l.activeEpoch = some ep
  c1 : AccountView.nextCursor l.cfg s = .ok ep s
  c2 : AccountView.nextCursor ep s = .ok au s
  c3 : AccountView.nextCursor au s = .ok l.targetEscrow s
  c4 : AccountView.nextCursor l.targetEscrow s = .ok tm s
  c5 : AccountView.nextCursor tm s = .ok tp s
  guards : SettleGuards s entry.n l.cfg ep au l.targetEscrow tm tp entry.pid
  geometry : GeoS l.cfg ep au l.targetEscrow tm tp sink
  accounts : SettleAccountGeometry l ep tm sink
  ready : SettleReady s entry.n l.cfg ep l.targetEscrow tm tp au sink

/-- Compiled initialization, settlement, claims, rollback, slot ticks, and SPL donations.
Start and bid execution extraction remains to be added to this relation. -/
inductive CompiledRewardStep : Layout → SvmState → Layout → SvmState → Prop
  | init {input : Ptr} {s t : SvmState} {l : Layout}
      (entry : DispatchAt input s l.cfg 0) (room : StackRoom s 144)
      (accounts : ∀ dex mkt perc pda qm ix, InitStamp s t l.cfg dex mkt perc pda qm ix →
        InitGeometry l.cfg perc dex mkt)
      (run : RewardModule.dispatch input s = .ok () t) : CompiledRewardStep l s l.init t
  | settle {input : Ptr} {s t : SvmState} {l : Layout} {ep au tm tp sink : AccountView}
      (inputs : CompiledSettleInput input s l ep au tm tp sink)
      (run : RewardModule.dispatch input s = .ok () t) : CompiledRewardStep l s (l.settle ep) t
  | claim {s t : SvmState} {l : Layout} {ep rc bd au dt qm tp : AccountView}
      {before after : List (AccountView × List AccountView)} {pre post : List AccountView}
      (inputs : CompiledClaimInput s l ep rc bd au dt qm tp before after pre post)
      (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
      CompiledRewardStep l s { l with settledEpochs := before ++ (ep, pre ++ post) :: after } t
  | revert {l : Layout} {s failed : SvmState} (input : Ptr) (code : UInt64)
      (run : RewardModule.dispatch input s = .err code failed) : CompiledRewardStep l s l s
  | slot (l : Layout) (s : SvmState) (next : UInt64) (mono : s.slot ≤ next) :
      CompiledRewardStep l s l { s with slot := next }
  | donation {l : Layout} {s t : SvmState} (increase : Donation l s t) : CompiledRewardStep l s l t

inductive CompiledRewardTrace : Layout → SvmState → Layout → SvmState → Prop
  | refl (l : Layout) (s : SvmState) : CompiledRewardTrace l s l s
  | step {l₀ l₁ l₂ : Layout} {s t u : SvmState} :
      CompiledRewardTrace l₀ s l₁ t → CompiledRewardStep l₁ t l₂ u → CompiledRewardTrace l₀ s l₂ u

theorem compiledRewardStep_to_chain {l l' : Layout} {s t : SvmState}
    (h : RewardTraceInv l s) (step : CompiledRewardStep l s l' t) : RewardChainStep l s l' t := by
  cases step with
  | init entry room accounts run =>
    obtain ⟨_, dex, mkt, perc, pda, qm, ix, _, stamp, _⟩ :=
      compiled_init_establishes_inv entry room run
    exact .init _ entry run (initStamp_effect stamp (accounts dex mkt perc pda qm ix stamp))
  | settle inputs run =>
    exact (compiled_settle_discharge h inputs.entry inputs.active inputs.c1 inputs.c2 inputs.c3
      inputs.c4 inputs.c5 inputs.guards inputs.geometry inputs.accounts inputs.ready run).2.1
  | claim inputs run => exact compiled_claim_discharge h inputs run
  | revert input code run => exact .revert input code run
  | slot next mono => exact .slot _ _ _ (by assumption)
  | donation increase => exact .donation increase

theorem compiledRewardTrace_to_chain {l₀ l : Layout} {s₀ s : SvmState}
    (h0 : RewardTraceInv l₀ s₀) (trace : CompiledRewardTrace l₀ s₀ l s) :
    RewardChainTrace l₀ s₀ l s := by
  induction trace with
  | refl => exact .refl _ _
  | step trace step ih =>
    have previous := ih h0
    exact previous.step (compiledRewardStep_to_chain (rewardChainTrace_preserves_inv h0 previous) step)

theorem compiledRewardTrace_preserves_inv {l₀ l : Layout} {s₀ s : SvmState}
    (h0 : RewardTraceInv l₀ s₀) (trace : CompiledRewardTrace l₀ s₀ l s) : RewardTraceInv l s :=
  rewardChainTrace_preserves_inv h0 (compiledRewardTrace_to_chain h0 trace)

theorem compiled_reward_claimQuote_liveness {l₀ l : Layout} {start s : SvmState}
    (h0 : RewardTraceInv l₀ start) (trace : CompiledRewardTrace l₀ start l s)
    {ep rc bd au dt qm tp : AccountView} {rs : List AccountView}
    (epoch : (ep, rs) ∈ l.settledEpochs) (receipt : rc ∈ rs)
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (a0 : l.cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3)
    (h4 : au = accPtr ACC_MEM_LO accs 4) (h5 : l.quoteVault = accPtr ACC_MEM_LO accs 5)
    (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) l.cfg ep rc bd au l.quoteVault dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen))
    (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat +
      (s.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (denomFit : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
      (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64)
    (credit : (splBalance s dt).toNat + (readEpoch s ep rs).payout
      (s.readU64 (rc.dataPtr + BidOff.amount)).toNat < 2 ^ 64)
    (spl0 : ConstructiveAuto.TransferInputsGeneral s tp l.quoteVault qm dt au 0
      (s.readU8 (l.cfg.dataPtr + RewOff.quoteDecimals)))
    (base : s.cpiBaselineMem = none) (linked : s.linkedCalleeProgs = [])
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey s l.cfg.keyPtr)
      (s.readU8 (l.cfg.dataPtr + RewOff.pdaBump))) s.callerProgramId = pubkeyToBytes (accKey s au))
    (off : ConcreteIsOffCurvePda (accKey s au))
    (ixLenPos : 1 ≤ ixLen) (opcode : s.readU8 (afterAccsPtr ACC_MEM_LO accs + 8) = 4) :
    ∃ u, RewardModule.dispatch ACC_MEM_LO s = .ok () u ∧
      ClaimPost l.cfg ep rc bd l.quoteVault dt s u := by
  have h := compiledRewardTrace_preserves_inv h0 trace
  apply reward_claimQuote_dispatch_exists valid ixLenPos opcode
  exact handleClaimQuote_exists_from_inv h epoch receipt valid len a0 h1 h2 h3 h4 h5 h6 h7 h8
    G room lam denomFit credit spl0 base linked callerLen pda off


theorem compiled_reward_settleEpoch_liveness {l₀ l : Layout} {start s : SvmState}
    (h0 : RewardTraceInv l₀ start) (trace : CompiledRewardTrace l₀ start l s)
    {input : Ptr} {n : UInt64} {ep au tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (active : l.activeEpoch = some ep)
    (parse : parseIxOnly input s = .ok (n, l.cfg, ix, pid) s)
    (c1 : AccountView.nextCursor l.cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok l.targetEscrow s)
    (c4 : AccountView.nextCursor l.targetEscrow s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s n l.cfg ep au l.targetEscrow tm tp pid)
    (geo : GeoS l.cfg ep au l.targetEscrow tm tp sink)
    (ready : SettleReady s n l.cfg ep l.targetEscrow tm tp au sink)
    (len : decide (ix.len ≥ 1) = true) (op : s.readU8 ix.ptr = 3) :
    ∃ u, RewardModule.dispatch input s = .ok () u ∧
      SettlePost l.cfg ep l.targetEscrow tm sink s u := by
  have h := compiledRewardTrace_preserves_inv h0 trace
  obtain ⟨u, run, post, _⟩ := reward_settleEpoch_dispatch_exists parse c1 c2 c3 c4 c5 guards geo
    (ready.to_inputs h active) len op
  exact ⟨u, run, post⟩


private theorem compiledWitness_initial : RewardTraceInv traceWitnessLayout traceWitnessBefore := by
  constructor
  · decide +kernel
  · intro ep hep
    have eq : ep = settleWitnessAccount 1 := Option.some.inj hep.symm
    subst ep
    decide +kernel
  · intro ep hep
    have eq : ep = settleWitnessAccount 1 := Option.some.inj hep.symm
    subst ep
    decide +kernel
  · intro ep hep
    have eq : ep = settleWitnessAccount 1 := Option.some.inj hep.symm
    subst ep
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro hn
    cases hn
  · intro p hp
    cases hp
  · decide +kernel

private theorem compiledWitness_skip_step {a b c : Ptr} {n : UInt64}
    (nz : n ≠ 0) (next : AccountView.nextCursor a traceWitnessBefore = .ok b traceWitnessBefore)
    (rest : skipAccounts b (n - 1) traceWitnessBefore = .ok c traceWitnessBefore) :
    skipAccounts a n traceWitnessBefore = .ok c traceWitnessBefore := by
  rw [skipAccounts, dite_eq_right nz, bind_ok_iff]
  exact ⟨b, traceWitnessBefore, next, rest⟩

private theorem compiledWitness_parse :
    parseIxOnly ACC_MEM_LO traceWitnessBefore =
      .ok (6, settleWitnessAccount 0, ⟨settleWitnessAccount 6 + 8, 1⟩,
        settleWitnessAccount 6 + 9) traceWitnessBefore := by
  have skip : skipAccounts (settleWitnessAccount 0) 6 traceWitnessBefore =
      .ok (settleWitnessAccount 6) traceWitnessBefore := by
    apply compiledWitness_skip_step (b := settleWitnessAccount 1) (by decide +kernel) (by rfl)
    apply compiledWitness_skip_step (b := settleWitnessAccount 2) (by decide +kernel) (by rfl)
    apply compiledWitness_skip_step (b := settleWitnessAccount 3) (by decide +kernel) (by rfl)
    apply compiledWitness_skip_step (b := settleWitnessAccount 4) (by decide +kernel) (by rfl)
    apply compiledWitness_skip_step (b := settleWitnessAccount 5) (by decide +kernel) (by rfl)
    apply compiledWitness_skip_step (b := settleWitnessAccount 6) (by decide +kernel) (by rfl)
    rw [skipAccounts, dite_eq_left (by decide +kernel)]
    rfl
  unfold parseIxOnly
  rw [bind_ok_iff]
  refine ⟨6, traceWitnessBefore, rfl, ?_⟩
  rw [bind_ok_iff]
  exact ⟨settleWitnessAccount 6, traceWitnessBefore, skip, rfl⟩

private theorem compiledWitness_ready :
    SettleReady traceWitnessBefore 6 (settleWitnessAccount 0) (settleWitnessAccount 1)
      (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 5)
      (settleWitnessAccount 2) (settleWitnessAccount 6) := by
  have zero : (traceWitnessBefore.readU64
      ((settleWitnessAccount 1).dataPtr + EpochOff.totalBids)).toNat = 0 := by decide +kernel
  constructor
  all_goals first
    | decide +kernel
    | exact ⟨by decide +kernel, by decide +kernel⟩
    | intro pos
      rw [zero] at pos
      exact (Nat.lt_irrefl 0 pos).elim

/-- The replacement geometry holds on the concrete pre-settlement witness. -/
theorem compiledWitness_geometry :
    SettleAccountGeometry traceWitnessLayout (settleWitnessAccount 1)
      (settleWitnessAccount 4) (settleWitnessAccount 6) := by
  constructor
  · constructor
    · decide +kernel
    · intro x hx hw
      have stack : STACK_MEM_HI.toNat ≤
          (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat := by decide +kernel
      have cfg : (settleWitnessAccount 0).dataPtr.toNat + 400 ≤
          (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat := by decide +kernel
      have ep : (settleWitnessAccount 1).dataPtr.toNat + 112 ≤
          (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat := by decide +kernel
      have esc : (settleWitnessAccount 3).dataPtr.toNat + 165 ≤
          (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat := by decide +kernel
      have tm : (settleWitnessAccount 4).dataPtr.toNat + 82 ≤
          (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat := by decide +kernel
      have sink : (settleWitnessAccount 6).dataPtr.toNat + 165 ≤
          (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat := by decide +kernel
      change Sp (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x at hx
      change Wsettle (settleWitnessAccount 0) (settleWitnessAccount 1) (settleWitnessAccount 3)
        (settleWitnessAccount 4) (settleWitnessAccount 6) x at hw
      unfold Wsettle Sp at hw
      unfold Sp at hx
      rcases hw with hw | hw | hw | hw | hw | hw
      all_goals omega
  · intro r hr
    cases hr
  · intro p hp
    cases hp
  · intro p hp
    cases hp

/-- A real opcode-three execution on `traceWitnessBefore`, with satisfiable geometry. -/
theorem compiledRewardTrace_nonvacuity :
    RewardTraceInv traceWitnessLayout traceWitnessBefore ∧
      ∃ u, CompiledRewardTrace traceWitnessLayout traceWitnessBefore
          (traceWitnessLayout.settle (settleWitnessAccount 1)) u ∧
        RewardModule.dispatch ACC_MEM_LO traceWitnessBefore = .ok () u ∧
        RewardTraceInv (traceWitnessLayout.settle (settleWitnessAccount 1)) u := by
  let entry : DispatchAt ACC_MEM_LO traceWitnessBefore traceWitnessLayout.cfg 3 :=
    ⟨6, ⟨settleWitnessAccount 6 + 8, 1⟩, settleWitnessAccount 6 + 9,
      compiledWitness_parse, by decide +kernel, by decide +kernel⟩
  have inputs : CompiledSettleInput ACC_MEM_LO traceWitnessBefore traceWitnessLayout
      (settleWitnessAccount 1) (settleWitnessAccount 2) (settleWitnessAccount 4)
      (settleWitnessAccount 5) (settleWitnessAccount 6) := by
    refine ⟨entry, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, compiledWitness_geometry,
      compiledWitness_ready⟩
    · constructor
      all_goals decide +kernel
    · constructor
      all_goals decide +kernel
  obtain ⟨u, handler, _, _⟩ := handleSettleEpoch_exists_fine inputs.entry.parse inputs.c1 inputs.c2 inputs.c3
    inputs.c4 inputs.c5 inputs.guards inputs.geometry
    (inputs.ready.to_inputs compiledWitness_initial inputs.active)
  have run := (compiled_settle_iff inputs.entry).mpr handler
  have trace := (CompiledRewardTrace.refl _ _).step (.settle inputs run)
  exact ⟨compiledWitness_initial, u, trace, run,
    compiledRewardTrace_preserves_inv compiledWitness_initial trace⟩

end Percolator.Verify.TypedRewardCompiledTrace

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardCompiledTrace."
