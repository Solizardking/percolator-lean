import Percolator.Verify.AbstractRewardAccountNativeStage

/-!
Constructive opcode-3 native wSOL sink settlement (`NativeSyscallStage`,
`settleEpoch_dispatch_wsol_sink`) with exact token and lamport writeback.
-/
namespace Percolator.Verify.AbstractRewardAccountNativeSettle

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.CPI LeanSVM.Verify.SvmPeel LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.TxForward
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardClaimTail Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardClaimExists Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractRewardAccountCpiInputs Percolator.Verify.AbstractRewardAccountNativePost
open Percolator.Verify.AbstractRewardAccountBurnSettle Percolator.Verify.AbstractRewardAccountNativeStage

/-- The accounting suffix writes only stack, configuration data, and epoch data. -/
def WsettleAccounts (cfg ep : AccountView) (x : Ptr) : Prop :=
  x.toNat < STACK_MEM_HI.toNat ∨ Sp cfg.dataPtr 400 x ∨ Sp ep.dataPtr 112 x

private theorem settleWrites_frame (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z : SvmState) (pot qp tot rate : UInt64)
    (frame : FrW t z (WsettleAccounts cfg ep)) :
    FrW t (settleWrites cfg ep t z pot qp tot rate) (WsettleAccounts cfg ep) := by
  have dp := settleDpFacts cfg ep au esc tm tp sink G
  have dCfg := dp.dCfg
  have dEp := dp.dEp
  have dSet : (ep.dataPtr + EpochOff.settled).toNat = ep.toNat + 88 + 4 := dp.dSet
  have dQp : (ep.dataPtr + EpochOff.quotePaid).toNat = ep.toNat + 88 + 72 := dp.dQp
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have stepCfg {s : SvmState} (f : FrW t s (WsettleAccounts cfg ep)) (off v : UInt64)
      (hFit : off.toNat + 8 ≤ 400) :
      FrW t (s.writeU64 (cfg.dataPtr + off) v) (WsettleAccounts cfg ep) := by
    have hO := dp_add cfg off (by omega)
    exact (f.w64 (cfg.dataPtr + off) v (by omega) (fun _ h => Or.inr h)).mono fun x h =>
      h.elim id fun h => Or.inr (Or.inl (by
        unfold Sp at h ⊢
        omega))
  have f1 : FrW t (z.writeU8 (ep.dataPtr + EpochOff.settled) 1) (WsettleAccounts cfg ep) :=
    (frame.w8 (ep.dataPtr + EpochOff.settled) 1 (fun _ h => Or.inr h)).mono fun x h =>
      h.elim id fun h => Or.inr (Or.inr (by
        unfold Sp at h ⊢
        omega))
  have f2 : FrW t ((z.writeU8 (ep.dataPtr + EpochOff.settled) 1).writeU64
      (ep.dataPtr + EpochOff.quotePaid) qp) (WsettleAccounts cfg ep) :=
    (f1.w64 (ep.dataPtr + EpochOff.quotePaid) qp (by omega) (fun _ h => Or.inr h)).mono fun x h =>
      h.elim id fun h => Or.inr (Or.inr (by
        unfold Sp at h ⊢
        omega))
  exact stepCfg (stepCfg (stepCfg (stepCfg (stepCfg (stepCfg f2 _ 0 (by decide))
    _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ rate (by decide)

private theorem settleTail2_precise (cfg ep esc tm tp au sink : AccountView)
    (epId pot tot virt qp : UInt64) (t : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (room : StackRoom t 8) (hPot : pot = t.readU64 (ep.dataPtr + EpochOff.quotePot))
    (hTot : tot = t.readU64 (ep.dataPtr + EpochOff.totalBids))
    (hVirt : virt = t.readU64 (ep.dataPtr + EpochOff.virtBids))
    (paid : qp.toNat = epochQuotePaidNat pot.toNat tot.toNat virt.toNat)
    (virt3 : virt.toNat + 3 < 2 ^ 64)
    (roll : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + (pot.toNat - qp.toNat) < 2 ^ 64)
    (pend : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat < 2 ^ 64) :
    ∃ u, settleTail2 cfg ep epId pot tot virt qp t = .ok () u ∧
      SettlePost cfg ep esc tm sink t u ∧ FrW t u (WsettleAccounts cfg ep) := by
  have dp := settleDpFacts cfg ep au esc tm tp sink G
  have dCfg := dp.dCfg
  have dEp := dp.dEp
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have lePaid : qp.toNat ≤ pot.toNat := paid ▸ (epochQuotePaid_le_pot _ _ _).1
  have frame : FrW t t (fun x => x.toNat < STACK_MEM_HI.toNat) := fun _ _ => rfl
  have cfgOut : ∀ x, Sp cfg.dataPtr 400 x → ¬ x.toNat < STACK_MEM_HI.toNat := fun x h => by
    unfold Sp at h
    omega
  have epOut : ∀ x, Sp ep.dataPtr 112 x → ¬ x.toNat < STACK_MEM_HI.toNat := fun x h => by
    unfold Sp at h
    omega
  have paid' : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat := by
    rw [← hPot, ← hTot, ← hVirt]
    exact paid
  obtain ⟨u, run, rate, z, eq, _, fr, _⟩ := settleTail2_run cfg ep esc tm tp au sink
    epId pot tot virt qp t t _ ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ frame
    (fun _ h => Or.inl h) cfgOut room hPot hTot hVirt paid' lePaid virt3 roll pend
  obtain ⟨_, runV, post⟩ := settleTail2_succeeds cfg ep esc tm tp au sink
    epId pot tot virt qp t t _ ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ frame
    (fun _ h => Or.inl h) cfgOut epOut room hPot hTot hVirt paid' lePaid virt3 roll pend
  cases run.symm.trans runV
  exact ⟨u, run, post, eq ▸ settleWrites_frame cfg ep esc tm tp au sink
    ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ t z pot qp tot rate (fr.mono fun _ h => Or.inl (h.elim id id))⟩

/-- The four serialized words moved by native settlement. -/
def settleNativeWords (esc sink : AccountView) : List Ptr :=
  [esc.dataPtr + 64, sink.dataPtr + 64, esc + 72, sink + 72]

/-- The pre-CPI footprint: stack plus the four native balance words. -/
def WsettleNativeCpi (esc sink : AccountView) (x : Ptr) : Prop :=
  x.toNat < STACK_MEM_HI.toNat ∨ ∃ p ∈ settleNativeWords esc sink, Sp p 8 x

/-- Native guard, marshalling, and runtime inputs, with no successful invocation assumed. -/
structure NativeSyscallStage (s z : SvmState) (n : UInt64)
    (cfg ep esc tm tp au sink : AccountView) (amount : UInt64) (bump : UInt8) where
  args : SettleCall
  staged : SvmState
  inv : CpiInvocation
  src : CpiAccountInfo
  mint : CpiAccountInfo
  dst : CpiAccountInfo
  auth : CpiAccountInfo
  marshalling : settleNativeStage n cfg esc tm tp au amount bump z = .ok args staged
  frame : FrW s staged (fun x => x.toNat < STACK_MEM_HI.toNat)
  handler : staged.cpiHandler = s.cpiHandler
  room : StackRoom staged 8
  source : src.dataPtr = esc.dataPtr
  destination : dst.dataPtr = sink.dataPtr
  sourceLamports : src.lamportsPtr = esc + 72
  destLamports : dst.lamportsPtr = sink + 72
  input : SinkCpiInput staged.mem inv src mint dst auth amount
  nativeRead : memReadU32 staged.mem (src.dataPtr + 109) = s.readU32 (esc.dataPtr + 109)
  runtime : SettlementCpiRuntimeInput staged args.instruction args.infos args.count
    args.seeds args.seedCount inv (settlementNativeSinkMem staged.mem src dst amount)
  words : NativeSinkWordGeometry src dst
  covered : ∀ p ∈ [src.dataPtr + 64, dst.dataPtr + 64, src.lamportsPtr, dst.lamportsPtr],
    ∀ x, inSpanNat p 8 x →
      ((inv.infos.filterMap (cpiWriteWindowOf staged.mem
        (settlementNativeSinkMem staged.mem src dst amount) inv · (cpiModeOf staged inv))).any
          (·.contains x)) = true
  geometry : ∀ p ∈ settleNativeWords esc sink, p.toNat + 8 ≤ 2 ^ 64 ∧
    ∀ x, Sp p 8 x → ¬ WsettleAccounts cfg ep x
  accounting : ∀ x, Sp cfg.dataPtr 400 x ∨ Sp ep.dataPtr 112 x → ¬ WsettleNativeCpi esc sink x

private theorem settlementNativeSink_syscall_post {s z : SvmState} {n : UInt64}
    {cfg ep esc tm tp au sink : AccountView} {amount : UInt64} {bump : UInt8}
    (handler : s.cpiHandler = defaultCpiHandler) (native : s.readU32 (esc.dataPtr + 109) ≠ 0)
    (raw : NativeSyscallStage s z n cfg ep esc tm tp au sink amount bump) :
    let w := settlementCpiPost raw.staged raw.inv (settlementNativeSinkMem raw.staged.mem raw.src raw.dst amount)
    sysInvokeSignedC raw.args.instruction raw.args.infos raw.args.count
        raw.args.seeds raw.args.seedCount raw.staged = .ok 0 w ∧
      w.readU64 (esc.dataPtr + 64) = s.readU64 (esc.dataPtr + 64) - amount ∧
      w.readU64 (sink.dataPtr + 64) = s.readU64 (sink.dataPtr + 64) + amount ∧
      w.readU64 (esc + 72) = s.readU64 (esc + 72) - amount ∧
      w.readU64 (sink + 72) = s.readU64 (sink + 72) + amount ∧ FrW s w (WsettleNativeCpi esc sink) := by
  have exactBalances := nativeSink_syscall_exact_balances (raw.handler.trans handler)
    raw.input (fun h => native (raw.nativeRead.symm.trans h)) raw.runtime raw.words raw.covered
  have preserved : ∀ p ∈ settleNativeWords esc sink, raw.staged.readU64 p = s.readU64 p := fun p member =>
    let ⟨fit, outside⟩ := raw.geometry p member
    raw.frame.rd64 p fit fun x h inside => outside x h (Or.inl inside)
  simp only [raw.source, raw.destination, raw.sourceLamports, raw.destLamports,
    memReadU64_eq_readU64] at exactBalances
  rw [preserved _ (by simp [settleNativeWords]), preserved _ (by simp [settleNativeWords]),
    preserved _ (by simp [settleNativeWords]), preserved _ (by simp [settleNativeWords])] at exactBalances
  refine ⟨exactBalances.1, exactBalances.2.1, exactBalances.2.2.1,
    exactBalances.2.2.2.1, exactBalances.2.2.2.2, fun x outside => ?_⟩
  have nw : ∀ p ∈ settleNativeWords esc sink, ¬ inSpan p 8 x := fun p member h =>
    outside (Or.inr ⟨p, member, h⟩)
  have same : settlementNativeSinkMem raw.staged.mem raw.src raw.dst amount x = raw.staged.mem x := by
    unfold settlementNativeSinkMem sinkTokenMem
    rw [memWriteU64_outside _ _ _ _ raw.words.sinkLamports (raw.destLamports ▸ nw _ (by simp [settleNativeWords])),
      memWriteU64_outside _ _ _ _ raw.words.sourceLamports (raw.sourceLamports ▸ nw _ (by simp [settleNativeWords])),
      memWriteU64_outside _ _ _ _ raw.words.sinkAmount (raw.destination ▸ nw _ (by simp [settleNativeWords])),
      memWriteU64_outside _ _ _ _ raw.words.sourceAmount (raw.source ▸ nw _ (by simp [settleNativeWords]))]
  change (if _ then _ else _) = s.mem x
  split
  · exact same.trans (raw.frame x (fun h => outside (Or.inl h)))
  · exact raw.frame x (fun h => outside (Or.inl h))

private theorem settleNative_finish (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (s z : SvmState) (G : GeoS cfg ep au esc tm tp sink) (core : SettleCore s cfg ep esc tm tp)
    (handler : s.cpiHandler = defaultCpiHandler) (native : s.readU32 (esc.dataPtr + 109) ≠ 0)
    (qp : UInt64)
    (paid : qp.toNat = epochQuotePaidNat (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (raw : NativeSyscallStage s z n cfg ep esc tm tp au sink
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)) (s.readU8 (cfg.dataPtr + RewOff.pdaBump))) :
    ∃ post, settleSinkProg n cfg ep esc tm tp au sink
      (s.readU64 (ep.dataPtr + EpochOff.epochId)) (s.readU64 (ep.dataPtr + EpochOff.quotePot))
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)) (s.readU64 (ep.dataPtr + EpochOff.virtBids)) qp
      (s.readU8 (cfg.dataPtr + RewOff.pdaBump)) z = .ok () post ∧ SettlePostNative cfg ep esc tm sink s post := by
  let w := settlementCpiPost raw.staged raw.inv (settlementNativeSinkMem raw.staged.mem raw.src raw.dst
    (s.readU64 (ep.dataPtr + EpochOff.totalBids)))
  obtain ⟨invoke, debit, credit, lamDebit, lamCredit, frame⟩ := settlementNativeSink_syscall_post handler native raw
  have dp := settleDpFacts cfg ep au esc tm tp sink G
  have dCfg := dp.dCfg
  have dEp := dp.dEp
  have G' := G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G'
  have rdEp (off : UInt64) (hFit : off.toNat + 8 ≤ 112) :
      w.readU64 (ep.dataPtr + off) = s.readU64 (ep.dataPtr + off) := by
    have hO := dp_add ep off (by omega)
    exact frame.rd64 _ (by omega) fun x h => raw.accounting x (Or.inr (by
      unfold Sp at h ⊢
      omega))
  have rdCfg (off : UInt64) (hFit : off.toNat + 8 ≤ 400) :
      w.readU64 (cfg.dataPtr + off) = s.readU64 (cfg.dataPtr + off) := by
    have hO := dp_add cfg off (by omega)
    exact frame.rd64 _ (by omega) fun x h => raw.accounting x (Or.inl (by
      unfold Sp at h ⊢
      omega))
  have rPot := rdEp EpochOff.quotePot (by decide)
  have rVirt := rdEp EpochOff.virtBids (by decide)
  have rTot := rdEp EpochOff.totalBids (by decide)
  have rCQ := rdEp EpochOff.claimedQuote (by decide)
  have rCB := rdEp EpochOff.claimedBids (by decide)
  have rRate := rdCfg RewOff.reserveRateE6 (by decide)
  have rRoll := rdCfg RewOff.rolloverQuote (by decide)
  have rPend := rdCfg RewOff.pendingClaims (by decide)
  have rSpent := rdCfg RewOff.totalQuoteSpent (by decide)
  have rBurned := rdCfg RewOff.totalTargetBurned (by decide)
  obtain ⟨u, run, result, suffixFrame⟩ := settleTail2_precise cfg ep esc tm tp au sink
    (s.readU64 (ep.dataPtr + EpochOff.epochId)) (s.readU64 (ep.dataPtr + EpochOff.quotePot))
    (s.readU64 (ep.dataPtr + EpochOff.totalBids)) (s.readU64 (ep.dataPtr + EpochOff.virtBids)) qp w G raw.room
    rPot.symm rTot.symm rVirt.symm paid core.virt3
    (by
      rw [rRoll, paid]
      exact core.rollFit)
    (by
      rw [rPend, paid]
      exact core.pendFit)
  have balancesKept : ∀ p ∈ settleNativeWords esc sink, u.readU64 p = w.readU64 p := fun p m =>
    let ⟨fit, outside⟩ := raw.geometry p m
    suffixFrame.rd64 p fit outside
  have nativeFrame : ∀ x, ¬ WsettleNative cfg ep esc tm sink x → u.mem x = s.mem x := by
    have dEsc := dp.dEsc
    have dSink := dp.dSink
    have dEscB := dp.dEscB
    have dSinkB := dp.dSinkB
    have c64 : (64 : UInt64).toNat = 64 := rfl
    intro x outside
    have noSettle : ¬ Wsettle cfg ep esc tm sink x := fun h => outside (Or.inl h)
    have noAccounts : ¬ WsettleAccounts cfg ep x := fun h =>
      h.elim (fun h => noSettle (Or.inl h)) (fun h => h.elim (fun h => noSettle (Or.inr (Or.inl h)))
        (fun h => noSettle (Or.inr (Or.inr (Or.inl h)))))
    have noCpi : ¬ WsettleNativeCpi esc sink x := fun h => h.elim (fun h => noSettle (Or.inl h))
      fun ⟨p, member, inside⟩ => by
        simp only [settleNativeWords, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl
        · exact noSettle (Or.inr (Or.inr (Or.inr (Or.inl (by
            unfold Sp at inside ⊢
            omega)))))
        · exact noSettle (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
            unfold Sp at inside ⊢
            omega))))))
        · exact outside (Or.inr (Or.inl inside))
        · exact outside (Or.inr (Or.inr inside))
    exact (suffixFrame x noAccounts).trans (frame x noCpi)
  simp only [SettlePost, rPot, rVirt, rTot, rCQ, rCB, rRate, rRoll, rPend, rSpent, rBurned] at result
  rcases result with ⟨settled, quote, active, roll, pend, spent, burned, rate, cq, cb, _⟩
  refine ⟨u, ?_, settled, quote, active, roll, pend, spent, burned, rate, cq, cb,
    (balancesKept _ (by simp [settleNativeWords])).trans debit,
    (balancesKept _ (by simp [settleNativeWords])).trans credit,
    (balancesKept _ (by simp [settleNativeWords])).trans lamDebit,
    (balancesKept _ (by simp [settleNativeWords])).trans lamCredit, nativeFrame⟩
  rw [settleNative_split]
  simp only [Bind.bind, SolanaM.bind, raw.marshalling, invoke]
  exact run

/-- Constructive opcode-3 native wSOL sink, including exact token and lamport balances. -/
theorem settleEpoch_dispatch_wsol_sink {s : SvmState} {n : UInt64}
    {cfg ep au esc tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly ACC_MEM_LO s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s) (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok esc s) (c4 : AccountView.nextCursor esc s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s) (guards : SettleGuards s n cfg ep au esc tm tp pid)
    (geo : GeoS cfg ep au esc tm tp sink) (core : SettleCore s cfg ep esc tm tp)
    (len : decide (ix.len ≥ 1) = true) (op : s.readU8 ix.ptr = 3)
    (positive : 0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (mode : s.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0) (native : s.readU32 (esc.dataPtr + 109) ≠ 0)
    (handler : s.cpiHandler = defaultCpiHandler)
    (staging : ∀ z : SvmState, StackRoom z 457 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = s.mem x) → TailMeta s z →
      Nonempty (NativeSyscallStage s z n cfg ep esc tm tp au sink
        (s.readU64 (ep.dataPtr + EpochOff.totalBids)) (s.readU8 (cfg.dataPtr + RewOff.pdaBump)))) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO s = .ok () post ∧ SettlePostNative cfg ep esc tm sink s post := by
  have handle : ∃ post, RewardModule.handleSettleEpoch ACC_MEM_LO s = .ok () post ∧
      SettlePostNative cfg ep esc tm sink s post := by
    obtain ⟨hn, n0, n1, n2, n3, n4, n5, w0, w1, o0, l0, m0, o1, l1, m1, k1⟩ := guards
    unfold RewardModule.handleSettleEpoch
    iterate 19 svm_fwd_step using [fwd_of_eq parse, fwd_of_eq c1, fwd_of_eq c2,
      fwd_of_eq c3, fwd_of_eq c4, fwd_of_eq c5]
    refine settleTail_native n cfg ep esc tm tp au sink s geo core positive mode
      (SettlePostNative cfg ep esc tm sink s) fun z frame md room qp paid => ?_
    obtain ⟨raw⟩ := staging z room (fun x above => frame x (by omega)) md
    exact settleNative_finish n cfg ep esc tm tp au sink s z geo core handler native qp paid raw
  unfold RewardModule.dispatch
  refine seq_ld parse (seq_req len (seq_ld rfl ?_))
  simp only [UInt64.add_zero, op]
  exact handle

end Percolator.Verify.AbstractRewardAccountNativeSettle

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardAccountNativeSettle."
