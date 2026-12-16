import Percolator.Verify.AbstractRewardTraceInvB
namespace Percolator.Verify.AbstractRewardTraceInv
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.RewardModule
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractRewardClaimExists
open Percolator.Verify.AbstractRewardClaimTail
open Percolator.Verify.AbstractRewardSettleAndTrace
/-- Certified compiled steps. Accounting effects are explicit proof obligations here.
No constructor assumes `RewardTraceInv` at either endpoint. -/
inductive RewardChainStep : Layout → SvmState → Layout → SvmState → Prop
  | init {l : Layout} {s t : SvmState} (input : Ptr)
      (entry : DispatchAt input s l.cfg 0) (run : RewardModule.dispatch input s = .ok () t)
      (effect : InitEffect l t) : RewardChainStep l s l.init t
  | start {l : Layout} {s t : SvmState} {ep : AccountView} (input : Ptr)
      (entry : DispatchAt input s l.cfg 1) (run : RewardModule.dispatch input s = .ok () t)
      (effect : StartEffect l ep s t) : RewardChainStep l s (l.start ep) t
  | bid {l : Layout} {s t : SvmState} {ep : AccountView} {rs : List AccountView} (input : Ptr)
      (entry : DispatchAt input s l.cfg 2) (run : RewardModule.dispatch input s = .ok () t)
      (effect : BidEffect l ep rs s t) : RewardChainStep l s { l with activeReceipts := rs } t
  | settle {l : Layout} {s t : SvmState} {ep tm sink : AccountView} (input : Ptr)
      (entry : DispatchAt input s l.cfg 3) (run : RewardModule.dispatch input s = .ok () t)
      (active : l.activeEpoch = some ep)
      (post : SettlePost l.cfg ep l.targetEscrow tm sink s t) (frame : SettleFrame l ep s t) :
      RewardChainStep l s (l.settle ep) t
  | claim {l : Layout} {s t : SvmState} {ep rc : AccountView} (input : Ptr)
      (entry : DispatchAt input s l.cfg 4) (run : RewardModule.dispatch input s = .ok () t)
      (effect : ClaimEffect l ep rc s t) : RewardChainStep l s effect.layout t
  | revert {l : Layout} {s failed : SvmState} (input : Ptr) (code : UInt64)
      (run : RewardModule.dispatch input s = .err code failed) : RewardChainStep l s l s
  | slot (l : Layout) (s : SvmState) (next : UInt64) (mono : s.slot ≤ next) :
      RewardChainStep l s l { s with slot := next }
  | donation {l : Layout} {s t : SvmState} (increase : Donation l s t) : RewardChainStep l s l t
inductive RewardChainTrace : Layout → SvmState → Layout → SvmState → Prop
  | refl (l : Layout) (s : SvmState) : RewardChainTrace l s l s
  | step {l₀ l₁ l₂ : Layout} {s t u : SvmState} :
      RewardChainTrace l₀ s l₁ t → RewardChainStep l₁ t l₂ u → RewardChainTrace l₀ s l₂ u
theorem rewardChainStep_preserves_inv {l l' : Layout} {s t : SvmState}
    (h : RewardTraceInv l s) (step : RewardChainStep l s l' t) : RewardTraceInv l' t := by
  cases step with
  | init _ _ _ effect => exact init_preserves effect
  | start _ _ _ effect => exact start_preserves h effect
  | bid _ _ _ effect => exact bid_preserves h effect
  | settle _ _ _ active post frame => exact settle_preserves h active post frame
  | claim _ _ _ effect => exact claim_preserves h effect
  | revert => exact h
  | slot next _ => exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩
  | donation increase => exact donation_preserves h increase
theorem rewardChainTrace_preserves_inv {l₀ lN : Layout} {s₀ sN : SvmState}
    (h0 : RewardTraceInv l₀ s₀) (trace : RewardChainTrace l₀ s₀ lN sN) : RewardTraceInv lN sN := by
  induction trace with
  | refl => exact h0
  | step trace step ih => exact rewardChainStep_preserves_inv (ih h0) step
/-- Dispatch opcode 4 reuses the constructive handler result without changing its postcondition. -/
theorem reward_claimQuote_dispatch_exists {s : SvmState} {accs : List SerializedAccSpec}
    {ixLen : UInt64} {cfg ep rc bd qv dt : AccountView}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 1 ≤ ixLen)
    (op : s.readU8 (afterAccsPtr ACC_MEM_LO accs + 8) = 4)
    (claim : ∃ u, handleClaimQuote ACC_MEM_LO s = .ok () u ∧ ClaimPost cfg ep rc bd qv dt s u) :
    ∃ u, RewardModule.dispatch ACC_MEM_LO s = .ok () u ∧ ClaimPost cfg ep rc bd qv dt s u := by
  unfold RewardModule.dispatch
  refine seq_ld valid.parseIxOnly_valid ?_
  refine seq_req (decide_eq_true len) ?_
  refine seq_ld rfl ?_
  simp only [UInt64.add_zero, op]
  exact claim
/-- The backing invariant supplies both settlement bucket bounds and the escrow debit bound. -/
theorem RewardTraceInv.settle_bounds {l : Layout} {s : SvmState} (h : RewardTraceInv l s)
    {ep : AccountView} (active : l.activeEpoch = some ep) :
    let e := readEpoch s ep l.activeReceipts
    (s.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        (e.quotePot - epochQuotePaidNat e.quotePot e.totalBids e.virtBids) < 2 ^ 64 ∧
      (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat +
        epochQuotePaidNat e.quotePot e.totalBids e.virtBids < 2 ^ 64 ∧
      e.totalBids ≤ (splBalance s l.targetEscrow).toNat := by
  have eq := (h.activeAccounting ep active).1
  have paid := (epochQuotePaid_le_pot (readEpoch s ep l.activeReceipts).quotePot
    (readEpoch s ep l.activeReceipts).totalBids (readEpoch s ep l.activeReceipts).virtBids).1
  have quote := h.quoteBacking
  have fit := (splBalance s l.quoteVault).toNat_lt
  dsimp only
  exact ⟨by omega, by omega, h.targetBacking ep active⟩
/-- Settlement prerequisites apart from the two bucket-overflow inequalities supplied by backing. -/
structure SettleReady (t : SvmState) (n : UInt64) (cfg ep esc tm tp au sink : AccountView) : Prop where
  activePos : 0 < (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat
  epKey : decide (readPubkey t ep.keyPtr =
      readPubkey t (cfg.dataPtr + RewOff.activeEpochAcc)) = true
  settled0 : t.readU8 (ep.dataPtr + EpochOff.settled) = 0
  slotGe : (t.readU64 (ep.dataPtr + EpochOff.endSlot)).toNat ≤ t.slot.toNat
  escKey : decide (readPubkey t esc.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetEscrow)) =
    true
  tmKey : decide (readPubkey t tm.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetMint)) = true
  tpKey : decide (readPubkey t tp.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetTokProg)) =
    true
  room : StackRoom t 520
  align : t.stackSp.toNat % 8 = 0
  virt3 : (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat + 3 < 2 ^ 64
  denomFit : (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
    (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64
  burn : (0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
    t.readU8 (cfg.dataPtr + RewOff.burnMode) = 0 →
    ∀ z : SvmState, StackRoom z 457 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = t.mem x) → TailMeta t z →
      ∃ w, tokenBurnSigned tp esc tm au (t.readU64 (ep.dataPtr + EpochOff.totalBids)) cfg.keyPtr
            (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z = .ok () w ∧
          StackRoom w 8 ∧ TailMeta z w ∧
          (∀ x, ¬ (x.toNat < STACK_MEM_HI.toNat ∨
            Sp (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨ Sp (tm.dataPtr + 36) 8 x) → w.mem x = z.mem x)
  sink : (0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
    t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0 →
    SinkIn t cfg esc tm tp au sink (t.readU64 (ep.dataPtr + EpochOff.totalBids)) ∧ n ≥ 7
theorem SettleReady.to_inputs {l : Layout} {s : SvmState} (h : RewardTraceInv l s)
    {n : UInt64} {ep tm tp au sink : AccountView} (active : l.activeEpoch = some ep)
    (r : SettleReady s n l.cfg ep l.targetEscrow tm tp au sink) :
    SettleIn s n l.cfg ep l.targetEscrow tm tp au sink :=
  ⟨r.activePos, r.epKey, r.settled0, r.slotGe, r.escKey, r.tmKey, r.tpKey, r.room, r.align, r.virt3,
    r.denomFit, (h.settle_bounds active).1, (h.settle_bounds active).2.1, r.burn, r.sink⟩
/-- Constructive claim liveness from backing at the start of a certified chain trace. -/
theorem reward_claimQuote_trace_exists_from_start {l₀ l : Layout} {start s : SvmState}
    (h0 : RewardTraceInv l₀ start) (trace : RewardChainTrace l₀ start l s)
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
  apply reward_claimQuote_dispatch_exists valid ixLenPos opcode
  exact handleClaimQuote_exists_from_inv (rewardChainTrace_preserves_inv h0 trace) epoch receipt valid len
    a0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam denomFit credit spl0 base linked callerLen pda off
/-- Compiled settlement liveness with overflow bounds discharged by backing at the trace start. -/
theorem reward_settleEpoch_trace_exists_from_start {l₀ l : Layout} {start s : SvmState}
    (h0 : RewardTraceInv l₀ start) (trace : RewardChainTrace l₀ start l s)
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
  obtain ⟨u, run, post, _⟩ := reward_settleEpoch_dispatch_exists parse c1 c2 c3 c4 c5 guards geo
    (ready.to_inputs (rewardChainTrace_preserves_inv h0 trace) active) len op
  exact ⟨u, run, post⟩
/-- An extra quote account, disjoint from the six settlement accounts and instruction bytes. -/
def traceWitnessQuote : AccountView := ACC_MEM_LO + 100000
def traceWitnessLayout : Layout :=
  ⟨settleWitnessAccount 0, traceWitnessQuote, settleWitnessAccount 3,
    some (settleWitnessAccount 1), [], []⟩
def traceWitnessBefore : SvmState :=
  settleWitnessState.writeU64 (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF) 10
def traceWitnessDonated : SvmState :=
  settleWitnessState.writeU64 (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF) 11
private theorem traceWitness_initial : RewardTraceInv traceWitnessLayout traceWitnessBefore := by
  refine ⟨by decide +kernel, ?_, ?_, ?_, fun hn => (by cases hn), fun _ hp => (by cases hp),
    by decide +kernel⟩
  all_goals
    intro ep hep
    cases hep
    first | decide +kernel | exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
private theorem traceWitness_donation : Donation traceWitnessLayout traceWitnessBefore traceWitnessDonated := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by simp only [Layout.epochs, traceWitnessLayout, List.map_nil], ?_, ?_,
    by decide +kernel, by decide +kernel, ?_, rfl⟩
  · intro ep hep
    cases hep
    exact Eq.trans (b := (⟨10, 0, 0, 0, 0, 0, []⟩ : Epoch)) (by decide +kernel) (by decide +kernel)
  · intro ep hep
    rcases hep with hep | ⟨_, hp⟩
    · cases hep
      decide +kernel
    · cases hp
  · intro x hx
    dsimp only [traceWitnessLayout] at hx
    unfold Sp at hx
    have hq : ¬ inSpan (traceWitnessQuote.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x := by svm_disjoint_ptrs
    unfold traceWitnessDonated traceWitnessBefore
    rw [mem_writeU64_outside_span _ _ _ _ (by decide +kernel) hq,
      mem_writeU64_outside_span _ _ _ _ (by decide +kernel) hq]
private theorem traceWitness_parse :
    parseIxOnly ACC_MEM_LO traceWitnessDonated =
      .ok (6, settleWitnessAccount 0, ⟨settleWitnessAccount 6 + 8, 1⟩,
        settleWitnessAccount 6 + 9) traceWitnessDonated := by
  have skip : skipAccounts (settleWitnessAccount 0) 6 traceWitnessDonated =
      .ok (settleWitnessAccount 6) traceWitnessDonated := by
    iterate 6
      rw [skipAccounts, dite_eq_right (by decide +kernel), bind_ok_iff]
      refine ⟨_, traceWitnessDonated, rfl, ?_⟩
    rw [skipAccounts, dite_eq_left (by decide +kernel)]
    rfl
  unfold parseIxOnly
  rw [bind_ok_iff]
  refine ⟨6, traceWitnessDonated, rfl, (bind_ok_iff ..).mpr ⟨settleWitnessAccount 6, traceWitnessDonated, skip, rfl⟩⟩
/-- Deterministic concrete result, used only to check the witness's untouched accounting reads. -/
def traceWitnessAfter : SvmState :=
  match RewardModule.dispatch ACC_MEM_LO traceWitnessDonated with
  | .ok _ u => u
  | .err _ _ => traceWitnessDonated
/-- A strict unsolicited donation followed by compiled opcode 3, with invariant backing
at the resulting state and the epoch moved into the settled layout. -/
theorem rewardChainTrace_nonvacuity :
    RewardTraceInv traceWitnessLayout traceWitnessBefore ∧
    (splBalance traceWitnessBefore traceWitnessQuote).toNat = 10 ∧
    (splBalance traceWitnessDonated traceWitnessQuote).toNat = 11 ∧
    ∃ l₁ u, RewardChainTrace traceWitnessLayout traceWitnessBefore l₁ u ∧
      RewardModule.dispatch ACC_MEM_LO traceWitnessDonated = .ok () u ∧
      RewardTraceInv l₁ u ∧ l₁.activeEpoch = none ∧
      (settleWitnessAccount 1, []) ∈ l₁.settledEpochs := by
  refine ⟨traceWitness_initial, by decide +kernel, by decide +kernel, ?_⟩
  have before : RewardChainTrace traceWitnessLayout traceWitnessBefore
      traceWitnessLayout traceWitnessDonated :=
    (RewardChainTrace.refl _ _).step (.donation traceWitness_donation)
  obtain ⟨u, run, post⟩ := reward_settleEpoch_trace_exists_from_start traceWitness_initial before
    (sink := settleWitnessAccount 6) rfl traceWitness_parse rfl rfl rfl rfl rfl
    (by constructor
        all_goals decide +kernel)
    (by constructor
        all_goals decide +kernel)
    (by
      have zero : (traceWitnessDonated.readU64
          ((settleWitnessAccount 1).dataPtr + EpochOff.totalBids)).toNat = 0 := by decide +kernel
      constructor
      all_goals first
        | decide +kernel
        | exact ⟨by decide +kernel, by decide +kernel⟩
        | exact fun pos => by omega)
    (by decide +kernel) (by decide +kernel)
  have frame : SettleFrame traceWitnessLayout (settleWitnessAccount 1) traceWitnessDonated u := by
    rw [show u = traceWitnessAfter by simp [traceWitnessAfter, run]]
    exact ⟨⟨fun _ hp => (by cases hp), fun _ hp => (by cases hp)⟩,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      fun _ hr => (by cases hr)⟩
  have entry : DispatchAt ACC_MEM_LO traceWitnessDonated traceWitnessLayout.cfg 3 :=
    ⟨6, ⟨settleWitnessAccount 6 + 8, 1⟩, settleWitnessAccount 6 + 9,
      traceWitness_parse, by decide +kernel, by decide +kernel⟩
  have trace := before.step (.settle ACC_MEM_LO entry run rfl post frame)
  exact ⟨_, u, trace, run, rewardChainTrace_preserves_inv traceWitness_initial trace,
    rfl, List.mem_cons_self⟩
/-- The compiled runtime has five handlers. In particular, opcode five cannot fund quote. -/
theorem reward_dispatch_rejects_ge_five {input : Ptr} {s : SvmState}
    {n : UInt64} {cfg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (len : decide (ix.len ≥ 1) = true) (op : 5 ≤ (s.readU8 ix.ptr).toNat) :
    RewardModule.dispatch input s = .err PErr.invalidInstruction s := by
  have ne : ∀ k : UInt8, k.toNat < 5 → s.readU8 ix.ptr ≠ k := fun k hk eq => Nat.not_le_of_gt hk (eq ▸ op)
  unfold RewardModule.dispatch
  simp only [Bind.bind, SolanaM.bind, parse]
  simp [SolanaM.require, len, loadU8, rawLoadU8, SolanaM.pure, UInt64.add_zero,
    ne 0 (by decide), ne 1 (by decide), ne 2 (by decide), ne 3 (by decide), ne 4 (by decide),
    SolanaM.fail]
/-- Invalid compiled opcodes extend any certified trace by an unchanged state and layout. -/
theorem rewardChainTrace_invalid_extend {l₀ l : Layout} {s₀ s : SvmState}
    (trace : RewardChainTrace l₀ s₀ l s) {input : Ptr}
    {n : UInt64} {cfg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (len : decide (ix.len ≥ 1) = true) (op : 5 ≤ (s.readU8 ix.ptr).toNat) :
    RewardModule.dispatch input s = .err PErr.invalidInstruction s ∧ RewardChainTrace l₀ s₀ l s := by
  have run := reward_dispatch_rejects_ge_five parse len op
  exact ⟨run, trace.step (.revert input PErr.invalidInstruction run)⟩
end Percolator.Verify.AbstractRewardTraceInv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardTraceInv."
