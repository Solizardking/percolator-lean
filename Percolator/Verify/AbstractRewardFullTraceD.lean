import Percolator.Verify.AbstractRewardFullTraceC
namespace Percolator.Verify.AbstractRewardFullTrace
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardModuleSpecs
open Percolator.Verify.AbstractRewardTraceInv
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.AbstractRewardSettleAndTrace Percolator.Verify.AbstractRewardClaimExists
open Percolator.Verify.AbstractRewardClaimTail
/-- All five compiled reward opcodes, transaction rollback, slot ticks, and unsolicited SPL donations.
Successful opcode constructors require runtime and address prerequisites, without accounting effects. -/
inductive FullCompiledRewardStep : Layout → SvmState → Layout → SvmState → Prop
  | init {input : Ptr} {s t : SvmState} {l : Layout}
      (entry : DispatchAt input s l.cfg 0) (room : StackRoom s 144)
      (accounts : ∀ dex mkt perc pda qm ix, InitStamp s t l.cfg dex mkt perc pda qm ix →
        InitGeometry l.cfg perc dex mkt)
      (run : RewardModule.dispatch input s = .ok () t) : FullCompiledRewardStep l s l.init t
  | start {s t : SvmState} {l : Layout} {ep dex mkt auth mint vault tok prog : AccountView}
      (inputs : CompiledStartInput s l ep dex mkt auth mint vault tok prog)
      (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) : FullCompiledRewardStep l s (l.start ep) t
  | bid {s t : SvmState} {l : Layout} {ep rc bidder src mint tok : AccountView}
      (inputs : CompiledBidInput s l ep rc bidder src mint tok)
      (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
      FullCompiledRewardStep l s { l with activeReceipts := bidNextReceipts s l rc } t
  | settle {input : Ptr} {s t : SvmState} {l : Layout} {ep au tm tp sink : AccountView}
      (inputs : CompiledSettleInput input s l ep au tm tp sink)
      (run : RewardModule.dispatch input s = .ok () t) : FullCompiledRewardStep l s (l.settle ep) t
  | claim {s t : SvmState} {l : Layout} {ep rc bd au dt qm tp : AccountView}
      {before after : List (AccountView × List AccountView)} {pre post : List AccountView}
      (inputs : CompiledClaimInput s l ep rc bd au dt qm tp before after pre post)
      (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
      FullCompiledRewardStep l s { l with settledEpochs := before ++ (ep, pre ++ post) :: after } t
  | revert {l : Layout} {s failed : SvmState} (input : Ptr) (code : UInt64)
      (run : RewardModule.dispatch input s = .err code failed) : FullCompiledRewardStep l s l s
  | slot (l : Layout) (s : SvmState) (next : UInt64) (mono : s.slot ≤ next) :
      FullCompiledRewardStep l s l { s with slot := next }
  | donation {l : Layout} {s t : SvmState} (increase : Donation l s t) : FullCompiledRewardStep l s l t
inductive FullCompiledRewardTrace : Layout → SvmState → Layout → SvmState → Prop
  | refl (l : Layout) (s : SvmState) : FullCompiledRewardTrace l s l s
  | step {l₀ l₁ l₂ : Layout} {s t u : SvmState} :
      FullCompiledRewardTrace l₀ s l₁ t → FullCompiledRewardStep l₁ t l₂ u → FullCompiledRewardTrace l₀ s l₂ u
theorem fullCompiledRewardStep_to_chain {l l' : Layout} {s t : SvmState}
    (h : RewardTraceInv l s) (step : FullCompiledRewardStep l s l' t) : RewardChainStep l s l' t := by
  cases step with
  | init entry room accounts run =>
    obtain ⟨_, dex, mkt, perc, pda, qm, ix, _, stamp, _⟩ :=
      compiled_init_establishes_inv entry room run
    exact .init _ entry run (initStamp_effect stamp (accounts dex mkt perc pda qm ix stamp))
  | start inputs run => exact compiled_start_discharge inputs run
  | bid inputs run => exact compiled_bid_discharge inputs run
  | settle inputs run =>
    exact (compiled_settle_discharge h inputs.entry inputs.active inputs.c1 inputs.c2 inputs.c3
      inputs.c4 inputs.c5 inputs.guards inputs.geometry inputs.accounts inputs.ready run).2.1
  | claim inputs run => exact compiled_claim_discharge h inputs run
  | revert input code run => exact .revert input code run
  | slot next mono => exact .slot _ _ _ (by assumption)
  | donation increase => exact .donation increase
theorem fullCompiledRewardTrace_to_chain {l₀ l : Layout} {s₀ s : SvmState}
    (h0 : RewardTraceInv l₀ s₀) (trace : FullCompiledRewardTrace l₀ s₀ l s) :
    RewardChainTrace l₀ s₀ l s := by
  induction trace with
  | refl => exact .refl _ _
  | step trace step ih =>
    have previous := ih h0
    exact previous.step (fullCompiledRewardStep_to_chain (rewardChainTrace_preserves_inv h0 previous) step)
theorem fullCompiledRewardTrace_preserves_inv {l₀ l : Layout} {s₀ s : SvmState}
    (h0 : RewardTraceInv l₀ s₀) (trace : FullCompiledRewardTrace l₀ s₀ l s) : RewardTraceInv l s :=
  rewardChainTrace_preserves_inv h0 (fullCompiledRewardTrace_to_chain h0 trace)
theorem fullCompiled_reward_claimQuote_liveness {l₀ l : Layout} {start s : SvmState}
    (h0 : RewardTraceInv l₀ start) (trace : FullCompiledRewardTrace l₀ start l s)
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
  exact reward_claimQuote_dispatch_exists valid ixLenPos opcode
    (handleClaimQuote_exists_from_inv (fullCompiledRewardTrace_preserves_inv h0 trace) epoch receipt valid len
      a0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam denomFit credit spl0 base linked callerLen pda off)
theorem fullCompiled_reward_settleEpoch_liveness {l₀ l : Layout} {start s : SvmState}
    (h0 : RewardTraceInv l₀ start) (trace : FullCompiledRewardTrace l₀ start l s)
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
    (ready.to_inputs (fullCompiledRewardTrace_preserves_inv h0 trace) active) len op
  exact ⟨u, run, post⟩
/-- The earlier compiled relation embeds into the relation containing all five opcodes. -/
theorem compiledRewardTrace_to_full {l₀ l : Layout} {s₀ s : SvmState}
    (trace : CompiledRewardTrace l₀ s₀ l s) : FullCompiledRewardTrace l₀ s₀ l s := by
  induction trace with
  | refl => exact .refl _ _
  | step trace step ih =>
    apply ih.step
    cases step with
    | init entry room accounts run => exact .init entry room accounts run
    | settle inputs run => exact .settle inputs run
    | claim inputs run => exact .claim inputs run
    | revert input code run => exact .revert input code run
    | slot next mono => exact .slot _ _ _ (by assumption)
    | donation increase => exact .donation increase
/-- A real successful settlement dispatch witnesses the full compiled relation. -/
theorem fullCompiledRewardTrace_settle_witness :
    RewardTraceInv traceWitnessLayout traceWitnessBefore ∧
      ∃ u, FullCompiledRewardTrace traceWitnessLayout traceWitnessBefore
          (traceWitnessLayout.settle (settleWitnessAccount 1)) u ∧
        RewardModule.dispatch ACC_MEM_LO traceWitnessBefore = .ok () u ∧
        RewardTraceInv (traceWitnessLayout.settle (settleWitnessAccount 1)) u := by
  obtain ⟨initial, u, trace, run, final⟩ := compiledRewardTrace_nonvacuity
  exact ⟨initial, u, compiledRewardTrace_to_full trace, run, final⟩
end Percolator.Verify.AbstractRewardFullTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardFullTrace."
