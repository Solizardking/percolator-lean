import Percolator.Verify.AbstractRewardAccountNativePost

/-!
Constructive SPL burn staging (`settleBurnStage`, `SettleCore`, `BurnSyscallStage`,
`settleEpoch_dispatch_spl_burn`) without any assumed burn execution.
-/
namespace Percolator.Verify.AbstractRewardAccountBurnSettle

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.CPI LeanSVM.Verify.SvmPeel LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.TxForward
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardClaimTail Percolator.Verify.TypedRewardSettleAndTrace
open Percolator.Verify.TypedRewardClaimExists Percolator.Verify.TypedReduceOnlyForward
open Percolator.Verify.AbstractRewardAccountCpiInputs Percolator.Verify.AbstractRewardAccountNativePost

/-- Arguments prepared by the compiled signed CPI marshalling prefix. -/
structure SettleCall where
  instruction : Ptr
  infos : Ptr
  count : UInt64
  seeds : Ptr
  seedCount : UInt64

private theorem settle_bind_assoc {α β γ : Type} (m : SolanaM α)
    (f : α → SolanaM β) (g : β → SolanaM γ) :
    (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext s
  simp only [Bind.bind, SolanaM.bind]
  cases m s with
  | ok a t => rfl
  | err code t => rfl

/-- The burn prefix performs marshalling only, stopping before the syscall. -/
def settleBurnStage (tokenProg account mint authority : AccountView)
    (amount : UInt64) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM SettleCall := do
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  let sbuf := buf + 272
  storeU8 data 0 8
  storeU64 data 1 amount
  writeMeta metas account 1 0
  writeMeta (metas + 16) mint 1 0
  writeMeta (metas + 32) authority 0 1
  writeAccountInfo infos account
  writeAccountInfo (infos + 56) mint
  writeAccountInfo (infos + 112) authority
  writeInstruction buf tokenProg.keyPtr metas 3 data 9
  let signersArr ← writeRewPdaSeeds sbuf cfgKeyPtr bump
  pure ⟨buf, infos, 3, signersArr, 1⟩

private theorem settleBurn_split (tp esc tm au : AccountView) (amount : UInt64)
    (key : Ptr) (bump : UInt8) :
    tokenBurnSigned tp esc tm au amount key bump = (do
      let args ← settleBurnStage tp esc tm au amount key bump
      let rc ← sysInvokeSignedC args.instruction args.infos args.count args.seeds args.seedCount
      SolanaM.require (rc == 0) rc) := by
  unfold tokenBurnSigned settleBurnStage
  simp only [settle_bind_assoc]
  rfl

/-- Settlement guard and arithmetic inputs, with neither a burn nor a sink execution field. -/
structure SettleCore (t : SvmState) (cfg ep esc tm tp : AccountView) : Prop where
  activePos : 0 < (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat
  epKey : decide (readPubkey t ep.keyPtr = readPubkey t (cfg.dataPtr + RewOff.activeEpochAcc)) = true
  settled0 : t.readU8 (ep.dataPtr + EpochOff.settled) = 0
  slotGe : (t.readU64 (ep.dataPtr + EpochOff.endSlot)).toNat ≤ t.slot.toNat
  escKey : decide (readPubkey t esc.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetEscrow)) = true
  tmKey : decide (readPubkey t tm.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetMint)) = true
  tpKey : decide (readPubkey t tp.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetTokProg)) = true
  room : StackRoom t 520
  align : t.stackSp.toNat % 8 = 0
  virt3 : (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat + 3 < 2 ^ 64
  denomFit : (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
    (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64
  rollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
    ((t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat -
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) < 2 ^ 64
  pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
    epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64

/-- Raw marshalling and runtime guards for a burn. No callee success is a field. -/
structure BurnSyscallStage (z : SvmState) (cfg esc tm tp au : AccountView)
    (amount : UInt64) (bump : UInt8) where
  args : SettleCall
  staged : SvmState
  inv : CpiInvocation
  src : CpiAccountInfo
  mint : CpiAccountInfo
  auth : CpiAccountInfo
  marshalling : settleBurnStage tp esc tm au amount cfg.keyPtr bump z = .ok args staged
  frame : FrW z staged (fun x => x.toNat < STACK_MEM_HI.toNat)
  metadata : TailMeta z staged
  room : StackRoom staged 8
  baseline : staged.cpiBaselineMem = none
  allocation : cpiTotalDataIncrease staged.mem
    (settlementBurnMem staged.mem src mint amount) inv inv.infos = 0
  source : src.dataPtr = esc.dataPtr
  supply : mint.dataPtr = tm.dataPtr
  sourceFits : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64
  supplyFits : (mint.dataPtr + 36).toNat + 8 ≤ 2 ^ 64
  input : BurnCpiInput staged.mem inv src mint auth amount
  runtime : SettlementCpiRuntimeInput staged args.instruction args.infos args.count
    args.seeds args.seedCount inv (settlementBurnMem staged.mem src mint amount)

private theorem settlementBurn_syscall_post {z : SvmState} {cfg esc tm tp au : AccountView}
    {amount : UInt64} {bump : UInt8} (handler : z.cpiHandler = defaultCpiHandler)
    (raw : BurnSyscallStage z cfg esc tm tp au amount bump) :
    ∃ w, tokenBurnSigned tp esc tm au amount cfg.keyPtr bump z = .ok () w ∧
      StackRoom w 8 ∧ TailMeta z w ∧
      FrW z w (fun x => x.toNat < STACK_MEM_HI.toNat ∨
        Sp (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨ Sp (tm.dataPtr + 36) 8 x) := by
  let w := settlementCpiPost raw.staged raw.inv (settlementBurnMem raw.staged.mem raw.src raw.mint amount)
  have run := settlementBurn_syscall_succeeds (raw.metadata.1.trans handler) raw.input raw.runtime
  have frame : FrW raw.staged w (fun x =>
      Sp (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨ Sp (tm.dataPtr + 36) 8 x) := by
    intro x outside
    have srcOut : ¬ inSpan (raw.src.dataPtr + 64) 8 x := raw.source.symm ▸ fun h => outside (Or.inl h)
    have supOut : ¬ inSpan (raw.mint.dataPtr + 36) 8 x := raw.supply.symm ▸ fun h => outside (Or.inr h)
    change (if _ then _ else _) = _
    split
    · unfold settlementBurnMem
      rw [memWriteU64_outside _ _ _ _ raw.supplyFits supOut]
      exact memWriteU64_outside _ _ _ _ raw.sourceFits srcOut
    · rfl
  refine ⟨w, ?_, raw.room, raw.metadata.trans (by simp [TailMeta, w, settlementCpiPost, raw.allocation,
    raw.baseline]), fun x outside => (frame x (fun h => outside (Or.inr h))).trans
      (raw.frame x (fun h => outside (Or.inl h)))⟩
  rw [settleBurn_split]
  simp only [Bind.bind, SolanaM.bind, raw.marshalling, run]
  rfl

/-- Constructive opcode-3 SPL burn, deriving the burn execution from its raw syscall guards. -/
theorem settleEpoch_dispatch_spl_burn {s : SvmState} {n : UInt64}
    {cfg ep au esc tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly ACC_MEM_LO s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s) (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok esc s) (c4 : AccountView.nextCursor esc s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s) (guards : SettleGuards s n cfg ep au esc tm tp pid)
    (geo : GeoS cfg ep au esc tm tp sink) (core : SettleCore s cfg ep esc tm tp)
    (len : decide (ix.len ≥ 1) = true) (op : s.readU8 ix.ptr = 3)
    (mode : s.readU8 (cfg.dataPtr + RewOff.burnMode) = 0)
    (handler : s.cpiHandler = defaultCpiHandler)
    (staging : ∀ z : SvmState, StackRoom z 457 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = s.mem x) → TailMeta s z →
      Nonempty (BurnSyscallStage z cfg esc tm tp au (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU8 (cfg.dataPtr + RewOff.pdaBump)))) :
    ∃ post, RewardModule.dispatch ACC_MEM_LO s = .ok () post ∧ SettlePost cfg ep esc tm sink s post := by
  have inputs : SettleIn s n cfg ep esc tm tp au sink :=
    { activePos := core.activePos, epKey := core.epKey, settled0 := core.settled0,
      slotGe := core.slotGe, escKey := core.escKey, tmKey := core.tmKey, tpKey := core.tpKey,
      room := core.room, align := core.align, virt3 := core.virt3, denomFit := core.denomFit,
      rollFit := core.rollFit, pendFit := core.pendFit,
      burn := fun _ _ z room fr md =>
        let ⟨raw⟩ := staging z room fr md
        settlementBurn_syscall_post (md.1.trans handler) raw,
      sink := fun _ nonzero => (nonzero mode).elim }
  obtain ⟨post, run, result, _⟩ := reward_settleEpoch_dispatch_exists
    parse c1 c2 c3 c4 c5 guards geo inputs len op
  exact ⟨post, run, result⟩

end Percolator.Verify.AbstractRewardAccountBurnSettle

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardAccountBurnSettle."
