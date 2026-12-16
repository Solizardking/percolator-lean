import Percolator.Verify.AbstractShareLedgerVaultTakeoverCommitB
namespace Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover
def takeoverBaseEntries (s : SvmState) (accs : Ptr) : List MetaEntry :=
  [(s.readU64 (accs + 0), 1, 0), (s.readU64 (accs + 8), 1, 0),
    (s.readU64 (accs + 16), 1, 0), (s.readU64 (accs + 24), 1, 0),
    (s.readU64 (accs + 32), 0, 0), (s.readU64 (accs + 40), 1, 0),
    (s.readU64 (accs + 48), 0, 0), (s.readU64 (accs + 56), 1, 0), (s.readU64 (accs + 64), 0, 1)]
/-- The compiled liquidation helper checks every trailing marker before its actual syscall. -/
theorem takeover_liquidate_trail_checked {specs : List SerializedAccSpec} {ixLen : UInt64} {pre : SvmState}
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState}
    (valid : ValidSerializedInput pre ACC_MEM_LO specs ixLen)
    (prep : MemStackOr pre s (fun _ => False))
    (start : Nat) (fit : start + count.toNat ≤ specs.length)
    (trailEq : 0 < count → trail = accPtr ACC_MEM_LO specs start)
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64), AccWindow (s.readU64 (accs + k)))
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    count.toNat ≤ 16 ∧ ∀ j, ∀ (_ : start ≤ j) (_ : j < start + count.toNat), (specs[j]'(by omega)).isDup = false := by
  obtain ⟨buf, s22, bound, bg, sc22, _, _, _, _, run⟩ := takeover_liquidate_prefix room hi windows run
  refine ⟨bound, ?_⟩
  by_cases positive : 0 < count
  · simp only [positive, ite_true] at run
    obtain ⟨_, v, trailRun, run⟩ := (bind_ok_iff ..).mp run
    simp only [u64_add_assoc, UInt64.reduceAdd, trailEq positive] at trailRun
    exact takeover_trail_nondup valid prep bg sc22 start count.toNat (by simp) bound fit trailRun
  · have zero := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
    change count.toNat ≤ 0 at zero
    intro j low high
    omega
private theorem sysInvokeSignedC_linked {p infos n seeds ns rc : Ptr} {s t : SvmState}
    (run : sysInvokeSignedC p infos n seeds ns s = .ok rc t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold sysInvokeSignedC at run
  repeat'
    first
    | cases run
    | rfl
    | split at run
    | dsimp only at run
/-- Successful syscalls retain callback, linked-program configuration and the caller stack pointer. -/
theorem takeover_call_config {call : CpiCallArgs} {s t : SvmState} (run : CpiStep call 0 s t) :
    t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs ∧ t.stackSp = s.stackSp :=
  let m := sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ s t 0 run
  ⟨m.2.2.2.2.2.2.2.2, sysInvokeSignedC_linked run, m.1⟩
/-- Callback and linked-program configuration, independent of account-memory writes. -/
def TakeoverConfig {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a t, m s = .ok a t → t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs
private theorem TakeoverConfig.of_swapCpiFree {α : Type} {m : SolanaM α}
    (hm : LinkedCpiAuto.SwapCpiFree m) : TakeoverConfig m :=
  fun _ _ _ h => hm.preserves_cfg h
namespace TakeoverConfig
theorem pureM {α : Type} {m : SolanaM α} (pure : PureM m) : TakeoverConfig m := by
  intro s a t run
  rw [pure s a t run]
  exact ⟨rfl, rfl⟩
theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (first : TakeoverConfig m) (second : ∀ a, TakeoverConfig (f a)) : TakeoverConfig (m >>= f) := by
  intro s b t run
  obtain ⟨a, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have ab := first s a u head
  have bc := second a u b t tail
  exact ⟨bc.1.trans ab.1, bc.2.trans ab.2⟩
theorem ite {α : Type} (p : Prop) [Decidable p] {m n : SolanaM α}
    (left : p → TakeoverConfig m) (right : ¬ p → TakeoverConfig n) :
    TakeoverConfig (if p then m else n) := by
  split
  · exact left ‹p›
  · exact right ‹¬ p›
theorem store8 (p off : Ptr) (value : UInt8) : TakeoverConfig (storeU8 p off value) :=
  TakeoverConfig.of_swapCpiFree (LinkedCpiAuto.SwapCpiFree.storeU8 p off value)
theorem store64 (p off value : Ptr) : TakeoverConfig (storeU64 p off value) :=
  TakeoverConfig.of_swapCpiFree (LinkedCpiAuto.SwapCpiFree.storeU64 p off value)
theorem alloc (size : Ptr) : TakeoverConfig (stackAlloc size) :=
  TakeoverConfig.of_swapCpiFree (LinkedCpiAuto.SwapCpiFree.stackAlloc size)
local macro "takeover_cfg_cases" : tactic =>
  `(tactic| (intro _ _ _ r
             cases r
             exact ⟨rfl, rfl⟩))
theorem write_meta (p a : Ptr) (w sg : UInt8) : TakeoverConfig (writeMeta p a w sg) := by
  takeover_cfg_cases
theorem info (p a : Ptr) : TakeoverConfig (writeAccountInfo p a) := by
  takeover_cfg_cases
theorem instruction (p k m n d len : Ptr) : TakeoverConfig (writeInstruction p k m n d len) := by
  takeover_cfg_cases
theorem seeds (p k : Ptr) (bump : UInt8) : TakeoverConfig (writePvPdaSeeds p k bump) := by
  takeover_cfg_cases
theorem syscall (p infos n seeds ns : Ptr) : TakeoverConfig (sysInvokeSignedC p infos n seeds ns) :=
  fun s rc t run =>
    ⟨(sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ s t rc run).2.2.2.2.2.2.2.2, sysInvokeSignedC_linked run⟩
end TakeoverConfig
theorem TakeoverConfig.mulDiv (a b d : UInt64) : TakeoverConfig (Math.mulDiv64 a b d) :=
  TakeoverConfig.of_swapCpiFree (LinkedCpiAuto.SwapCpiFree.mulDiv64 a b d)
theorem TakeoverConfig.mulDivCeil (a b d : UInt64) : TakeoverConfig (Math.mulDiv64Ceil a b d) :=
  TakeoverConfig.of_swapCpiFree (LinkedCpiAuto.SwapCpiFree.mulDiv64Ceil a b d)
theorem TakeoverConfig.clock (p : Ptr) : TakeoverConfig (sysGetClock p) :=
  TakeoverConfig.of_swapCpiFree (LinkedCpiAuto.SwapCpiFree.sysGetClock p)
/-- The live-spot prefix consumes stack scratch and leaves all account memory unchanged. -/
theorem takeover_spot_config {ammData mData : Ptr} {feed : AccountView} {mid gap : UInt64}
    {s t : SvmState} (_room : 128 ≤ s.stackSp.toNat) (_hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvTakeoverSpotGap ammData mData feed mid s = .ok gap t) :
    t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs :=
  takeover_spot_config_core _room _hi run
theorem takeover_handler_commit_phases {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) :
    ∃ (vault pfl perc fee victim trail : AccountView) (accs qty vk count mid gap preFee preRaw : Ptr)
      (bump : UInt8) (postFee : UInt64) (s0 s1 s2 s3 : SvmState),
      ∃ entry : TakeoverEntry input s vault pfl perc fee victim, count = entry.count - 13 ∧
      MathSpecs.StackStep s s0 200 ∧ ((0 < count ∧ AccountView.nextCursor entry.feed s0 = .ok trail s0) ∨
        (¬ 0 < count ∧ trail = 0)) ∧
      ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map (fun k => s0.readU64 (accs + k)) =
        [entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault, entry.token, pfl, entry.auth] ∧
      MemStackOr s s0 (fun _ => False) ∧
      s0.cpiHandler = s.cpiHandler ∧ s0.linkedCalleeProgs = s.linkedCalleeProgs ∧
      s.readU64 (entry.market + ABI.accDataLenOffset) = MktOff.size ∧
      cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s0 = .ok () s1 ∧
      pvCheckTakeoverFee fee victim.dataPtr mid gap preFee preRaw s1 = .ok postFee s2 ∧ ((postFee > preFee ∧ ∃ accs7 u,
        takeoverSweepAccounts entry.dex pfl entry.auth fee entry.mint entry.dexVault entry.token s2 = .ok accs7 u ∧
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
        SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s3 = .ok () t :=
  takeover_handler_commit_phases_core room hi run
private theorem cursor_step {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length)
    {cur next : AccountView} (hCur : cur = accPtr ACC_MEM_LO specs k)
    (hStep : AccountView.nextCursor cur s = .ok next s) :
    next = accPtr ACC_MEM_LO specs (k + 1) := by
  subst hCur
  rw [valid.nextCursor_at hk] at hStep
  exact (SvmStep.ok.inj hStep).1.symm
/-- Parsing and all twelve fixed cursors identify the thirteen nonduplicate entry slots. -/
theorem takeover_entry_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {vault pfl perc fee victim : AccountView} (bounds : AgaveTxBounds c metas signers ix)
    (entry : TakeoverEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) vault pfl perc fee victim) :
    ∃ b : TxSlotBundle c metas signers ix progId 13, (∀ i, b.nonDup i = true) ∧
      [vault, entry.amm, entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault,
        entry.token, pfl, entry.auth, perc, entry.feed] = (List.range 13).map b.slotPtr ∧
      entry.count.toNat = metas.length := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  have fields := (SvmStep.ok.inj (entry.parsed.symm.trans valid.parseIxOnly_valid)).1
  have countEq := congrArg Prod.fst fields
  have e0 : vault = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 := congrArg (fun p => p.2.1) fields
  have count : entry.count.toNat = metas.length := by
    dsimp only at countEq
    rw [countEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64, txAccSpecs_length]
  have enough : 13 ≤ (txAccSpecs c metas signers).length := by
    have le := UInt64.le_iff_toNat_le.mp entry.enough.1
    change 13 ≤ entry.count.toNat at le
    rw [count, ← txAccSpecs_length] at le
    exact le
  have e1 := cursor_step valid (by omega) e0 entry.cursor0
  have e2 := cursor_step valid (by omega) e1 entry.cursor1
  have e3 := cursor_step valid (by omega) e2 entry.cursor2
  have e4 := cursor_step valid (by omega) e3 entry.cursor3
  have e5 := cursor_step valid (by omega) e4 entry.cursor4
  have e6 := cursor_step valid (by omega) e5 entry.cursor5
  have e7 := cursor_step valid (by omega) e6 entry.cursor6
  have e8 := cursor_step valid (by omega) e7 entry.cursor7
  have e9 := cursor_step valid (by omega) e8 entry.cursor8
  have e10 := cursor_step valid (by omega) e9 entry.cursor9
  have e11 := cursor_step valid (by omega) e10 entry.cursor10
  have e12 := cursor_step valid (by omega) e11 entry.cursor11
  have slotList : [vault, entry.amm, entry.dex, entry.market, victim, fee, entry.mint,
      entry.dexVault, entry.token, pfl, entry.auth, perc, entry.feed] =
      (List.range 13).map (accPtr ACC_MEM_LO (txAccSpecs c metas signers)) := by
    simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
    rfl
  let b : TxSlotBundle c metas signers ix progId 13 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using enough
    hNonDup := fun i _ => nonDup_of_marker_on_validInput valid
      (Nat.lt_of_lt_of_le i.isLt enough)
      (entry.markers _ (slotList ▸ List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)) }
  exact ⟨b, fun _ => rfl, slotList, count⟩
/-- Stack intervals transport the canonical readonly cursor path unchanged. -/
theorem takeover_trail_path_stack {s t : SvmState} {cur : AccountView} {trail : List AccountView}
    (frame : MemStackOr s t (fun _ => False)) (path : TakeoverTrailPath s cur trail) :
    TakeoverTrailPath t cur trail := by
  induction path with
  | nil cur => exact .nil cur
  | last cur window => exact .last cur window
  | step window cursor tail ih => exact .step window (takeover_cursor_stack frame window cursor) ih
/-- Readonly trail marshaling retains callback and linked-program configuration. -/
theorem takeover_trail_config (cur : AccountView) (metas infos : Ptr) (i count : UInt64) :
    TakeoverConfig (appendTrailReadonlyLoop cur metas infos i count) := by
  induction cur, i using appendTrailReadonlyLoop.induct count with
  | case1 cur i small more ih =>
    rw [appendTrailReadonlyLoop, dite_eq_left small, ite_eq_left more]
    exact TakeoverConfig.bind (TakeoverConfig.pureM SvmPeel.PureOp.pureM) fun _ =>
      TakeoverConfig.bind (TakeoverConfig.write_meta _ _ _ _) fun _ =>
      TakeoverConfig.bind (TakeoverConfig.info _ _) fun _ =>
      TakeoverConfig.ite _ (fun _ => TakeoverConfig.bind (TakeoverConfig.pureM SvmPeel.PureOp.pureM) ih)
        (fun _ => TakeoverConfig.pureM (PureM.pure ()))
  | case2 cur i small done =>
    rw [appendTrailReadonlyLoop, dite_eq_left small, ite_eq_right done]
    exact TakeoverConfig.pureM (PureM.pure ())
  | case3 cur i done =>
    rw [appendTrailReadonlyLoop, dite_eq_right done]
    exact TakeoverConfig.pureM (PureM.pure ())
/-- The actual liquidation helper retains callback and linked-program configuration. -/
theorem takeover_liquidate_config (perc trail : AccountView) (accs qty vk count : Ptr) (bump : UInt8) :
    TakeoverConfig (cpiTakeoverLiquidateSigned perc accs qty vk bump trail count) := by
  unfold cpiTakeoverLiquidateSigned
  iterate 10 refine TakeoverConfig.bind (TakeoverConfig.pureM SvmPeel.PureOp.pureM) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.alloc _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store8 _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store8 _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store64 _ _ _) (fun _ => ?_)
  iterate 9 refine TakeoverConfig.bind (TakeoverConfig.write_meta _ _ _ _) (fun _ => ?_)
  iterate 9 refine TakeoverConfig.bind (TakeoverConfig.info _ _) (fun _ => ?_)
  apply TakeoverConfig.ite (0 < count)
  · intro _
    refine TakeoverConfig.bind (takeover_trail_config _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
    exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
  · intro _
    refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
    exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
theorem takeover_liquidate_payload_wire
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState} {trails : List AccountView}
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64), AccWindow (s.readU64 (accs + k)))
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) : ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ perc ⟨buf + 1840, 10⟩
        (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (takeoverBaseViews s accs ++ trails) ∧ SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1840) = IxOp.liquidate ∧ buf.toNat + 1928 = s.stackSp.toNat :=
  takeover_liquidate_payload_wire_core room hi windows trailing trailLength trailPath run
theorem takeover_deposit_tail_payload_wire
    {perc dex pfl auth fee mint dv tok : AccountView} {amount : UInt64} {vk : Ptr} {bump : UInt8} {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [dex, pfl, auth, fee, mint, dv, tok], AccWindow a)
    (run : Percolator.Verify.AbstractVaultWithdrawCpi.vtTail
      perc dex pfl auth fee mint dv tok IxOp.depositCollateral amount vk bump s = .ok () t) : ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        [(dex, 1, 0), (pfl, 1, 0), (auth, 0, 1), (fee, 1, 0),
          (mint, 0, 0), (dv, 1, 0), (tok, 0, 0)] [dex, pfl, auth, fee, mint, dv, tok] ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1120) = IxOp.depositCollateral ∧
      buf.toNat + 1208 = s.stackSp.toNat :=
  takeover_deposit_tail_payload_wire_core room hi windows run
/-- The compiled fee-sweep helper has the same concrete seven-account wire. -/
theorem takeover_deposit_payload_wire {perc : AccountView} {accs vk : Ptr} {amount : UInt64} {bump : UInt8}
    {s t : SvmState} (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), AccWindow (s.readU64 (accs + k)))
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) : ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        (Percolator.Verify.AbstractVaultWithdrawCpi.vtEntries
          (s.readU64 (accs + 0)) (s.readU64 (accs + 8)) (s.readU64 (accs + 16))
          (s.readU64 (accs + 24)) (s.readU64 (accs + 32)) (s.readU64 (accs + 40)) (s.readU64 (accs + 48)))
        ([0, 8, 16, 24, 32, 40, 48].map (fun k => s.readU64 (accs + k))) ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1120) = IxOp.depositCollateral ∧
      buf.toNat + 1208 = s.stackSp.toNat := by
  rw [Percolator.Verify.AbstractVaultWithdrawCpi.body_shape] at run
  refine takeover_deposit_tail_payload_wire room hi (fun a member => ?_) run
  have mapped : a ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => s.readU64 (accs + k)) := member
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mapped
  exact windows k hk
theorem accWindows_of_slots {ι : Type} {L : OriginalSlotLayout ι} {s : SvmState} {accs : Ptr} {ks : List UInt64}
    (slots : ∀ k ∈ ks, ∃ i, s.readU64 (accs + k) = L.slotPtr i) :
    ∀ k ∈ ks, AccWindow (s.readU64 (accs + k)) := by
  intro k member
  obtain ⟨i, eq⟩ := slots k member
  exact eq ▸ slot_accWindow L i
end Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit."
