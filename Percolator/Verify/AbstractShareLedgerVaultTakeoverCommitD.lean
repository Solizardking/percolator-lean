import Percolator.Verify.AbstractShareLedgerVaultTakeoverCommitC
namespace Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover
private theorem calls_of_wire {ι : Type} {L : OriginalSlotLayout ι} {progId : Pubkey}
    {s u t : SvmState} {buf : Ptr} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {budget : Nat}
    (env : CpiAgaveTxStrict progId L s.cpiHandler) (unlinked : s.linkedCalleeProgs = [])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (cfg : t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs)
    (wire : CpiInvokeSpec s u call program ix entries views)
    (ok : SignedCpiCallSpec call u t) (sc : CpiScratchFrame buf s.stackSp s u)
    (binding : ∀ a ∈ views, ∃ i, a = L.slotPtr i) (reject : defaultCpiHandler u.mem (call.inv u) = (1, u.mem))
    (bufEq : buf.toNat + budget = s.stackSp.toNat) : TakeoverCalls L progId s t ∧ MathSpecs.StackStep s t budget ∧
      t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  have cfgCall := takeover_call_config ok.run
  have noLinked : u.linkedCalleeProgs = [] := cfgCall.2.1.symm.trans (cfg.2.trans unlinked)
  have direct : cpiModeOf u (call.inv u) = .direct := by
    simp only [cpiModeOf, noLinked, List.contains_nil, Bool.false_eq_true, ite_false]
  have step : OriginalSlotCall L call u t := originalSlot_call_of_wire wire binding ok direct (sc.handler ▸ env.2)
  have scratch : MemStackOr s u (fun _ => False) := fun x outside =>
    sc.agreeAccMem hi x (Nat.le_of_not_gt fun lt => outside (Or.inl lt))
  have stack : MathSpecs.StackStep s t budget := by
    unfold MathSpecs.StackStep
    rw [cfgCall.2.2, sc.sp]
    exact ⟨by omega, by omega⟩
  exact ⟨.seq (.stack scratch) (.cpi (sc.handler ▸ env.1) step reject), stack, cfg⟩
/-- The compiled liquidation wire instantiates the accepted-call relation and its stack budget. -/
theorem takeover_liquidate_calls {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8}
    {s t : SvmState} {trails : List AccountView}
    (env : CpiAgaveTxStrict progId L s.cpiHandler) (unlinked : s.linkedCalleeProgs = [])
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64), ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails) (trailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i)
    (marketLen : s.readU64 (s.readU64 (accs + 8) + ABI.accDataLenOffset) = MktOff.size)
    (dexNeMarket : accKey s (s.readU64 (accs + 0)) ≠ accKey s (s.readU64 (accs + 8)))
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    TakeoverCalls L progId s t ∧ MathSpecs.StackStep s t 1928 ∧
      t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  obtain ⟨buf, u, wire, ok, sc, opcode, bufEq⟩ := takeover_liquidate_payload_wire room hi
    (accWindows_of_slots slots) trailing trailLength trailPath run
  have binding : ∀ a ∈ takeoverBaseViews s accs ++ trails, ∃ i, a = L.slotPtr i := by
    intro a member
    rcases List.mem_append.mp member with base | extra
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp base
      exact slots k hk
    · exact trailSlots a extra
  have infos : (CpiCallArgs.mk buf (buf + 440) (9 + count) (buf + 1856 + 56) 1 |>.inv u).infos =
      expectedCpiInfo s (buf + 440) (s.readU64 (accs + 0)) ::
      expectedCpiInfo s (buf + 496) (s.readU64 (accs + 8)) ::
      expectedCpiInfosList s (buf + 552)
        ([s.readU64 (accs + 16), s.readU64 (accs + 24), s.readU64 (accs + 32),
          s.readU64 (accs + 40), s.readU64 (accs + 48), s.readU64 (accs + 56),
          s.readU64 (accs + 64)] ++ trails) := by
    rw [wire.infos]
    simp only [takeoverBaseViews, List.map_cons, List.map_nil, List.cons_append,
      expectedCpiInfosList, u64_add_assoc, UInt64.reduceAdd]
  have reject : defaultCpiHandler u.mem
      (CpiCallArgs.mk buf (buf + 440) (9 + count) (buf + 1856 + 56) 1 |>.inv u) = (1, u.mem) := by
    apply vault_takeover_cpi_default_rejects wire.dataLen (wire.dataPtr ▸ opcode)
    intro dex market rest' hRes
    have hA0 := accWindows_of_slots slots 0 (by simp)
    have hA8 := accWindows_of_slots slots 8 (by simp)
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hKOff0 : (AccountView.keyPtr (s.readU64 (accs + 0))).toNat = (s.readU64 (accs + 0)).toNat + 8 := by
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by
        rw [h8]
        omega), h8]
    have hKOff8 : (AccountView.keyPtr (s.readU64 (accs + 8))).toNat = (s.readU64 (accs + 8)).toNat + 8 := by
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by
        rw [h8]
        omega), h8]
    have hK0 : readPubkey u (AccountView.keyPtr (s.readU64 (accs + 0))) = accKey s (s.readU64 (accs + 0)) :=
      readPubkey_eq_of_memEqRange (a := AccountView.keyPtr (s.readU64 (accs + 0))) (by omega) fun x hx =>
        sc.agreeAccMem hi x (by
          unfold inSpan at hx
          omega)
    have hK8 : readPubkey u (AccountView.keyPtr (s.readU64 (accs + 8))) = accKey s (s.readU64 (accs + 8)) :=
      readPubkey_eq_of_memEqRange (a := AccountView.keyPtr (s.readU64 (accs + 8))) (by omega) fun x hx =>
        sc.agreeAccMem hi x (by
          unfold inSpan at hx
          omega)
    have hNe : memEq32 u.mem (AccountView.keyPtr (s.readU64 (accs + 0)))
        (AccountView.keyPtr (s.readU64 (accs + 8))) = false := by
      rw [Bool.eq_false_iff]
      intro hEq
      exact dexNeMarket (hK0.symm.trans (((memEq32_iff_readPubkey u _ _).mp hEq).trans hK8))
    unfold resolveDefaultCpiInfos at hRes
    split at hRes
    · cases hRes
    · rw [wire.metas, infos] at hRes
      dsimp only [takeoverBaseEntries, List.cons_append] at hRes
      rw [expectedCpiMetasList, expectedCpiMeta, resolveCpiMetaInfos] at hRes
      rw [List.find?_cons, show (expectedCpiInfo s (buf + 440) (s.readU64 (accs + 0))).keyPtr =
          AccountView.keyPtr (s.readU64 (accs + 0)) from rfl, memEq32_self] at hRes
      dsimp only at hRes
      rw [expectedCpiMetasList, expectedCpiMeta, resolveCpiMetaInfos] at hRes
      rw [List.find?_cons, show (expectedCpiInfo s (buf + 440) (s.readU64 (accs + 0))).keyPtr =
          AccountView.keyPtr (s.readU64 (accs + 0)) from rfl, hNe] at hRes
      rw [List.find?_cons, show (expectedCpiInfo s (buf + 496) (s.readU64 (accs + 8))).keyPtr =
          AccountView.keyPtr (s.readU64 (accs + 8)) from rfl, memEq32_self] at hRes
      dsimp only at hRes
      generalize resolveCpiMetaInfos _ _ _ = resTl at hRes
      cases resTl with
      | none => cases hRes
      | some tl =>
        have hm := (List.cons.inj (List.cons.inj (Option.some.inj hRes)).2).1
        intro eq82
        rw [← hm] at eq82
        change s.readU64 (s.readU64 (accs + 8) + ABI.accDataLenOffset) = 82 at eq82
        rw [marketLen] at eq82
        cases eq82
  exact calls_of_wire env unlinked hi (takeover_liquidate_config perc trail accs qty vk count bump s () t run)
    wire ok sc binding reject bufEq
/-- Fee checks preserve callback and linked-program configuration. -/
theorem takeover_fee_config (fee : AccountView) (victim mid gap preFee preRaw : Ptr) :
    TakeoverConfig (pvCheckTakeoverFee fee victim mid gap preFee preRaw) := by
  haveI : ∀ d mid i, SvmPeel.PureOp (pvLegRawByMid d mid i) :=
    fun d mid i => ⟨Percolator.Verify.AbstractVaultAmmRewards.pure_pvLegRawByMid d mid i⟩
  unfold pvCheckTakeoverFee pvTakeoverFeeCovers
  repeat'
    first
    | exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
    | exact TakeoverConfig.mulDivCeil _ _ _
    | refine TakeoverConfig.bind ?_ (fun _ => ?_)
    | refine TakeoverConfig.ite _ (fun _ => ?_) (fun _ => ?_)
/-- Allocating the sweep pointer array preserves runtime configuration. -/
theorem takeover_sweep_config (dex pfl auth fee mint dv tok : AccountView) :
    TakeoverConfig (takeoverSweepAccounts dex pfl auth fee mint dv tok) := by
  unfold takeoverSweepAccounts
  refine TakeoverConfig.bind (TakeoverConfig.alloc _) (fun _ => ?_)
  iterate 7 refine TakeoverConfig.bind (TakeoverConfig.store64 _ _ _) (fun _ => ?_)
  exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
/-- The seven-account sweep tail preserves callback and linked-program configuration. -/
theorem takeover_deposit_tail_config (perc dex pfl auth fee mint dv tok : AccountView)
    (amount vk : Ptr) (bump : UInt8) : TakeoverConfig (Percolator.Verify.AbstractVaultWithdrawCpi.vtTail
      perc dex pfl auth fee mint dv tok IxOp.depositCollateral amount vk bump) := by
  unfold Percolator.Verify.AbstractVaultWithdrawCpi.vtTail
  refine TakeoverConfig.bind (TakeoverConfig.alloc _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store8 _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store64 _ _ _) (fun _ => ?_)
  iterate 7 refine TakeoverConfig.bind (TakeoverConfig.write_meta _ _ _ _) (fun _ => ?_)
  iterate 7 refine TakeoverConfig.bind (TakeoverConfig.info _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
  exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
/-- The optional compiled sweep instantiates the same original-slot accepted-call relation. -/
theorem takeover_deposit_calls {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {perc : AccountView} {accs amount vk : Ptr} {bump : UInt8} {s t : SvmState}
    (env : CpiAgaveTxStrict progId L s.cpiHandler) (unlinked : s.linkedCalleeProgs = [])
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) :
    TakeoverCalls L progId s t ∧ MathSpecs.StackStep s t 1208 ∧
      t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  obtain ⟨buf, u, wire, ok, sc, opcode, bufEq⟩ := takeover_deposit_payload_wire room hi (accWindows_of_slots slots) run
  have tail := run
  rw [Percolator.Verify.AbstractVaultWithdrawCpi.body_shape] at tail
  have binding : ∀ a ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map
      (fun k => s.readU64 (accs + k)), ∃ i, a = L.slotPtr i := by
    intro a member
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp member
    exact slots k hk
  have reject : defaultCpiHandler u.mem
      (CpiCallArgs.mk buf (buf + 280) 7 (buf + 1136 + 56) 1 |>.inv u) = (1, u.mem) := by
    apply vault_deposit_cpi_default_rejects wire.dataLen
    rw [wire.dataPtr]
    exact opcode
  exact calls_of_wire env unlinked hi (takeover_deposit_tail_config _ _ _ _ _ _ _ _ _ _ _ s () t tail)
    wire ok sc binding reject bufEq
theorem mem_slots_of_eqs {ι : Type} {L : OriginalSlotLayout ι} {s : SvmState}
    {accs : Ptr} {ks : List UInt64} {vs : List AccountView}
    (hMap : ks.map (fun k => s.readU64 (accs + k)) = vs)
    (hSlots : ∀ v ∈ vs, ∃ i, v = L.slotPtr i) : ∀ k ∈ ks, ∃ i, s.readU64 (accs + k) = L.slotPtr i :=
  fun k hk => hSlots _ (hMap ▸ List.mem_map.mpr ⟨k, hk, rfl⟩)
end Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit."
