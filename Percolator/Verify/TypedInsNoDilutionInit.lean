import Percolator.Verify.TypedInsNoDilutionAssignSwap

/-!
Full Op 0 `InitPool` linked-tx commit effect (`ins_init_linked_commit_effect`) on
`serializeLinkedCoreTx` under `AuthenticCpi` with `w.progId ≠ systemProgId`: derives `fresh`,
`(c.acctOrEmpty fresh).data.size = 0`, post-commit `MAGIC_INS_POOL` readback, and
`AccountFrame c (commitTx c metas sg post) (fun k => k = fresh)`.
-/
namespace Percolator.Verify.TypedInsNoDilutionInit

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedSameSlotPoolInsSys
open Percolator.Verify.TypedInsNoDilutionSwap
open Percolator.Verify.TypedInsNoDilutionReplay
open Percolator.Verify.TypedInsNoDilutionSysSwap
open Percolator.Verify.TypedInsNoDilutionAssignSwap

private def insFill (pool market dex mint core : AccountView) (bump kind : UInt8)
    (cooldown delay marketId : UInt64) : SolanaM Unit := do
  let data := pool.dataPtr
  CPI.zeroWords data 0 (InsPoolOff.size >>> 3)
  storeU32 data InsPoolOff.magic MAGIC_INS_POOL
  storeU8 data InsPoolOff.bump bump
  storeU8 data InsPoolOff.poolKind kind
  storeU64 data InsPoolOff.cooldownSlots cooldown
  storeU64 data InsPoolOff.totalShares 0
  storeU64 data InsPoolOff.withdrawDelaySlots delay
  storeU64 data InsPoolOff.marketId marketId
  pubkeyCopy (data + InsPoolOff.percolatorProg) core.keyPtr
  pubkeyCopy (data + InsPoolOff.dex) dex.keyPtr
  pubkeyCopy (data + InsPoolOff.market) market.keyPtr
  pubkeyCopy (data + InsPoolOff.quoteMint) mint.keyPtr
  log64 EVT_INS_INIT cooldown bump.toUInt64 delay 0

private theorem insFill_frame {pool market dex mint core : AccountView} {bump kind : UInt8}
    {cooldown delay marketId : UInt64} {s t : SvmState} (valid : SpanValid pool.dataPtr InsPoolOff.size)
    (run : insFill pool market dex mint core bump kind cooldown delay marketId s = .ok () t) :
    MemStackOr s t (inSpan pool.dataPtr InsPoolOff.size) ∧
      t.readU32 (pool.dataPtr + InsPoolOff.magic) = MAGIC_INS_POOL := by
  unfold insFill at run
  svm_symexec run
  exact ⟨by svm_pres_close, by svm_pres_close⟩

private theorem ins_init_split {input : Ptr} {s t : SvmState}
    (run : InsuranceModule.handleInitPool input s = .ok () t) :
    ∃ (pool payer market dex mint core system : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict7 input PErr.aliasedAccounts s = .ok (pool, payer, market, dex, mint, core, system, ix, pid) s ∧
      s.readU8 (pool + ABI.accIsWritableOffset) ≠ 0 ∧ accKey s system = systemProgId ∧
      s.readU64 (pool + ABI.accDataLenOffset) = 0 ∧
      ∃ (delay : UInt64) (kind : UInt8) (top allocated assigned : SvmState),
        (if s.readU64 (pool + ABI.accLamportsOffset) < s.readU64 (ix.ptr + 10) then
          CPI.systemTransfer system payer pool
            (s.readU64 (ix.ptr + 10) - s.readU64 (pool + ABI.accLamportsOffset)) s = .ok () top
        else top = s) ∧
        systemAllocateInsPoolSigned system pool InsPoolOff.size market.keyPtr (ix.ptr + 2)
          delay (s.readU8 (ix.ptr + 1)) (poolTag kind) top = .ok () allocated ∧
        systemAssignInsPoolSigned system pool pid market.keyPtr (ix.ptr + 2)
          delay (s.readU8 (ix.ptr + 1)) (poolTag kind) allocated = .ok () assigned ∧
        insFill pool market dex mint core (s.readU8 (ix.ptr + 1)) kind
          (s.readU64 (ix.ptr + 2)) delay (s.readU64 (market.dataPtr + MktOff.marketId)) assigned = .ok () t := by
  unfold InsuranceModule.handleInitPool at run
  svm_symexec run
  have opt64 : ∀ {β : Type} {p : Ptr} {off : UInt64} {cond : Prop} [Decidable cond]
      {f : UInt64 → SolanaM β} {r : β} {u v : SvmState},
      (if cond then loadU64 p off >>= f else pure 0 >>= f) u = .ok r v → ∃ x, f x u = .ok r v := by
    intro _ _ _ cond _ _ _ _ _ hr
    by_cases hc : cond
    · simp only [hc, ite_true] at hr
      exact ⟨_, SvmPeel.bind_loadU64_ok hr⟩
    · exact ⟨0, by simpa only [hc, ite_false, pure_bind] using hr⟩
  have opt8 : ∀ {β : Type} {p : Ptr} {off : UInt64} {cond : Prop} [Decidable cond]
      {f : UInt8 → SolanaM β} {r : β} {u v : SvmState},
      (if cond then loadU8 p off >>= f else pure 0 >>= f) u = .ok r v → ∃ x, f x u = .ok r v := by
    intro _ _ _ cond _ _ _ _ _ hr
    by_cases hc : cond
    · simp only [hc, ite_true] at hr
      exact ⟨_, SvmPeel.bind_loadU8_ok hr⟩
    · exact ⟨0, by simpa only [hc, ite_false, pure_bind] using hr⟩
  obtain ⟨delay, run⟩ := opt64 run
  obtain ⟨kind, run⟩ := opt8 run
  svm_symexec run
  refine ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId, hparse, hreq_2, hsysProg,
    hreq_10, delay, kind, ?_⟩
  split at run
  · rename_i hc
    obtain ⟨⟨⟩, top, transfer, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, allocated, allocate, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, assigned, assign, fill⟩ := (bind_ok_iff ..).mp run
    exact ⟨top, allocated, assigned, by simpa only [hc, ite_true] using transfer, allocate, assign, fill⟩
  · rename_i hc
    obtain ⟨⟨⟩, allocated, allocate, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, assigned, assign, fill⟩ := (bind_ok_iff ..).mp run
    exact ⟨s, allocated, assigned, by simp only [hc, ite_false], allocate, assign, fill⟩

private theorem accKey_swap (s : SvmState) (p : AccountView) (h2 : VerifyCpiHandler)
    (lp2 : List (List UInt8)) :
    accKey { s with cpiHandler := h2, linkedCalleeProgs := lp2 } p = accKey s p := rfl

private theorem stackSp_swap (s : SvmState) (h2 : VerifyCpiHandler) (lp2 : List (List UInt8)) :
    ({ s with cpiHandler := h2, linkedCalleeProgs := lp2 }).stackSp = s.stackSp := rfl

private theorem ins_nodil_slot1_ne_slot0 {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {progId : Pubkey} {u : SvmState}
    (b : TxSlotBundle c metas sg ix progId 7)
    (hs : u.mem = b.sPre.mem) (nd : ∀ i, b.nonDup i = true) :
    accKey u (b.slotPtr (1 : Fin 7).val) ≠ accKey u (b.slotPtr (0 : Fin 7).val) := by
  have hS : ∀ p, accKey u p = accKey b.sPre p := fun p => by
    simp only [accKey, readPubkey, SvmState.readU64, SvmState.readU32, hs]
  rw [hS, hS]
  exact fun h => b.key_ne (by decide : (1 : Fin 7) ≠ 0) (nd 1) (nd 0)
    ((b.slot_info (nd 1)).2.2.2.1.symm.trans (h.trans (b.slot_info (nd 0)).2.2.2.1))

/-- Op 0 (`handleInitPool`) on `serializeLinkedCoreTx` under `AuthenticCpi` (`w.progId ≠ systemProgId`)
only touches one fresh 0-byte slot, stamps it `MAGIC_INS_POOL`, and frames all other accounts. -/
theorem ins_init_linked_commit_effect {w : TypedWorld} {t : Tracking w} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {post : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (hAuth : AuthenticCpi w hCpi) (hCoreNeSys : w.progId ≠ systemProgId)
    (run : InsuranceModule.handleInitPool ACC_MEM_LO
      (serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi) = .ok () post) :
    ∃ fresh, (c.acctOrEmpty fresh).data.size = 0 ∧
      (∀ a', (commitTx c metas sg post).accts fresh = some a' →
        4 ≤ a'.data.size → a'.data.size ≤ 10240 → byteArrayReadU32 a'.data 0 = MAGIC_INS_POOL) ∧
      AgaveAuto.AccountFrame c (commitTx c metas sg post) (fun k => k = fresh) := by
  let s := serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi
  have hSDef : { s with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] } =
      serializeTxWithCpi c metas sg ix t.moduleId defaultCpiHandler := rfl
  obtain ⟨pool, payer, market, dex, mint, core, system, slice, pid, parsed, writableGuard, sysId, empty,
    delay, kind, top, allocated, assigned, topup, allocate, assign, fill⟩ := ins_init_split run
  have valid := serializeLinkedCoreTx_valid_input_of_bounds w.progId c metas sg ix t.moduleId hCpi bounds
  obtain ⟨_, count, rfl, rfl, _, _, _, _, rfl, _, _, nd0, nd1, nd2, nd3, nd4, nd5, nd6⟩ :=
    valid.parseStrict7_ok parsed
  let b : TxSlotBundle c metas sg ix t.moduleId 7 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using count
    hNonDup := fun i _ => by
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
          i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
      rcases cases with eq | eq | eq | eq | eq | eq | eq
      all_goals simp only [eq]
      all_goals assumption }
  have nd : ∀ i : Fin 7, b.nonDup i = true := fun _ => rfl
  have pol := defaultCpiHandler_satisfies_cpiPolicyAgave t.moduleId
  have room : MathSpecs.StackRoom s 848 := ⟨show 848 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  have header (i : Fin 7) : SpanValid (b.slotPtr i.val) 88 := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := i) (by
      change 88 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)) (nd i)
  have poolMem : SpanValid (b.slotPtr 0) 256 := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := 0) (by
      change 256 ≤ 88 + (b.acct 0).data.size + 10240
      omega)) (nd 0)
  have poolData : SpanValid (b.dataPtr 0) InsPoolOff.size := FrameAuto.slot_spanValid
    (FrameAuto.slot_data_span (b := b) (i := 0) (nd 0) (by
      change 168 ≤ (b.acct 0).data.size + 10240
      omega)) (nd 0)
  have hSH : s.cpiHandler = calleeLinkedProgramCpiHandler w.progId Core.dispatch defaultCpiHandler := hAuth
  have hSLk : s.linkedCalleeProgs = [pubkeyToBytes w.progId] := rfl
  have topEffect : MemStackOr s top (fun x => inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.slotPtr 0 + ABI.accLamportsOffset) 8 x) ∧ MathSpecs.StackRoom top 648 ∧
      top.cpiHandler = hCpi ∧ top.linkedCalleeProgs = [pubkeyToBytes w.progId] := by
    split at topup
    · obtain ⟨hSw, hH1, hLk1⟩ := systemTransfer_swap_sys (s := s) hCoreNeSys hSH hSLk
        ⟨Nat.le_trans (by decide) room.1, room.2⟩ (header 6) sysId topup
      have hRoom200 : 200 ≤ ({ s with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] }).stackSp.toNat := by
        rw [stackSp_swap]
        exact Nat.le_trans (by decide) room.1
      have hRoomHi : ({ s with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] }).stackSp.toNat ≤
          STACK_MEM_HI.toNat := by
        rw [stackSp_swap]
        exact room.2
      obtain ⟨stackEq, _, _, _, _, _, _, _, _, _, _, fr⟩ := systemTransfer_ok
        (s := { s with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] }) pol rfl
        hRoom200 hRoomHi (b.slot_info (nd 6)).1 (Nat.le_of_lt (header 6).2)
        ((accKey_swap s (b.slotPtr 6) defaultCpiHandler []).trans sysId)
        (b.slot_info (nd 1)).1 (Nat.le_of_lt (header 1).2) (b.slot_info (nd 0)).1
        (Nat.le_of_lt (header 0).2) (FrameAuto.slots_disjoint
          (FrameAuto.slot_subspan (nd 1) (by
            change 72 + 8 ≤ 88 + (b.acct 1).data.size + 10240
            omega))
          (FrameAuto.slot_subspan (nd 0) (by
            change 72 + 8 ≤ 88 + (b.acct 0).data.size + 10240
            omega))
          (by decide) (nd 1) (nd 0)) (ins_nodil_slot1_ne_slot0 b rfl nd) hSw
      have sub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 200) (Nat.le_trans (by decide) room.1)
      have hTopSp : top.stackSp = s.stackSp - 200 := stackEq
      refine ⟨fun x hx => fr x hx, ⟨?_, ?_⟩, hH1, hLk1⟩
      · rw [hTopSp, sub]
        change 648 ≤ STACK_MEM_HI.toNat - 200
        decide
      · rw [hTopSp, sub]
        exact Nat.le_trans (Nat.sub_le _ _) room.2
    · subst top
      exact ⟨MemStackOr.refl _ _, ⟨Nat.le_trans (by decide) room.1, room.2⟩, rfl, rfl⟩
  obtain ⟨topFrame, topRoom, topH, topLk⟩ := topEffect
  have lamDirty (i : Fin 7) (hi : i.val ∈ [0, 1]) {x : Ptr}
      (hx : inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) : b.inDirtySlots [0, 1] x := by
    refine ⟨i, hi, nd i, ?_⟩
    have wSp := FrameAuto.slot_subspan (b := b) (i := i) (w := 8) (off := ABI.accLamportsOffset) (nd i)
      (by
        change 72 + 8 ≤ 88 + (b.acct i).data.size + 10240
        omega)
    exact ⟨Nat.le_trans wSp.1 hx.1, Nat.lt_of_lt_of_le hx.2 wSp.2⟩
  have topDirty : MemStackOr s top (b.inDirtySlots [0, 1]) :=
    topFrame.weaken fun _ h => h.elim (lamDirty 1 (by decide)) (lamDirty 0 (by decide))
  have sysKeyOf {u : SvmState} (fr : MemStackOr s u (b.inDirtySlots [0, 1])) :
      accKey u (b.slotPtr 6) = systemProgId := by
    have kept := (b.slot_unchanged_of_memStackOr fr (nd 6) (by decide)).1
    have sz := (b.slot_info (nd 6)).2.1
    have rd := kept.readPubkey (b.slot_spanValid (nd 6)).2 (off := ABI.accKeyOffset) (by
      change 8 + 32 ≤ (UInt64.ofNat (88 + (b.acct 6).data.size)).toNat
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega)
    exact rd.symm.trans sysId
  obtain ⟨allocSw, allocH, allocLk⟩ := systemAllocate_swap_sys (s := top) hCoreNeSys (topH.trans hAuth) topLk
    ⟨Nat.le_trans (by decide) topRoom.1, topRoom.2⟩ (header 6) (sysKeyOf topDirty) allocate
  obtain ⟨allocFr, allocSp, _⟩ := alloc_frame
    (s := { top with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] })
    pol ⟨Nat.le_trans (by decide) topRoom.1, topRoom.2⟩
    poolMem (header 6) (sysKeyOf topDirty) allocSw
  have slot0Sub {x : Ptr} (hx : inSpan (b.slotPtr 0) 256 x) : b.inDirtySlots [0] x :=
    ⟨0, by decide, nd 0, hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by
      change 256 ≤ 88 + (b.acct 0).data.size + 10240
      omega) _)⟩
  have allocDirty : MemStackOr top allocated (b.inDirtySlots [0]) :=
    (show MemStackOr top allocated _ from fun x hx => allocFr x hx).weaken fun _ h => slot0Sub (h.elim
      (poolMem.inSpan_sub (by decide : ABI.accDataLenOffset.toNat + (8 : UInt64).toNat ≤ 256))
      fun hd => by
        have pd := dataPtr_toNat_of_lt (a := b.slotPtr 0) (FrameAuto.header_end_lt (b := b) (i := 0) (nd 0))
        change (b.slotPtr 0).toNat ≤ _ ∧ _ < (b.slotPtr 0).toNat + 256
        change (b.dataPtr 0).toNat ≤ _ ∧ _ < (b.dataPtr 0).toNat + 168 at hd
        change (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 at pd
        omega)
  have beforeAssign := topDirty.trans_same (allocDirty.weaken fun _ h => by
    rcases h with ⟨i, hi, ndi, hit⟩
    exact ⟨i, by
      rw [List.mem_singleton.mp hi]
      decide, ndi, hit⟩)
  have sub312 := u64_sub_toNat_noWrap (a := top.stackSp) (b := 312) (Nat.le_trans (by decide) topRoom.1)
  have hAllocSp : allocated.stackSp = top.stackSp - 312 := allocSp
  have allocRoom : MathSpecs.StackRoom allocated 336 :=
    ⟨by
      rw [hAllocSp, sub312]
      have := topRoom.1
      change 336 ≤ top.stackSp.toNat - 312
      omega, by
      rw [hAllocSp, sub312]
      exact Nat.le_trans (Nat.sub_le _ _) topRoom.2⟩
  obtain ⟨assgnSw, _, _⟩ := systemAssign_swap_sys (s := allocated) hCoreNeSys
    (allocH.trans (topH.trans hAuth)) (allocLk.trans topLk) allocRoom (header 6) (sysKeyOf beforeAssign) assign
  obtain ⟨assgnFr, _, _⟩ := assign_frame
    (s := { allocated with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] })
    pol allocRoom (header 0) (header 6) (sysKeyOf beforeAssign) assgnSw
  have assgnDirty : MemStackOr allocated assigned (b.inDirtySlots [0]) :=
    (show MemStackOr allocated assigned _ from fun x hx => assgnFr x hx).weaken fun _ h =>
      slot0Sub (poolMem.inSpan_sub (by decide : ABI.accOwnerOffset.toNat + (32 : UInt64).toNat ≤ 256) h)
  obtain ⟨fillFr, fillMagic⟩ := insFill_frame poolData fill
  have fillDirty : MemStackOr assigned post (b.inDirtySlots [0]) :=
    fillFr.weaken fun _ h => slot0Sub (by
      have pd := dataPtr_toNat_of_lt (a := b.slotPtr 0) (FrameAuto.header_end_lt (b := b) (i := 0) (nd 0))
      change (b.slotPtr 0).toNat ≤ _ ∧ _ < (b.slotPtr 0).toNat + 256
      change (b.dataPtr 0).toNat ≤ _ ∧ _ < (b.dataPtr 0).toNat + 168 at h
      change (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 at pd
      omega)
  let W := fun x => b.inDirtySlots [0] x ∨ inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x
  have wholeFrame : MemStackOr s post W :=
    (((topFrame.weaken fun _ h => h.elim Or.inr fun hit => Or.inl (slot0Sub (poolMem.inSpan_sub
      (by decide : ABI.accLamportsOffset.toNat + (8 : UInt64).toNat ≤ 256) hit))).trans_same
      (allocDirty.weaken fun _ => Or.inl)).trans_same (assgnDirty.weaken fun _ => Or.inl)).trans_same
      (fillDirty.weaken fun _ => Or.inl)
  have avoid : AgaveAuto.SlotsAvoid c metas sg (fun k => k = b.key 0) W :=
    (TypedSimpleWire.disj_of_inDirtySlots b (fun k => k = b.key 0) (dirty := [0]) fun i hi =>
      congrArg b.key (Fin.ext (List.mem_singleton.mp hi))).union (TypedSimpleWire.lamports_avoid b (nd 1))
  have emptySize : (c.acctOrEmpty (b.key 0)).data.size = 0 := by
    have lenEq := (b.slot_info (nd 0)).2.2.2.2.2.2.1
    simp only [Fin.val_zero] at lenEq
    have sizeBound := bounds.2.1 (b.accMeta 0) (List.getElem_mem (Nat.lt_of_lt_of_le (by decide : 0 < 7) b.hLen))
    change (b.acct 0).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at sizeBound
    have natLen : (b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat = 0 := congrArg UInt64.toNat empty
    rw [lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at natLen
    exact natLen
  refine ⟨b.key 0, emptySize, fun a' ha' hSz4 hSzLe => ?_, AgaveAuto.accountFrame_of_avoid bounds rfl wholeFrame avoid⟩
  have writable : metaIsWritable metas (b.key 0) = true :=
    (b.slot_info (nd 0)).2.2.2.2.2.2.2.2.1.mp writableGuard
  have hRead := commitTx_slot_readU32 c metas sg post (j := 0)
    (Nat.lt_of_lt_of_le (by decide : 0 < 7) b.hLen) rfl (b.hNonDup 0 (nd 0)) writable ha' 0 hSz4 (by
      have hInfo := (b.slot_info (nd 0)).2.1
      have hD0 := dataPtr_toNat_of_lt (a := b.slotPtr 0) (FrameAuto.header_end_lt (b := b) (i := 0) (nd 0))
      change (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)).toNat = (b.slotPtr 0).toNat + 88 at hD0
      change (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 < 2 ^ 64 at hInfo
      omega)
  simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, InsPoolOff.magic] using hRead.trans fillMagic

#print axioms ins_init_linked_commit_effect
end Percolator.Verify.TypedInsNoDilutionInit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsNoDilutionInit."
