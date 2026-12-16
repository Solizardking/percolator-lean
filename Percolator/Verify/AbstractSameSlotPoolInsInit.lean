import Percolator.Verify.AbstractSameSlotPoolTrace
import LeanSVM.Verify.Hygiene
/-! # Chain-Level Frame for `InsuranceModule.handleInitPool` (Op 0, Issue #138) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractSameSlotPoolInsInit
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.InsuranceModule
open Percolator.Verify.AbstractShareLedgerTrace AbstractShareLedgerOps AbstractSameSlotPoolTypes
private def insFill (pool market dex mint core : AccountView) (bump kind : UInt8) (cd dl mktId : UInt64) :
    SolanaM Unit := do
  let data := pool.dataPtr
  CPI.zeroWords data 0 (InsPoolOff.size >>> 3)
  storeU32 data InsPoolOff.magic MAGIC_INS_POOL
  storeU8 data InsPoolOff.bump bump
  storeU8 data InsPoolOff.poolKind kind
  storeU64 data InsPoolOff.cooldownSlots cd
  storeU64 data InsPoolOff.totalShares 0
  storeU64 data InsPoolOff.withdrawDelaySlots dl
  storeU64 data InsPoolOff.marketId mktId
  pubkeyCopy (data + InsPoolOff.percolatorProg) core.keyPtr
  pubkeyCopy (data + InsPoolOff.dex) dex.keyPtr
  pubkeyCopy (data + InsPoolOff.market) market.keyPtr
  pubkeyCopy (data + InsPoolOff.quoteMint) mint.keyPtr
  log64 EVT_INS_INIT cd bump.toUInt64 dl 0
private theorem insFill_frame {pool market dex mint core : AccountView} {bump kind : UInt8} {cd dl mktId : UInt64} {s
    t : SvmState} (valid : SpanValid pool.dataPtr InsPoolOff.size) (run : insFill pool market dex mint core bump kind
    cd dl mktId s = .ok () t) : MemStackOr s t (inSpan pool.dataPtr InsPoolOff.size) ∧ t.readU32 (pool.dataPtr +
    InsPoolOff.magic) = MAGIC_INS_POOL := by
  unfold insFill at run
  svm_symexec run
  exact ⟨by svm_pres_close, by svm_pres_close⟩
private theorem ins_init_split {input : Ptr} {s t : SvmState} (run : InsuranceModule.handleInitPool input s = .ok () t)
    : ∃ (pool payer market dex mint core system : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr), Input.parseStrict7
    input PErr.aliasedAccounts s = .ok (pool, payer, market, dex, mint, core, system, ix, pid) s ∧ s.readU8 (pool +
    ABI.accIsWritableOffset) ≠ 0 ∧ accKey s system = systemProgId ∧ s.readU64 (pool + ABI.accDataLenOffset) = 0 ∧
    ∃ (dl : UInt64) (kind : UInt8) (top allocated assigned : SvmState), (if s.readU64 (pool + ABI.accLamportsOffset) <
    s.readU64 (ix.ptr + 10) then CPI.systemTransfer system payer pool (s.readU64 (ix.ptr + 10) - s.readU64 (pool +
    ABI.accLamportsOffset)) s = .ok () top else top = s) ∧ InsuranceModule.systemAllocateInsPoolSigned system pool
    InsPoolOff.size market.keyPtr (ix.ptr + 2) dl (s.readU8 (ix.ptr + 1)) (poolTag kind) top = .ok () allocated ∧
    InsuranceModule.systemAssignInsPoolSigned system pool pid market.keyPtr (ix.ptr + 2) dl (s.readU8 (ix.ptr + 1))
    (poolTag kind) allocated = .ok () assigned ∧ insFill pool market dex mint core (s.readU8 (ix.ptr + 1)) kind
    (s.readU64 (ix.ptr + 2)) dl (s.readU64 (market.dataPtr + MktOff.marketId)) assigned = .ok () t := by
  unfold InsuranceModule.handleInitPool at run
  svm_symexec run
  have opt {α β : Type} (z : α) {m : SolanaM α} {cond : Prop} [Decidable cond] (hm : ∀ {f : α → SolanaM β} {r : β}
      {u v : SvmState}, (m >>= f) u = .ok r v → ∃ x, f x u = .ok r v) {f : α → SolanaM β} {r : β} {u v : SvmState}
      (hr : (if cond then m >>= f else pure z >>= f) u = .ok r v) : ∃ x, f x u = .ok r v := if hc : cond then
    hm (by simpa only [hc, ite_true] using hr) else ⟨z, by simpa only [hc, ite_false, pure_bind] using hr⟩
  obtain ⟨dl, run⟩ := opt 0 (fun hr => ⟨_, SvmPeel.bind_loadU64_ok hr⟩) run
  obtain ⟨kind, run⟩ := opt 0 (fun hr => ⟨_, SvmPeel.bind_loadU8_ok hr⟩) run
  svm_symexec run
  refine ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId, hparse, hreq_2, hsysProg, hreq_10, dl, kind,
    ?_⟩
  split at run
  next hc => obtain ⟨⟨⟩, top, tr, run⟩ := (bind_ok_iff ..).mp run
             obtain ⟨⟨⟩, al, alR, run⟩ := (bind_ok_iff ..).mp run
             obtain ⟨⟨⟩, asg, asgR, fl⟩ := (bind_ok_iff ..).mp run
             exact ⟨top, al, asg, by simpa only [hc, ite_true] using tr, alR, asgR, fl⟩
  next hc => obtain ⟨⟨⟩, al, alR, run⟩ := (bind_ok_iff ..).mp run
             obtain ⟨⟨⟩, asg, asgR, fl⟩ := (bind_ok_iff ..).mp run
             exact ⟨s, al, asg, by simp only [hc, ite_false], alR, asgR, fl⟩
private theorem ins_init_whole_frame {progId : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix :
    ByteArray} {hCpi : VerifyCpiHandler} (b : TxSlotBundle c metas sg ix progId 7) (nd : ∀ i : Fin 7, b.nonDup i =
    true) (policy : CpiPolicyAgave progId hCpi) {s : SvmState} (hs : s = serializeTxWithCpi c metas sg ix progId hCpi)
    {market dex mint core : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr} {dl : UInt64} {kind : UInt8} {top
    allocated assigned t : SvmState} (sysId : accKey s (b.slotPtr 6) = systemProgId) (topup : if s.readU64 (b.slotPtr 0
    + ABI.accLamportsOffset) < s.readU64 (slice.ptr + 10) then CPI.systemTransfer (b.slotPtr 6) (b.slotPtr 1) (b.slotPtr
    0) (s.readU64 (slice.ptr + 10) - s.readU64 (b.slotPtr 0 + ABI.accLamportsOffset)) s = .ok () top else top = s)
    (allocate : InsuranceModule.systemAllocateInsPoolSigned (b.slotPtr 6) (b.slotPtr 0) InsPoolOff.size market.keyPtr
    (slice.ptr + 2) dl (s.readU8 (slice.ptr + 1)) (poolTag kind) top = .ok () allocated) (assign :
    InsuranceModule.systemAssignInsPoolSigned (b.slotPtr 6) (b.slotPtr 0) pid market.keyPtr (slice.ptr + 2) dl
    (s.readU8 (slice.ptr + 1)) (poolTag kind) allocated = .ok () assigned) (fill : insFill (b.slotPtr 0) market dex
    mint core (s.readU8 (slice.ptr + 1)) kind (s.readU64 (slice.ptr + 2)) dl (s.readU64 (market.dataPtr +
    MktOff.marketId)) assigned = .ok () t) : SpanValid (b.dataPtr 0) InsPoolOff.size ∧ MemStackOr s t (fun x =>
    b.inDirtySlots [0] x ∨ inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x) ∧ t.readU32 (b.dataPtr 0 +
    InsPoolOff.magic) = MAGIC_INS_POOL := by
  have padLe {a d : Nat} (h : a ≤ 10328) : a ≤ 88 + d + 10240 := by omega
  have dataLe {a d : Nat} (h : a ≤ 10240) : a ≤ d + 10240 := by omega
  have subRm {u v : SvmState} {n : UInt64} {r1 r2 : Nat} (hr : MathSpecs.StackRoom u r1) (h1 : n.toNat ≤ r1) (h2 :
      r2 + n.toNat ≤ r1) (hSp : v.stackSp = u.stackSp - n) : MathSpecs.StackRoom v r2 :=
    have sub := u64_sub_toNat_noWrap (a := u.stackSp) (b := n) (Nat.le_trans h1 hr.1)
    ⟨hSp ▸ sub ▸ Nat.le_sub_of_add_le (Nat.le_trans h2 hr.1), hSp ▸ sub ▸ Nat.le_trans (Nat.sub_le _ _) hr.2⟩
  have room : MathSpecs.StackRoom s 848 := ⟨hs ▸ (by decide : 848 ≤ STACK_MEM_HI.toNat), hs ▸ Nat.le_refl _⟩
  have hdr (i : Fin 7) : SpanValid (b.slotPtr i.val) 88 := FrameAuto.slot_spanValid (FrameAuto.slot_base_span (b := b)
    (i := i) (padLe (by decide))) (nd i)
  have poolMem : SpanValid (b.slotPtr 0) 256 := FrameAuto.slot_spanValid (FrameAuto.slot_base_span (b := b) (i := 0)
    (padLe (by decide))) (nd 0)
  have poolData : SpanValid (b.dataPtr 0) InsPoolOff.size := FrameAuto.slot_spanValid (FrameAuto.slot_data_span (b := b)
    (i := 0) (nd 0) (dataLe (by decide))) (nd 0)
  have ne10 : accKey s (b.slotPtr (1 : Fin 7).val) ≠ accKey s (b.slotPtr (0 : Fin 7).val) := by
    have hS (p : Ptr) : accKey s p = accKey b.sPre p := by
      simp only [accKey, readPubkey, SvmState.readU64, SvmState.readU32, show s.mem = b.sPre.mem from hs ▸ rfl]
    rw [hS, hS]
    exact fun h => b.key_ne (by decide : (1 : Fin 7) ≠ 0) (nd 1) (nd 0) ((b.slot_info (nd 1)).2.2.2.1.symm.trans
      (h.trans (b.slot_info (nd 0)).2.2.2.1))
  have topEff : MemStackOr s top (fun x => inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.slotPtr 0 +
      ABI.accLamportsOffset) 8 x) ∧ MathSpecs.StackRoom top 648 ∧ top.cpiHandler = hCpi := by
    split at topup
    · obtain ⟨stkSp, hc, _, _, _, _, _, _, _, _, _, fr⟩ := systemTransfer_ok policy (hs ▸ rfl) (Nat.le_trans
        (by decide) room.1) room.2 (b.slot_info (nd 6)).1 (Nat.le_of_lt (hdr 6).2) sysId (b.slot_info (nd 1)).1
        (Nat.le_of_lt (hdr 1).2) (b.slot_info (nd 0)).1 (Nat.le_of_lt (hdr 0).2) (FrameAuto.slots_disjoint
        (FrameAuto.slot_subspan (nd 1) (padLe (by decide))) (FrameAuto.slot_subspan (nd 0) (padLe (by decide)))
        (by decide) (nd 1) (nd 0)) ne10 topup
      exact ⟨fr, subRm room (by decide) (by decide) stkSp, hc.trans (hs ▸ rfl)⟩
    · exact topup.symm ▸ ⟨MemStackOr.refl _ _, ⟨Nat.le_trans (by decide) room.1, room.2⟩, hs ▸ rfl⟩
  obtain ⟨topFr, topRm, topHc⟩ := topEff
  have topDirty : MemStackOr s top (b.inDirtySlots [0, 1]) :=
    have lam (i : Fin 7) (hi : i.val ∈ [0, 1]) {x : Ptr} (hx : inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) :=
      have w := FrameAuto.slot_subspan (b := b) (i := i) (w := 8) (off := ABI.accLamportsOffset) (nd i)
        (padLe (by decide))
      (⟨i, hi, nd i, Nat.le_trans w.1 hx.1, Nat.lt_of_lt_of_le hx.2 w.2⟩ : b.inDirtySlots [0, 1] x)
    topFr.weaken fun _ h => h.elim (lam 1 (by decide)) (lam 0 (by decide))
  have sysKeyOf {u : SvmState} (fr : MemStackOr s u (b.inDirtySlots [0, 1])) : accKey u (b.slotPtr 6) = systemProgId :=
    have kept := (b.slot_unchanged_of_memStackOr fr (nd 6) (by decide)).1
    have sz := (b.slot_info (nd 6)).2.1
    (kept.readPubkey (b.slot_spanValid (nd 6)).2 (off := ABI.accKeyOffset) (by
      change 8 + 32 ≤ (UInt64.ofNat (88 + (b.acct 6).data.size)).toNat
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega)).symm.trans sysId
  obtain ⟨allocFr, allocSp, allocHc⟩ := ins_allocate_frame (topHc ▸ policy) ⟨Nat.le_trans (by decide) topRm.1, topRm.2⟩
    poolMem (hdr 6) (sysKeyOf topDirty) allocate
  have s0Sub {x : Ptr} (hx : inSpan (b.slotPtr 0) 256 x) : b.inDirtySlots [0] x :=
    ⟨0, by decide, nd 0, hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (padLe (by decide)) _)⟩
  have s0Data {x : Ptr} (h : inSpan (b.dataPtr 0) InsPoolOff.size x) : inSpan (b.slotPtr 0) 256 x := by
    have pd := dataPtr_toNat_of_lt (a := b.slotPtr 0) (FrameAuto.header_end_lt (b := b) (i := 0) (nd 0))
    change (b.slotPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 256
    change (b.dataPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 0).toNat + 168 at h
    change (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 at pd
    omega
  have allocDirty : MemStackOr top allocated (b.inDirtySlots [0]) := allocFr.weaken fun _ h => s0Sub (h.elim
    (poolMem.inSpan_sub (by decide : ABI.accDataLenOffset.toNat + (8 : UInt64).toNat ≤ 256)) s0Data)
  obtain ⟨assgnFr, _, _⟩ := ins_assign_frame (allocHc.trans topHc ▸ policy)
    (subRm topRm (by decide) (by decide) allocSp) (hdr 0) (hdr 6)
    (sysKeyOf (topDirty.trans_same (allocDirty.weaken fun _ ⟨i, hi, ndi, hit⟩ =>
    ⟨i, List.mem_singleton.mp hi ▸ (by decide : 0 ∈ [0, 1]), ndi, hit⟩))) assign
  have assgnDirty : MemStackOr allocated assigned (b.inDirtySlots [0]) := assgnFr.weaken fun _ h => s0Sub
    (poolMem.inSpan_sub (by decide : ABI.accOwnerOffset.toNat + (32 : UInt64).toNat ≤ 256) h)
  obtain ⟨fillFr, fillMagic⟩ := insFill_frame poolData fill
  exact ⟨poolData, ((topFr.weaken fun _ h => h.elim Or.inr fun hit => Or.inl (s0Sub (poolMem.inSpan_sub (by decide :
    ABI.accLamportsOffset.toNat + (8 : UInt64).toNat ≤ 256) hit))).trans_same (allocDirty.weaken fun _ => Or.inl)
    ).trans_same (assgnDirty.weaken fun _ => Or.inl) |>.trans_same (fillFr.weaken fun _ h => Or.inl (s0Sub (s0Data
    h))), fillMagic⟩
/-- `handleInitPool` only touches one fresh 0-byte slot (stamping it `MAGIC_INS_POOL`) and frames all others. -/
theorem ins_init_commit_frame {progId : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {t : SvmState} (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave progId
    hCpi) (run : InsuranceModule.handleInitPool ACC_MEM_LO (serializeTxWithCpi c metas sg ix progId hCpi) = .ok () t) :
    ∃ fresh, (c.acctOrEmpty fresh).data.size = 0 ∧ (∀ pool, ¬ InsRecBound progId pool (commitTx c metas sg t) fresh) ∧
    AgaveAuto.AccountFrame c (commitTx c metas sg t) (fun k => k = fresh) := by
  obtain ⟨_, _, market, dex, mint, core, _, slice, pid, parsed, wGuard, sysId, empty, dl, kind, top, allocated,
    assigned, topup, allocate, assign, fill⟩ := ins_init_split run
  obtain ⟨_, count, rfl, rfl, _, _, _, _, rfl, _, _, nd0, nd1, nd2, nd3, nd4, nd5, nd6⟩ :=
    (serializeTxWithCpi_valid_input_of_bounds c metas sg ix progId hCpi bounds).parseStrict7_ok parsed
  let b : TxSlotBundle c metas sg ix progId 7 := ⟨bounds, by simpa only [txAccSpecs_length] using count, fun _ =>
    true, fun i _ => match i with
    | ⟨0,_⟩ => nd0 | ⟨1,_⟩ => nd1 | ⟨2,_⟩ => nd2 | ⟨3,_⟩ => nd3 | ⟨4,_⟩ => nd4 | ⟨5,_⟩ => nd5 | ⟨6,_⟩ => nd6⟩
  have nd : ∀ i : Fin 7, b.nonDup i = true := fun _ => rfl
  obtain ⟨poolData, wholeFrame, fillMagic⟩ := ins_init_whole_frame b nd policy rfl sysId topup allocate assign fill
  have avoid : AgaveAuto.SlotsAvoid c metas sg (fun k => k = b.key 0) (fun x => b.inDirtySlots [0] x ∨ inSpan
      (b.slotPtr 1 + ABI.accLamportsOffset) 8 x) := (AgaveAuto.SlotsAvoid.of_dirtySlots (b := b) (slots := [0]) (dirty
    := fun k => k = b.key 0) fun i hi => congrArg b.key (Fin.ext (List.mem_singleton.mp hi))).union
    (TypedSimpleWire.lamports_avoid b (nd 1))
  have emptySize : (c.acctOrEmpty (b.key 0)).data.size = 0 := by
    have lenEq := (b.slot_info (nd 0)).2.2.2.2.2.2.1
    simp only [Fin.val_zero] at lenEq
    have natLen : (b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat = 0 := congrArg UInt64.toNat empty
    have sizeBnd : (b.acct 0).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
      bounds.2.1 (b.accMeta 0) (List.getElem_mem (Nat.lt_of_lt_of_le (by decide : 0 < 7) b.hLen))
    rw [lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at natLen
    exact natLen
  refine ⟨b.key 0, emptySize, ?_, AgaveAuto.accountFrame_of_avoid bounds rfl wholeFrame avoid⟩
  intro trackedPool ⟨a, post, _, size, receiptMagic, _⟩
  have read := commitTx_slot_readU32 c metas sg t (j := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 7) b.hLen) rfl
    (b.hNonDup 0 (nd 0)) ((b.slot_info (nd 0)).2.2.2.2.2.2.2.2.1.mp wGuard) post 0 (size ▸ by decide) (size ▸
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : insReceiptLayout.size ≤ InsPoolOff.size.toNat) _) poolData.2)
  have hRd0 : byteArrayReadU32 a.data 0 = MAGIC_INS_POOL := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, InsPoolOff.magic] using read.trans fillMagic
  exact (by decide : MAGIC_INS_POOL ≠ MAGIC_INS_RECPT) (hRd0 ▸ receiptMagic)
end Percolator.Verify.AbstractSameSlotPoolInsInit
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolInsInit."
