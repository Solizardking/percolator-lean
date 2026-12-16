import Percolator.Verify.AbstractShareLedgerVaultOpsD
/-!
Composition support for the vault takeover's two direct CPIs and counter update.
The original-slot capacity and protected-byte results below compose actual successful
CPI specifications. The compiled dispatch composition remains explicitly conditional
on the successful takeover handler-to-commit refinement.
-/
namespace Percolator.Verify.AbstractShareLedgerVaultTakeover
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
/-- The syscall facts needed to reuse one immutable transaction layout. -/
structure OriginalSlotCall {ι : Type} (L : OriginalSlotLayout ι)
    (call : CpiCallArgs) (s t : SvmState) : Prop where
  ok : CpiInvokeAuto.SignedCpiCallSpec call s t
  direct : cpiModeOf s (call.inv s) = .direct
  bounded : CpiTxReallocBounded L s.cpiHandler
  binding : ∀ info ∈ (call.inv s).infos, ∃ i, L.Binds info i
/-- A stack-only interval preserves every byte in an original account window. -/
theorem originalSlot_stack_bytes {ι : Type} {L : OriginalSlotLayout ι} {s t : SvmState}
    (frame : MemStackOr s t (fun _ => False)) (i : ι) :
    ∀ x, L.inWindow i x → t.mem x = s.mem x :=
  fun x inside => frame x fun hit => hit.elim
    (Nat.not_lt_of_ge (Nat.le_trans (L.above i) inside.1)) False.elim
/-- Owner bytes lie in their original window and outside its lamports cell. -/
theorem originalSlot_owner_region {ι : Type} (L : OriginalSlotLayout ι) (i : ι)
    {x : Ptr} (hit : inSpan (L.ownerPtr i) 32 x) :
    L.inWindow i x ∧ ¬ inSpan (L.lamportsPtr i) 8 x := by
  have owner := L.ownerPtr_toNat i
  have lamports := L.lamportsPtr_toNat i
  have h32 : (32 : Ptr).toNat = 32 := rfl
  have h8 : (8 : Ptr).toNat = 8 := rfl
  unfold inSpan OriginalSlotLayout.inWindow OriginalSlotLayout.capacity at *
  exact ⟨by omega, fun h => by omega⟩
private theorem originalSlot_owner_of_mem {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {s t : SvmState} (i : ι)
    (frame : ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → t.mem x = s.mem x)
    (owner : readPubkey s (L.ownerPtr i) = progId) : readPubkey t (L.ownerPtr i) = progId :=
  (readPubkey_eq_of_memEqRange (by
    rw [L.ownerPtr_toNat]
    have := L.fits i
    omega) fun x hit =>
    let r := originalSlot_owner_region L i hit
    frame x r.1 r.2).trans owner
/-- One external CPI preserves the owner of a caller-owned original slot. -/
theorem originalSlot_cpi_owned_owner {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState} (i : ι)
    (env : CpiAgaveStrict progId s.cpiHandler) (step : OriginalSlotCall L call s t)
    (before : L.Capacity s) (owner : readPubkey s (L.ownerPtr i) = progId) : readPubkey t (L.ownerPtr i) = progId :=
  originalSlot_owner_of_mem i
    (originalSlot_cpi_owned_frame env step.ok step.direct step.bounded step.binding before owner) owner
/-- Caller-owned bytes survive both calls, except for independently creditable lamports. -/
theorem takeover_two_cpis_owned_frame {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {first second : CpiCallArgs} {s0 s1 s2 s3 : SvmState} (i : ι)
    (env1 : CpiAgaveStrict progId s0.cpiHandler) (env2 : CpiAgaveStrict progId s2.cpiHandler)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (before : L.Capacity s0)
    (owner : readPubkey s0 (L.ownerPtr i) = progId) :
    ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → s3.mem x = s0.mem x := by
  have cap2 := originalSlot_capacity_of_stack_frame scratch
    (originalSlot_cpi_preserves call1.ok call1.direct call1.bounded call1.binding before).1
  have owner2 := originalSlot_owner_of_mem i (fun x hx _ => originalSlot_stack_bytes scratch i x hx)
    (originalSlot_cpi_owned_owner i env1 call1 before owner)
  exact fun x inside noLamports =>
    (originalSlot_cpi_owned_frame env2 call2.ok call2.direct call2.bounded call2.binding cap2
      owner2 x inside noLamports).trans ((originalSlot_stack_bytes scratch i x inside).trans
      (originalSlot_cpi_owned_frame env1 call1.ok call1.direct call1.bounded call1.binding before
        owner x inside noLamports))
/-- A single external call preserves caller-owned bytes outside the lamports cell. -/
theorem takeover_one_cpi_owned_frame {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState} (i : ι)
    (env : CpiAgaveStrict progId s.cpiHandler) (step : OriginalSlotCall L call s t)
    (before : L.Capacity s) (owner : readPubkey s (L.ownerPtr i) = progId) :
    ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → t.mem x = s.mem x :=
  originalSlot_cpi_owned_frame env step.ok step.direct step.bounded step.binding before owner
/-- Counter writes preserve every share-ledger field read from the vault data span. -/
theorem takeover_counter_ledger_reads {ι : Type} {L : OriginalSlotLayout ι}
    {s t : SvmState} (i : ι) (span : SpanValid (L.dataPtr i) PvOff.size)
    (counter : MemStackOr s t (inSpan (L.dataPtr i + PvOff.totalTakeoverFees) 16)) :
    t.readU32 (L.dataPtr i + PvOff.magic) = s.readU32 (L.dataPtr i + PvOff.magic) ∧
    t.readU64 (L.dataPtr i + PvOff.totalShares) = s.readU64 (L.dataPtr i + PvOff.totalShares) ∧
    t.readU64 (L.dataPtr i + PvOff.withdrawDelaySlots) = s.readU64 (L.dataPtr i + PvOff.withdrawDelaySlots) ∧
    t.readU64 (L.dataPtr i + PvOff.totalPendingShares) = s.readU64 (L.dataPtr i + PvOff.totalPendingShares) :=
  vault_takeover_counter_reads span counter
private theorem takeover_parse_feed_pure (feed : AccountView) (a b c : Ptr) (ft : UInt8)
    (p q : Bool) (m cs ct : UInt64) :
    PureM (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) := by
  unfold OracleAdapter.parseOracleFeed OracleAdapter.scaleU128ToE6
    OracleAdapter.scaleU64ToE6Ceil OracleAdapter.scaleU64ToE6
    OracleAdapter.divU128By64Ceil OracleAdapter.divU128By64
  dsimp only
  repeat'
    first
    | exact SvmPeel.PureOp.pureM
    | refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_
    | refine PureM.ite _ (fun _ => ?_) fun _ => ?_
private instance (d mid i n) : SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid i n) :=
  ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d mid i n⟩
private instance (feed : AccountView) (a b c : Ptr) (ft : UInt8) (p q : Bool) (m cs ct : Ptr) :
    SvmPeel.PureOp (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) :=
  ⟨takeover_parse_feed_pure feed a b c ft p q m cs ct⟩
private instance (d mid i) : SvmPeel.PureOp (pvLegRawByMid d mid i) :=
  ⟨Percolator.Verify.AbstractVaultAmmRewards.pure_pvLegRawByMid d mid i⟩
/-- The live-spot prefix preserves runtime CPI configuration. -/
theorem takeover_spot_config_core {ammData mData : Ptr} {feed : AccountView} {mid gap : UInt64}
    {s t : SvmState} (_room : 128 ≤ s.stackSp.toNat) (_hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvTakeoverSpotGap ammData mData feed mid s = .ok gap t) :
    t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  let Cfg {α : Type} (m : SolanaM α) : Prop :=
    ∀ s a t, m s = .ok a t → t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs
  have cPure {α : Type} {m : SolanaM α} (h : PureM m) : Cfg m := fun s a t r => by
    rw [h s a t r]
    exact ⟨rfl, rfl⟩
  have cBind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
      (h1 : Cfg m) (h2 : ∀ a, Cfg (f a)) : Cfg (m >>= f) := fun s b t r => by
    obtain ⟨a, u, r1, r2⟩ := (bind_ok_iff ..).mp r
    exact ⟨(h2 a u b t r2).1.trans (h1 s a u r1).1, (h2 a u b t r2).2.trans (h1 s a u r1).2⟩
  have cIte {α : Type} (p : Prop) [Decidable p] {m n : SolanaM α}
      (h1 : p → Cfg m) (h2 : ¬ p → Cfg n) : Cfg (if p then m else n) := by
    split
    · exact h1 ‹p›
    · exact h2 ‹¬ p›
  have cMulDiv (a b d : UInt64) : Cfg (Math.mulDiv64 a b d) := fun s q t r => by
    rcases MathSpecs.mulDiv64_state_eq a b d q s t r with rfl | rfl
    all_goals exact ⟨rfl, rfl⟩
  have cClock (p : Ptr) : Cfg (sysGetClock p) := fun _ _ _ r => by
    unfold sysGetClock at r
    repeat' split at r
    all_goals cases r
    all_goals exact ⟨rfl, rfl⟩
  have cCfg : Cfg (pvTakeoverSpotGap ammData mData feed mid) := by
    unfold pvTakeoverSpotGap OracleAdapter.getClockSlotAndTs Math.mulDiv64Ceil
    repeat'
      first
      | exact cPure SvmPeel.PureOp.pureM
      | exact cClock _
      | exact cMulDiv _ _ _
      | exact fun _ _ _ r => by
          cases r
          exact ⟨rfl, rfl⟩
      | refine cBind ?_ (fun _ => ?_)
      | refine cIte _ (fun _ => ?_) (fun _ => ?_)
  exact cCfg s gap t run
/-- The live-spot prefix consumes stack scratch and leaves all account memory unchanged. -/
theorem takeover_spot_stack {ammData mData : Ptr} {feed : AccountView} {mid gap : UInt64}
    {s t : SvmState} (room : 128 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvTakeoverSpotGap ammData mData feed mid s = .ok gap t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 128 := by
  unfold pvTakeoverSpotGap at run
  svm_symexec +split run using [OracleAdapter.getClockSlotAndTs]
  all_goals
    refine ⟨?_, hstack.mono (by decide)⟩
    svm_frame_close
/-- The successful handler suffix writes only the two adjacent takeover counters. -/
theorem takeover_finish_frame {vault : AccountView} {fData : Ptr} {preFee postFee : UInt64}
    {s t : SvmState} (_span : SpanValid (AccountView.dataPtr vault) PvOff.size)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (do
      if (← AccountView.isWritable vault) then
        let gained := if postFee > preFee then postFee - preFee else 0
        storeU64 (AccountView.dataPtr vault) PvOff.totalTakeoverCount
          (PercolatorVault.satAdd64 (← loadU64 (AccountView.dataPtr vault) PvOff.totalTakeoverCount) 1)
        storeU64 (AccountView.dataPtr vault) PvOff.totalTakeoverFees
          (PercolatorVault.satAdd64 (← loadU64 (AccountView.dataPtr vault) PvOff.totalTakeoverFees) gained)
      let postCap ← loadU64 fData PflOff.capital
      let postLock ← loadU64 fData PflOff.totalLockedMm
      let postIm ← loadU64 fData PflOff.totalIm
      let postEq ← checkedAdd64 postCap postLock
      SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s = .ok () t) :
    MemStackOr s t (inSpan (AccountView.dataPtr vault + PvOff.totalTakeoverFees) 16) := by
  svm_symexec +split run
  all_goals svm_frame_close
/-- Decoded infos retain their caller slot pointers even when current data lengths change. -/
theorem originalSlot_expected_infos_bind {ι : Type} {L : OriginalSlotLayout ι}
    {s : SvmState} {p : Ptr} {views : List AccountView} (room : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i) :
    ∀ info ∈ expectedCpiInfosList s p views, ∃ i, L.Binds info i := by
  induction views generalizing p with
  | nil => simp [expectedCpiInfosList]
  | cons a rest ih =>
    intro info member
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    simp only [List.length_cons, Nat.mul_succ] at room
    rcases List.mem_cons.mp member with head | tail
    · subst info
      obtain ⟨i, rfl⟩ := slots a List.mem_cons_self
      have h16 : (16 : Ptr).toNat = 16 := rfl
      refine ⟨i, rfl, rfl, rfl, rfl, ?_⟩
      change (p + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
      rw [u64_add_toNat_noWrap (by omega), h16]
      omega
    · have h56 : (56 : Ptr).toNat = 56 := rfl
      have addr : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
      exact ih (p := p + 56) (by omega) (fun b hb => slots b (List.mem_cons_of_mem a hb)) info tail
/-- A concrete marshaling specification supplies all original-slot bindings. -/
theorem originalSlot_wire_bind {ι : Type} {L : OriginalSlotLayout ι}
    {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} (wire : CpiInvokeSpec s u call program ix entries views)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i) : ∀ info ∈ (call.inv u).infos, ∃ i, L.Binds info i :=
  wire.infos ▸ originalSlot_expected_infos_bind wire.infosEnd slots
theorem accWindow_of_originalSlot {ι : Type} {L : OriginalSlotLayout ι}
    {a : AccountView} (slot : ∃ i, a = L.slotPtr i) : AccWindow a := by
  obtain ⟨i, rfl⟩ := slot
  have := L.fits i
  exact ⟨L.above i, by omega⟩
theorem cpi_budget_of_alloc {s s1 : SvmState} {reserve buf : Ptr}
    (room : reserve.toNat + 1 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve) (alloc : stackAlloc reserve s = .ok buf s1) :
    CpiScratchBudget s reserve buf ∧ CpiScratchFrame buf s.stackSp s s1 ∧
      buf.toNat + reserve.toNat = s.stackSp.toNat := by
  have le := Nat.le_trans (Nat.le_succ _) room
  have bg : CpiScratchBudget s reserve buf :=
    ⟨⟨le, hi⟩, UInt64.lt_iff_toNat_lt.mpr room, (SplTokenSpecs.stackAlloc_ok aligned le alloc).1⟩
  exact ⟨bg, CpiScratchFrame.of_alloc aligned alloc, by
    have := bg.bNat
    omega⟩
private theorem ptr_off_mul (p : Ptr) (d k : Nat) :
    p + UInt64.ofNat d + UInt64.ofNat (d * k) = p + UInt64.ofNat (d * (k + 1)) := by
  rw [u64_add_assoc]
  congr 1
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod_mod, Nat.mul_succ, Nat.add_comm]
private theorem decode_metas_split (mem : Ptr → UInt8) (p : Ptr) (a b : Nat) : decodeCpiMetas mem p (a + b) =
      decodeCpiMetas mem p a ++ decodeCpiMetas mem (p + UInt64.ofNat (16 * a)) b := by
  induction a generalizing p with
  | zero => simp [decodeCpiMetas]
  | succ k ih =>
    rw [Nat.succ_add, decodeCpiMetas, decodeCpiMetas, List.cons_append,
      ih (p + 16), show (16 : Ptr) = UInt64.ofNat 16 from rfl, ptr_off_mul]
private theorem decode_infos_split (mem : Ptr → UInt8) (p : Ptr) (a b : Nat) : decodeCpiInfos mem p (a + b) =
      decodeCpiInfos mem p a ++ decodeCpiInfos mem (p + UInt64.ofNat (56 * a)) b := by
  induction a generalizing p with
  | zero => simp [decodeCpiInfos]
  | succ k ih =>
    rw [Nat.succ_add, decodeCpiInfos, decodeCpiInfos, List.cons_append,
      ih (p + 56), show (56 : Ptr) = UInt64.ofNat 56 from rfl, ptr_off_mul]
private theorem expected_metas_append (xs ys : List MetaEntry) :
    expectedCpiMetasList (xs ++ ys) = expectedCpiMetasList xs ++ expectedCpiMetasList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a, w, sg⟩ := x
    simp only [List.cons_append, expectedCpiMetasList, ih]
private theorem expected_infos_append (s : SvmState) (p : Ptr) (xs ys : List AccountView) :
    expectedCpiInfosList s p (xs ++ ys) =
      expectedCpiInfosList s p xs ++ expectedCpiInfosList s (p + UInt64.ofNat (56 * xs.length)) ys := by
  induction xs generalizing p with
  | nil => simp [expectedCpiInfosList]
  | cons x xs ih =>
    simp only [List.cons_append, expectedCpiInfosList, List.length_cons]
    rw [ih (p + 56), show (56 : Ptr) = UInt64.ofNat 56 from rfl, ptr_off_mul]
theorem metas_ready_append {s : SvmState} {p : Ptr} {xs ys : List MetaEntry}
    (bound : p.toNat + 16 * (xs ++ ys).length ≤ STACK_MEM_HI.toNat)
    (left : MetasReady s p xs) (right : MetasReady s (p + UInt64.ofNat (16 * xs.length)) ys) :
    MetasReady s p (xs ++ ys) :=
  ⟨bound, by rw [List.length_append, decode_metas_split, left.2, right.2, expected_metas_append]⟩
theorem infos_ready_append {s u : SvmState} {p : Ptr} {xs ys : List AccountView}
    (bound : p.toNat + 56 * (xs ++ ys).length ≤ STACK_MEM_HI.toNat)
    (left : InfosReady s u p xs) (right : InfosReady s u (p + UInt64.ofNat (56 * xs.length)) ys) :
    InfosReady s u p (xs ++ ys) :=
  ⟨bound, by rw [List.length_append, decode_infos_split, left.2, right.2, expected_infos_append]⟩
end Percolator.Verify.AbstractShareLedgerVaultTakeover
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultTakeover."
