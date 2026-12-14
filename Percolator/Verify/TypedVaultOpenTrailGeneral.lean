import Percolator.Verify.TypedVaultOpenDelayedDischarge
import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.DispatchFrameTactic
import LeanSVM.Verify.StructFrameAuto

/-!
General trailing-account serialization and the transaction Clock refinement for #120.

The Clock premise is a model boundary. Agave's `SyscallGetClockSysvar` reads
`invoke_context.environment_config.sysvar_cache().get_clock()` in `syscalls/src/sysvar.rs`.
The `EnvironmentConfig` holds a shared `&SysvarCache` in `program-runtime/src/invoke_context.rs`.
CPI changes the invocation frame, not that transaction environment.

In contrast, LeanSVM's `Verify/CalleeLink.lean`, `marshalCpiCalleeStateWith`, constructs a
fresh state without initializing `slot`. `Runtime.lean`, `sysGetClock`, reads `s.slot`.
Consequently raw marshaling supplies zero. The refinement below explicitly supplies the
transaction slot and preserves every other field. It does not identify raw marshaling
with a same-transaction Clock environment. In particular, the raw-zero obstruction in
`requested_delayed_open_op7_incompatible` is an omitted transaction-environment field in
`CalleeLink.lean`, not evidence of a protocol failure under Agave's shared Clock sysvar.
The theorem proves the slot component of this refinement, including Core's actual Clock read.
-/

namespace Percolator.Verify.TypedVaultOpenTrailGeneral

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.DispatchFrameTactic LeanSVM.Verify.StructFrameAuto
open Percolator Percolator.TypedAccounts
open Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.TypedVaultOpenDelayedDischarge

/-- Caller-side serialization geometry. These hypotheses concern caller accounts only. -/
structure SerializedTrail (s : SvmState) (views : List AccountView) : Prop where
  headers : ∀ a ∈ views, inAccMem a 88
  unique : (views.map (accKey s)).Nodup
  bounds : ∀ a ∈ views,
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat < 2 ^ 64
  lengths : ∀ a ∈ views, s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  disjoint : ∀ i j (hi : i < views.length) (hj : j < views.length), i ≠ j →
    (views[i].toNat + 88 + (s.readU64 (views[i] + ABI.accDataLenOffset)).toNat ≤ views[j].toNat ∨
      views[j].toNat + 88 + (s.readU64 (views[j] + ABI.accDataLenOffset)).toNat ≤ views[i].toNat)

private theorem wire_stackOnly {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) : MemStackOr s u (fun _ => False) :=
  fun x hx => wire.above x (Nat.le_trans hi (Nat.not_lt.mp fun hlt => hx (Or.inl hlt)))

private theorem add_u64_ofNat (p : Ptr) (a b : Nat) :
    p + UInt64.ofNat a + UInt64.ofNat b = p + UInt64.ofNat (a + b) := by
  rw [UInt64.ofNat_add, UInt64.add_assoc]

private theorem add1_u64 (p : Ptr) (i : Nat) :
    p + 1 + UInt64.ofNat i = p + UInt64.ofNat (i + 1) := by
  rw [UInt64.ofNat_add, UInt64.add_comm (UInt64.ofNat i), ← UInt64.add_assoc]
  rfl

private theorem expected_get (s : SvmState) (p : Ptr) (vs : List AccountView)
    (i : Nat) (hi : i < vs.length) :
    ∃ q, (expectedCpiInfosList s p vs)[i]'(by
      rw [LeanSVM.Verify.CpiCommitAuto.expectedCpiInfosList_length]
      exact hi) = expectedCpiInfo s q vs[i] := by
  induction vs generalizing p i with
  | nil => simp at hi
  | cons a vs ih =>
    cases i with
    | zero => exact ⟨p, rfl⟩
    | succ i => exact ih (p + 56) i (by simpa using hi)

private theorem bytes_eq_of_offsets {mem₁ mem₂ : UInt64 → UInt8} {p q : Ptr} {n : Nat}
    (h : ∀ i, i < n → mem₁ (p + UInt64.ofNat i) = mem₂ (q + UInt64.ofNat i)) :
    memReadBytes mem₁ p n = memReadBytes mem₂ q n := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    have first : mem₁ p = mem₂ q := by
      simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using h 0 (by omega)
    simp only [memReadBytes, first, List.cons.injEq, true_and]
    refine ih fun i hi => ?_
    rw [add1_u64, add1_u64]
    exact h (i + 1) (by omega)

/-- Construct arbitrary `7 + k` CPI geometry directly from serialized caller accounts. -/
theorem transport_geometry_of_serialized {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : SerializedTrail s views)
    (order : entries.map (·.1) = views) (count : views.length ≤ 15) (nine : ix.len = 9)
    (programSpan : inAccMem program 88) :
    TrailCpiTransport u (call.inv u) views (accKey s program) := by
  obtain ⟨resolve, _, unique, len⟩ := trail_resolve_positional wire hi
    (fun a ha => AccWindow.of_inAccMem88 (h.headers a ha)) order h.unique
  have stOnly := wire_stackOnly wire hi
  have get (i : Nat) (ht : i < (call.inv u).infos.length) :
      ∃ q, (call.inv u).infos[i] = expectedCpiInfo s q (views[i]'(by omega)) := by
    obtain ⟨q, eq⟩ := expected_get s call.infosPtr views i (by omega)
    exact ⟨q, by simpa only [wire.infos] using eq⟩
  refine ⟨?_, resolve, unique, by omega, wire.dataLen.trans nine, len, fun i ht => ?_, fun i j ht jt ne => ?_,
    fun i ht => ?_⟩
  · rw [isProgInv_iff_readPubkey, wire.programPtr]
    exact (stackOnly_preserves_hdr stOnly programSpan).key
  · obtain ⟨_, sh⟩ := expectedCpiInfosList_shape call.infosPtr views wire.infosEnd
      h.headers h.bounds i (by simpa only [wire.infos] using ht)
    simpa only [wire.infos] using sh
  · constructor
    · obtain ⟨q, eq⟩ := get i ht
      obtain ⟨r, er⟩ := get j jt
      rw [eq, er]
      exact h.disjoint i j (by omega) (by omega) ne
    · have d := expectedCpiInfosList_disjoint_ptrs (s := s) call.infosPtr views wire.infosEnd
      simpa only [wire.infos] using d i j (by simpa only [wire.infos] using ht)
        (by simpa only [wire.infos] using jt) ne
  · obtain ⟨q, eq⟩ := get i ht
    rw [eq]
    have hdr := stackOnly_preserves_hdr stOnly (h.headers views[i] (List.getElem_mem (by omega)))
    refine ⟨?_, h.lengths views[i] (List.getElem_mem (by omega))⟩
    change s.readU64 (views[i] + ABI.accDataLenOffset) = u.readU64 (views[i] + ABI.accLamportsOffset + 8)
    rw [UInt64.add_assoc, show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl, hdr.dataLen]

/-- Account words in the marshaled callee are the caller's words before CPI stack setup. -/
theorem initial_word_from_caller {s u raw : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (i : Nat) (ht : i < (call.inv u).infos.length) (off : UInt64)
    (fit : off.toNat + 8 ≤ ((call.inv u).infos[i]'ht).dataLen.toNat) :
    raw.readU64 ((calleeView u (call.inv u) i).dataPtr + off) =
      s.readU64 ((views[i]'(by
        rw [← geom.lengthEq]
        exact ht)).dataPtr + off) := by
  have hv : i < views.length := geom.lengthEq ▸ ht
  have sh := geom.shape i ht
  have dp : (views[i]'hv).dataPtr.toNat = views[i].toNat + 88 :=
    dataPtr_toNat_of_lt (by have := sh.accNW
                            omega)
  have field : (views[i].dataPtr + off).toNat = views[i].toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by have := sh.accNW
                                 omega), dp]
  have rb := geom.initial_word marshal i ht off fit
  rw [memReadU64_eq_readU64 u] at rb
  exact rb.trans (stackOnly_preserves_readU64 (wire_stackOnly wire hi)
    ⟨by have := sh.accLo
        omega, by have := sh.accNW
                  omega⟩)

/-- Marshaling and exact word transport for every `0 ≤ k ≤ 8`, including the flat count.
No positivity restriction from open-portfolio freshness is imposed on serialization. -/
theorem trail_transport_of_serialized {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} {k : Nat}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : SerializedTrail s views)
    (order : entries.map (·.1) = views) (count : views.length = 7 + k)
    (eight : k ≤ 8) (nine : ix.len = 9)
    (programSpan : inAccMem program 88) :
    ∃ raw, marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw ∧
      TrailCpiTransport u (call.inv u) views (accKey s program) ∧
      (∀ i (ht : i < (call.inv u).infos.length) (off : UInt64),
        off.toNat + 8 ≤ ((call.inv u).infos[i]'ht).dataLen.toNat →
        raw.readU64 ((calleeView u (call.inv u) i).dataPtr + off) =
          s.readU64 ((views[i]'(by
            have len := (trail_resolve_positional wire hi
              (fun a ha => AccWindow.of_inAccMem88 (h.headers a ha)) order h.unique).2.2.2
            omega)).dataPtr + off)) ∧
      (∀ t i (ht : i < (call.inv u).infos.length),
        cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[i]'ht) = true →
        ∀ off : UInt64, off.toNat + 8 ≤ ((call.inv u).infos[i]'ht).dataLen.toNat →
        memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) t)
            (((call.inv u).infos[i]'ht).dataPtr + off) =
          t.readU64 ((calleeView u (call.inv u) i).dataPtr + off)) := by
  have geom := transport_geometry_of_serialized wire hi h order (by omega) nine programSpan
  obtain ⟨raw, marshal⟩ := geom.marshal_exists
  refine ⟨raw, marshal, geom, initial_word_from_caller wire hi geom marshal, fun t i ht wr off fit => ?_⟩
  rw [(geom.shape i ht).dataEq]
  exact geom.committed_word marshal i ht wr off fit

/-- Positional resolution makes every serialized callee slot a full account. -/
theorem callee_specs_of_transport {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (geom : TrailCpiTransport u inv views program) :
    cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) := by
  unfold cpiCalleeAccSpecs
  rw [geom.resolve]
  exact cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv inv.infos geom.unique

/-- Every byte of every trailing account is transported, including typed market and leg data. -/
theorem initial_byte_of_serialized {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (i : Nat) (hi : i < inv.infos.length) (off : Nat)
    (fit : off < (inv.infos[i]'hi).dataLen.toNat) :
    raw.mem ((calleeView u inv i).dataPtr + UInt64.ofNat off) =
      u.mem ((views[i]'(by
        rw [← geom.lengthEq]
        exact hi)).dataPtr + UInt64.ofNat off) := by
  have nd : ((cpiCalleeAccSpecs u.mem inv)[i]'(by
      rw [cpiCalleeAccSpecs_length geom.resolve]
      exact hi)).isDup = false := by
    simp only [callee_specs_of_transport geom, List.getElem_map]
    rfl
  simpa only [(geom.shape i hi).dataEq] using
    marshalCpiCalleeState_data_byte marshal geom.resolve hi nd fit

/-- The additional live IM, locked-MM, and ACTIVE-market facts survive a vault prefix
when its write footprint avoids the portfolio, market data, and account headers. -/
theorem openLegFacts_mem_frame {s t : SvmState} {p progId slot : Ptr}
    {mkts : List AccountView} {W : Ptr → Prop}
    (facts : OpenLegFacts p progId slot mkts s) (frame : MemStackOr s t W)
    (legs : ∀ j : UInt64, j.toNat < 8 → SpanValid (Core.Kernels.legPtrAt p j) Leg.size)
    (legClear : ∀ j : UInt64, j.toNat < 8 → Avoids (Core.Kernels.legPtrAt p j) Leg.size W)
    (headers : ∀ m ∈ mkts, inAccMem m 88)
    (headerClear : ∀ m ∈ mkts, Avoids m 88 W)
    (markets : ∀ m ∈ mkts, SpanValid m.dataPtr Market.size)
    (marketClear : ∀ m ∈ mkts, Avoids m.dataPtr Market.size W)
    (program : inAccMem progId 32) (programClear : Avoids progId 32 W) :
    OpenLegFacts p progId slot mkts t := by
  have pid := readPubkey_outside_writes frame program programClear
  intro j hj
  dsimp only
  rw [Leg.read_eq_of_memStackOr (legs j hj) frame (legClear j hj)]
  rcases facts j hj with inactive | flat | ⟨m, hm, ne, key, own, sz, mag, rest⟩
  · exact Or.inl inactive
  · exact Or.inr (Or.inl flat)
  · right
    right
    refine ⟨m, hm, ?_⟩
    have hdr := HdrEq.of_avoids frame (headers m hm) (headerClear m hm)
    rw [Market.read_eq_of_memStackOr (markets m hm) frame (marketClear m hm), hdr.key, hdr.owner, hdr.dataLen, pid]
    exact ⟨ne, key, own, sz, mag, rest⟩

/-- Open freshness has no zero-count instance. The zero-count execution must use the flat path. -/
theorem openPortfolioFresh_zero_false {s : SvmState} {p progId start slot : Ptr}
    {mkts : List AccountView} : ¬ OpenPortfolioFresh p progId start 0 slot mkts s := by
  intro h
  have bad := UInt64.lt_iff_toNat_lt.mp h.nonempty
  change 0 < 0 at bad
  omega

/-- The exact single-field same-transaction refinement. The restored state equality
specifies preservation of every field, including all account and instruction bytes.
This is conditional on the explicit transaction Clock injection, not on raw marshaling alone. -/
theorem coreDispatchAtSlot_of_sameTx_clock {caller callee : SvmState} {inv : CpiInvocation}
    {program : Pubkey} (marshal : marshalCpiCalleeState program caller.mem inv = some callee)
    (input : Ptr) :
    let injected := { callee with slot := caller.slot }
    callee.slot = 0 ∧ injected.slot = caller.slot ∧
      { injected with slot := callee.slot } = callee ∧ injected.mem = callee.mem ∧
      coreDispatchAtSlot caller.slot input callee = Core.dispatch input injected ∧
      (∀ p, injected.readU64 p = callee.readU64 p) ∧
      (∀ p n, memReadBytes injected.mem p n = memReadBytes callee.mem p n) ∧
      (∃ t, Core.Kernels.getClockSlot injected = .ok caller.slot t) := by
  have zero : callee.slot = 0 := by
    unfold marshalCpiCalleeState marshalCpiCalleeStateWith at marshal
    split at marshal
    · exact (congrArg SvmState.slot (Option.some.inj marshal)).symm
    · contradiction
  have stack := (marshalCpiCalleeState_fields marshal).2.2.1
  have same : Core.Kernels.getClockSlot = getClockSlotWithErr Err.invalidAccountData := by
    simp only [Core.Kernels.getClockSlot, getClockSlotWithErr, LeanSVM.getClock, LeanSVM.loadU64, UInt64.add_zero]
  refine ⟨zero, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  rw [same]
  refine ⟨_, (getClockSlotWithErr_ok_iff _ _ _ _ ?_ ?_ ?_).mpr ⟨rfl, rfl⟩⟩
  · change 41 ≤ callee.stackSp.toNat
    rw [stack]
    decide
  · change callee.stackSp.toNat < ACC_MEM_LO.toNat
    rw [stack]
    decide
  · change callee.stackSp.toNat % 8 = 0
    rw [stack]
    decide

/-- The marshaled account header is described by its corresponding caller CPI info. -/
theorem callee_header_of_transport {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (i : Nat) (hi : i < inv.infos.length) :
    raw.mem (calleeView u inv i) = ABI.nonDupMarker ∧
      accKey raw (calleeView u inv i) = memReadPubkey u.mem (inv.infos[i]'hi).keyPtr ∧
      accOwner raw (calleeView u inv i) = memReadPubkey u.mem (inv.infos[i]'hi).ownerPtr ∧
      raw.readU64 (calleeView u inv i + ABI.accDataLenOffset) = (inv.infos[i]'hi).dataLen := by
  have h := (marshalCpiCalleeState_valid_input marshal).slotsValid i (cpiCalleeAccSpecs_length geom.resolve ▸ hi)
  unfold ValidAccSlot at h
  simp only [callee_specs_of_transport geom, List.getElem_map, cpiCalleeAccSpec,
    Bool.false_eq_true, ↓reduceIte] at h
  simpa only [calleeView, callee_specs_of_transport geom] using
    ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- All account keys and owners are transported positionally, for any trailing count. -/
theorem callee_header_from_caller {s u raw : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (headers : ∀ a ∈ views, inAccMem a 88)
    (stack : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (i : Nat) (hi : i < (call.inv u).infos.length) :
    accKey raw (calleeView u (call.inv u) i) = accKey s (views[i]'(by
      rw [← geom.lengthEq]
      exact hi)) ∧
    accOwner raw (calleeView u (call.inv u) i) = accOwner s (views[i]'(by
      rw [← geom.lengthEq]
      exact hi)) ∧
    raw.readU64 (calleeView u (call.inv u) i + ABI.accDataLenOffset) =
      s.readU64 (views[i]'(by
        rw [← geom.lengthEq]
        exact hi) + ABI.accDataLenOffset) := by
  have hv : i < views.length := geom.lengthEq ▸ hi
  obtain ⟨q, info⟩ := expected_get s call.infosPtr views i hv
  have eq : (call.inv u).infos[i] = expectedCpiInfo s q views[i] := by simpa only [wire.infos] using info
  obtain ⟨_, key, owner, len⟩ := callee_header_of_transport geom marshal i hi
  rw [eq] at key owner len
  have hdr := stackOnly_preserves_hdr (wire_stackOnly wire stack) (headers views[i] (List.getElem_mem hv))
  refine ⟨key.trans ?_, owner.trans ?_, len⟩
  · simpa only [expectedCpiInfo, memReadPubkey_eq_readPubkey, accKey] using hdr.key
  · simpa only [expectedCpiInfo, memReadPubkey_eq_readPubkey, accOwner] using hdr.owner

/-- The serialized stride contains the complete original account and its header. -/
theorem callee_stride_of_transport {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program) (i : Nat) (hi : i < inv.infos.length) :
    88 + (inv.infos[i]'hi).dataLen.toNat ≤
      ((cpiCalleeAccSpecs u.mem inv)[i]'(by
        rw [cpiCalleeAccSpecs_length geom.resolve]
        exact hi)).stride.toNat := by
  simp only [callee_specs_of_transport geom, List.getElem_map]
  have bound := UInt64.le_iff_toNat_le.mp (geom.originalLength i hi).2
  have maxLen : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
  have round : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have stride := (accStride_bounds (inv.infos[i]'hi).dataLen (by omega)).1
  change 88 + (inv.infos[i]'hi).dataLen.toNat ≤
    (((inv.infos[i]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat
  omega

/-- Every callee account lies in account memory, including the whole original data. -/
theorem calleeView_inAccMem {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (i : Nat) (hi : i < inv.infos.length) :
    inAccMem (calleeView u inv i) (88 + (inv.infos[i]'hi).dataLen.toNat) := by
  have valid := marshalCpiCalleeState_valid_input marshal
  have hs : i < (cpiCalleeAccSpecs u.mem inv).length := cpiCalleeAccSpecs_length geom.resolve ▸ hi
  have ptr := valid.accPtr_toNat (Nat.le_of_lt hs)
  change (calleeView u inv i).toNat = _ at ptr
  have total := accOffsetNat_add_stride_le_total hs
  have stride := callee_stride_of_transport geom i hi
  have nowrap := valid.noWrap
  have lower : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  change STACK_MEM_HI.toNat ≤ (calleeView u inv i).toNat ∧ _
  exact ⟨by omega, by omega⟩

/-- Distinct callee accounts have disjoint full header-and-data windows. -/
theorem callee_disjoint {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (i j : Nat) (hi : i < inv.infos.length) (hj : j < inv.infos.length) (ne : i ≠ j) :
    spansDisjoint (calleeView u inv i) (88 + (inv.infos[i]'hi).dataLen)
      (calleeView u inv j) (88 + (inv.infos[j]'hj).dataLen) := by
  have valid := marshalCpiCalleeState_valid_input marshal
  have hs := cpiCalleeAccSpecs_length geom.resolve
  have disj := valid.slots_disjoint (hs ▸ hi) (hs ▸ hj) ne
  have si := callee_stride_of_transport geom i hi
  have sj := callee_stride_of_transport geom j hj
  have bi := (calleeView_inAccMem geom marshal i hi).2
  have bj := (calleeView_inAccMem geom marshal j hj).2
  have eightyEight : (88 : UInt64).toNat = 88 := rfl
  have ei : (88 + (inv.infos[i]'hi).dataLen).toNat = 88 + (inv.infos[i]'hi).dataLen.toNat :=
    u64_add_toNat_noWrap (by
      change (88 : UInt64).toNat + _ < 2 ^ 64
      omega)
  have ej : (88 + (inv.infos[j]'hj).dataLen).toNat = 88 + (inv.infos[j]'hj).dataLen.toNat :=
    u64_add_toNat_noWrap (by
      change (88 : UInt64).toNat + _ < 2 ^ 64
      omega)
  change spansDisjoint (calleeView u inv i) _ (calleeView u inv j) _ at disj
  unfold spansDisjoint at disj ⊢
  rw [ei, ej]
  rcases disj with left | right
  · left
    omega
  · right
    omega

/-- Marshaling preserves the opcode and amount for an arbitrary resolved trailing count. -/
theorem callee_ix_read {calleeId : Pubkey} {u cs : SvmState} {inv : CpiInvocation}
    {op : UInt8} {amount : UInt64}
    (hIx9 : inv.dataLen = 9)
    (hBytes : memReadBytes u.mem inv.dataPtr 9 = [op] ++ u64ToLeBytes amount)
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs) :
    let cIxPtr := afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8
    cs.readU8 cIxPtr = op ∧ cs.readU64 (cIxPtr + 1) = amount := by
  intro cIxPtr
  have h1 := memReadBytes_add u.mem inv.dataPtr 1 8
  rw [show (1 + 8 : Nat) = 9 from rfl, hBytes] at h1
  simp only [memReadBytes, List.singleton_append] at h1
  have hOp : u.mem inv.dataPtr = op := (List.cons.inj h1).1.symm
  have hTail : memReadBytes u.mem (inv.dataPtr + 1) 8 = u64ToLeBytes amount := (List.cons.inj h1).2.symm
  have hB0 : cs.mem cIxPtr = op := by
    have h := marshalCpiCalleeState_ix_byte hM (off := 0) (by
      rw [hIx9]
      decide)
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hOp] using h
  have hEq : memReadBytes cs.mem (cIxPtr + 1) 8 = memReadBytes u.mem (inv.dataPtr + 1) 8 := by
    refine bytes_eq_of_offsets fun i hi => ?_
    rw [add1_u64, add1_u64, Nat.add_comm i 1]
    exact marshalCpiCalleeState_ix_byte hM (off := 1 + i) (by
      rw [hIx9]
      change 1 + i < 9
      omega)
  have hW := hEq.trans hTail
  rw [memReadBytes_8_eq_u64ToLeBytes] at hW
  exact ⟨hB0, (memReadU64_eq_readU64 cs _).symm.trans (u64ToLeBytes_injective hW)⟩

/-- The outer Core dispatch parser follows directly from the generic marshaling theorem. -/
theorem parseInput_marshalCpiCalleeState {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw) :
    Input.parseIxOnly ACC_MEM_LO raw =
      .ok (UInt64.ofNat inv.infos.length, calleeView u inv 0, calleeIx u inv, calleeProgram u inv) raw := by
  have parsed := (marshalCpiCalleeState_valid_input marshal).parseIxOnly_valid
  simpa only [cpiCalleeAccSpecs_length geom.resolve] using parsed

/-- The fresh callee stack has the full room used by the open-leg Core proof. -/
theorem callee_stack_room {u raw : SvmState} {inv : CpiInvocation} {program : Pubkey}
    (marshal : marshalCpiCalleeState program u.mem inv = some raw) :
    MathSpecs.StackRoom raw 1024 ∧ raw.stackSp.toNat % 8 = 0 := by
  have stack := (marshalCpiCalleeState_fields marshal).2.2.1
  unfold MathSpecs.StackRoom
  rw [stack]
  decide

private theorem parseStrict7Trail_of_mem_eq {u raw t : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (seven : 7 ≤ inv.infos.length) (hmem : t.mem = raw.mem) :
    parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts t =
      .ok (calleeView u inv 0, calleeView u inv 1, calleeView u inv 2,
        calleeView u inv 3, calleeView u inv 4, calleeView u inv 5,
        calleeView u inv 6, calleeView u inv 7, UInt64.ofNat (inv.infos.length - 7),
        calleeIx u inv, calleeProgram u inv) t := by
  have valid := validSerializedInput_of_mem_eq (s1 := raw) (s2 := t) (by rw [hmem])
    (marshalCpiCalleeState_valid_input marshal)
  have len := cpiCalleeAccSpecs_length geom.resolve
  have bounded : inv.infos.length < 2 ^ 64 := Nat.lt_of_le_of_lt geom.count (by decide)
  have ge : decide (UInt64.ofNat inv.infos.length ≥ 7) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded]
      exact seven))
  have sub : UInt64.ofNat inv.infos.length - 7 = UInt64.ofNat (inv.infos.length - 7) := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded]
      exact seven), UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : inv.infos.length - 7 < 2 ^ 64)]
    rfl
  have first : Input.firstAccount ACC_MEM_LO = calleeView u inv 0 := by
    unfold Input.firstAccount calleeView accPtr
    cases cpiCalleeAccSpecs u.mem inv
    all_goals rfl
  have nc {k : Nat} (hk : k < 7) := valid.nextCursor_at (k := k) (by omega)
  have nd (i : Nat) (hi : i < 7 := by decide) :
      AccountView.requireNonDup (calleeView u inv i) PErr.aliasedAccounts t = .ok () t :=
    (AccountView.requireNonDup_ok_iff ..).mpr
      ⟨hmem ▸ (callee_header_of_transport geom marshal i (by omega)).1, rfl⟩
  have skip := valid.skipAccounts_valid 7 (by omega)
  rw [len] at skip
  unfold parseStrict7Trail Input.numAccounts
  refine TypedInsWithdrawExists.bind_step ((rawLoadU64_ok_iff ..).mpr ⟨valid.numAccsEq.symm, rfl⟩) ?_
  rw [len]
  refine TypedInsWithdrawExists.bind_step (TypedInsWithdrawExists.guard ge) ?_
  rw [first]
  refine TypedInsWithdrawExists.bind_step (nc (by decide)) (TypedInsWithdrawExists.bind_step (nc (by decide))
    (TypedInsWithdrawExists.bind_step (nc (by decide)) (TypedInsWithdrawExists.bind_step (nc (by decide))
    (TypedInsWithdrawExists.bind_step (nc (by decide)) (TypedInsWithdrawExists.bind_step (nc (by decide))
    (TypedInsWithdrawExists.bind_step (nc (by decide)) ?_))))))
  rw [sub]
  exact TypedInsWithdrawExists.bind_step skip
    (TypedInsWithdrawExists.bind_step ((rawLoadU64_ok_iff ..).mpr ⟨valid.ixLenEq.symm, rfl⟩)
    (TypedInsWithdrawExists.bind_step (nd 0) (TypedInsWithdrawExists.bind_step (nd 1)
    (TypedInsWithdrawExists.bind_step (nd 2) (TypedInsWithdrawExists.bind_step (nd 3)
    (TypedInsWithdrawExists.bind_step (nd 4) (TypedInsWithdrawExists.bind_step (nd 5)
    (TypedInsWithdrawExists.bind_step (nd 6) rfl))))))))

/-- The strict Core parser accepts every nonduplicate marshaled `7 + k` layout. -/
theorem parseStrict7Trail_marshalCpiCalleeState {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (seven : 7 ≤ inv.infos.length) :
    parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts raw =
      .ok (calleeView u inv 0, calleeView u inv 1, calleeView u inv 2,
        calleeView u inv 3, calleeView u inv 4, calleeView u inv 5,
        calleeView u inv 6, calleeView u inv 7, UInt64.ofNat (inv.infos.length - 7),
        calleeIx u inv, calleeProgram u inv) raw :=
  parseStrict7Trail_of_mem_eq geom marshal seven rfl

/-- Header-preserving caller writes preserve the complete serialization geometry. -/
theorem SerializedTrail.mem_frame {s t : SvmState} {views : List AccountView} {W : Ptr → Prop}
    (h : SerializedTrail s views) (frame : MemStackOr s t W)
    (clear : ∀ a ∈ views, Avoids a 88 W) : SerializedTrail t views := by
  have hdr (a : AccountView) (ha : a ∈ views) := HdrEq.of_avoids frame (h.headers a ha) (clear a ha)
  have keys : views.map (accKey t) = views.map (accKey s) :=
    List.map_congr_left fun a ha => (hdr a ha).key
  refine ⟨h.headers, keys ▸ h.unique, fun a ha => (hdr a ha).dataLen ▸ h.bounds a ha,
    fun a ha => (hdr a ha).dataLen ▸ h.lengths a ha, fun i j hi hj ne => ?_⟩
  rw [(hdr views[i] (List.getElem_mem hi)).dataLen, (hdr views[j] (List.getElem_mem hj)).dataLen]
  exact h.disjoint i j hi hj ne

/-- Every marshaled data byte comes from the original caller, before CPI buffer construction. -/
theorem initial_byte_from_caller {s u raw : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (i : Nat) (ht : i < (call.inv u).infos.length) (off : Nat)
    (fit : off < ((call.inv u).infos[i]'ht).dataLen.toNat) :
    raw.mem ((calleeView u (call.inv u) i).dataPtr + UInt64.ofNat off) =
      s.mem ((views[i]'(by
        rw [← geom.lengthEq]
        exact ht)).dataPtr + UInt64.ofNat off) := by
  have hv : i < views.length := geom.lengthEq ▸ ht
  have sh := geom.shape i ht
  have dp : (views[i]'hv).dataPtr.toNat = views[i].toNat + 88 :=
    dataPtr_toNat_of_lt (by have := sh.accNW
                            omega)
  have ptr : (views[i].dataPtr + UInt64.ofNat off).toNat = views[i].toNat + 88 + off := by
    rw [u64_add_ofNat_toNat_noWrap (by rw [dp]
                                       have := sh.accNW
                                       omega), dp]
  refine (initial_byte_of_serialized geom marshal i ht off fit).trans (wire.above _ ?_)
  have := sh.accLo
  omega

/-- Arbitrary bounded data slices relocate byte-for-byte, independently of the trailing count. -/
theorem initial_bytes_from_caller {s u raw : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (i : Nat) (ht : i < (call.inv u).infos.length) (off n : Nat)
    (fit : off + n ≤ ((call.inv u).infos[i]'ht).dataLen.toNat) :
    memReadBytes raw.mem ((calleeView u (call.inv u) i).dataPtr + UInt64.ofNat off) n =
      memReadBytes s.mem ((views[i]'(by
        rw [← geom.lengthEq]
        exact ht)).dataPtr + UInt64.ofNat off) n := by
  refine bytes_eq_of_offsets fun j hj => ?_
  have add (p : Ptr) : p + UInt64.ofNat off + UInt64.ofNat j = p + UInt64.ofNat (off + j) := by
    rw [UInt64.ofNat_add, UInt64.add_assoc]
  rw [add, add]
  exact initial_byte_from_caller wire hi geom marshal i ht (off + j) (by omega)

/-- The typed four-byte fields used by Core and SPL relocate from the caller. -/
theorem initial_u32_from_caller {s u raw : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (i : Nat) (ht : i < (call.inv u).infos.length) (off : UInt64)
    (fit : off.toNat + 4 ≤ ((call.inv u).infos[i]'ht).dataLen.toNat) :
    raw.readU32 ((calleeView u (call.inv u) i).dataPtr + off) =
      s.readU32 ((views[i]'(by
        rw [← geom.lengthEq]
        exact ht)).dataPtr + off) := by
  have bytes := initial_bytes_from_caller wire hi geom marshal i ht off.toNat 4 fit
  simp only [UInt64.ofNat_toNat, memReadBytes_4_eq_u32ToLeBytes] at bytes
  exact u32ToLeBytes_injective bytes

/-- Embedded data pubkeys relocate just like header keys, at every bounded data offset. -/
theorem initial_pubkey_from_caller {s u raw : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (i : Nat) (ht : i < (call.inv u).infos.length) (off : UInt64)
    (fit : off.toNat + 32 ≤ ((call.inv u).infos[i]'ht).dataLen.toNat) :
    readPubkey raw ((calleeView u (call.inv u) i).dataPtr + off) =
      readPubkey s ((views[i]'(by
        rw [← geom.lengthEq]
        exact ht)).dataPtr + off) := by
  have bytes := initial_bytes_from_caller wire hi geom marshal i ht off.toNat 32 fit
  simp only [UInt64.ofNat_toNat, memReadBytes_32_eq_pubkeyToBytes] at bytes
  exact pubkeyToBytes_injective bytes

/-- A writable positional meta and successful privilege validation grant effective write access. -/
theorem meta_write_of_resolved {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (priv : cpiPrivilegesValid u.mem inv = true)
    (i : Nat) (hi : i < inv.infos.length)
    (hm : i < (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length)
    (writable : ((decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[i]'hm).isWritable = true)
    (key : (inv.infos[i]'hi).keyPtr =
      ((decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[i]'hm).pubkeyPtr) :
    cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi) = true := by
  obtain ⟨_, _, _, nonzero, resolved, res, check⟩ := (cpiMetasResolveOk_eq_true_iff u.mem inv).mp priv
  have same : resolved = inv.infos := Option.some.inj (res.symm.trans geom.resolve)
  subst resolved
  have caller := (check i hm hi).1
  simp only [writable, Bool.not_true, Bool.false_or] at caller
  have ml : inv.metasLen ≠ 0 := fun zero => by
    simp only [zero] at hm
    change i < 0 at hm
    omega
  have mp := nonzero ml
  have any : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).any
      (fun m => m.isWritable && memEq32 u.mem (inv.infos[i]'hi).keyPtr m.pubkeyPtr) = true :=
    List.any_eq_true.mpr ⟨_, List.getElem_mem hm,
      by simp only [writable, key, memEq32, beq_self_eq_true, Bool.true_and]⟩
  unfold cpiMetaAllowsWrite
  simp only [caller, Bool.not_true, beq_false_of_ne ml, beq_false_of_ne mp,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, any]

private theorem trail_writable_of_sel {u : SvmState} {a : Accs} {mkts : List AccountView}
    {inv : CpiInvocation} {program : Pubkey}
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat =
      expectedCpiMetasList (vtEntriesTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts))
    (geom : TrailCpiTransport u inv (WViews a mkts) program)
    (priv : cpiPrivilegesValid u.mem inv = true)
    (i : Nat) (hi : i < inv.infos.length)
    (sel : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5) :
    cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi) = true := by
  have hm : i < (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length := by
    rw [metas]
    rcases sel with rfl | rfl | rfl | rfl
    all_goals simp [vtEntriesTrail, vtEntries, expectedCpiMetasList]
  refine meta_write_of_resolved geom priv i hi hm ?_ ?_
  · simp only [metas]
    rcases sel with rfl | rfl | rfl | rfl
    all_goals rfl
  · simp only [metas, (geom.shape i hi).keyEq]
    rcases sel with rfl | rfl | rfl | rfl
    all_goals simp [WViews, vtViewsTrail, vtEntriesTrail, vtEntries, expectedCpiMetasList,
      expectedCpiMeta, AccountView.keyPtr]

private theorem trail_signer_of_meta {u : SvmState} {a : Accs} {mkts : List AccountView}
    {inv : CpiInvocation} {program : Pubkey}
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat =
      expectedCpiMetasList (vtEntriesTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts))
    (geom : TrailCpiTransport u inv (WViews a mkts) program)
    (priv : cpiPrivilegesValid u.mem inv = true)
    (hi : 2 < inv.infos.length) :
    cpiMetaAllowsSign u.mem inv (inv.infos[2]'hi) = true := by
  obtain ⟨_, _, _, nonzero, resolved, res, check⟩ := (cpiMetasResolveOk_eq_true_iff u.mem inv).mp priv
  have same : resolved = inv.infos := Option.some.inj (res.symm.trans geom.resolve)
  subst resolved
  have hm : 2 < (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length := by
    rw [metas]
    simp [vtEntriesTrail, vtEntries, expectedCpiMetasList]
  have auth := (check 2 hm hi).2
  have atMeta : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[2]'hm =
      expectedCpiMeta a.vaultAuthPda 0 1 := by
    simp only [metas, vtEntriesTrail, vtEntries]
    rfl
  simp only [atMeta, expectedCpiMeta, show ((1 : UInt8) != 0) = true from rfl,
    Bool.not_true, Bool.false_or] at auth
  have ml : inv.metasLen ≠ 0 := fun eq => by
    rw [eq] at hm
    change 2 < 0 at hm
    omega
  have any : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).any
      (fun m => m.isSigner && memEq32 u.mem (inv.infos[2]'hi).keyPtr m.pubkeyPtr) = true := by
    refine List.any_eq_true.mpr ⟨_, List.getElem_mem hm, ?_⟩
    rw [atMeta, (geom.shape 2 hi).keyEq]
    change true && memEq32 u.mem (a.vaultAuthPda + ABI.accKeyOffset)
      (a.vaultAuthPda + ABI.accKeyOffset) = true
    simp only [memEq32_self]
    rfl
  unfold cpiMetaAllowsSign
  simp only [beq_false_of_ne ml, beq_false_of_ne (nonzero ml), Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, auth, any, Bool.and_true]

/-- The actual vault CPI grants all three payment/gate writes for any trailing-market count. -/
theorem payment_writable_of_transport {s u : SvmState} {a : Accs} {mkts : List AccountView}
    (wire : CpiInvokeSpec s u
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨s.stackSp - 1208 + 1120, 9⟩
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey s a.percProg))
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true)
    (i : Nat) (hi : i <
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).infos.length)
    (selected : i = 1 ∨ i = 3 ∨ i = 5) :
    cpiMetaAllowsWrite u.mem
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).infos[i]'hi)
      = true :=
  trail_writable_of_sel wire.metas geom priv i hi (Or.inr selected)

private theorem trail_payment_access_core {P u : SvmState} {a : Accs} {mkts : List AccountView}
    {ix : LeanSVM.ByteSlice}
    (wire : CpiInvokeSpec P u
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ix
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey P a.percProg))
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true)
    (pFit : PflOff.size.toNat ≤ (P.readU64 (a.vaultPfl + ABI.accDataLenOffset)).toNat)
    (dFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (P.readU64 (a.destTok + ABI.accDataLenOffset)).toNat)
    (vFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (P.readU64 (a.dexVault + ABI.accDataLenOffset)).toNat) :
    TrailPaymentAccess u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) := by
  have seven : 7 ≤
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts).call.inv u).infos.length := by
    rw [geom.lengthEq]
    simp only [WViews, vtViewsTrail, List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨seven, fun i hi sel => trail_writable_of_sel wire.metas geom priv i hi (Or.inr sel), ?_, ?_, ?_⟩
  all_goals
    simp only [wire.infos, expectedCpiInfosList, List.getElem_cons_succ, List.getElem_cons_zero,
      expectedCpiInfo, WViews, vtViewsTrail, List.cons_append, List.nil_append]
  · exact pFit
  · exact dFit
  · exact vFit

/-- All payment-access fields follow from caller lengths and the actual writable CPI metas. -/
theorem payment_access_of_transport {s u : SvmState} {a : Accs} {mkts : List AccountView}
    (wire : CpiInvokeSpec s u
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨s.stackSp - 1208 + 1120, 9⟩
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey s a.percProg))
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true)
    (geometry : VtGeomTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg mkts) :
    TrailPaymentAccess u
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) :=
  trail_payment_access_core wire geom priv geometry.pFit geometry.dFit geometry.vFit

open LeanSVM.Verify.MathSpecs

/-- Caller account data for a nonempty trailing Op 7 invocation. The SPL record is
read in the caller address space with Core's program identity and token interpreter. -/
structure GeneralOp7TrailHyps (s : SvmState) (a : Accs) (mkts : List AccountView)
    (amount : UInt64) : Prop where
  nonempty : 1 ≤ mkts.length
  eight : mkts.length ≤ 8
  linked : ∃ fallback, s.cpiHandler =
    calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback
  room : StackRoom s 2000
  serialized : SerializedTrail s (WViews a mkts)
  program : inAccMem a.percProg 88
  headerClear : ∀ v ∈ a.percProg :: WViews a mkts, Avoids v 88 (Wall a)
  dataClear : ∀ v ∈ WViews a mkts,
    Avoids v.dataPtr (s.readU64 (v + ABI.accDataLenOffset)) (Wall a)
  spl : CoreSplFacts
    { s with
      cpiHandler := defaultCpiHandler
      callerProgramId := pubkeyToBytes (accKey s a.percProg)
      linkedCalleeProgs := [] }
    a.dex a.tokProg a.dexVault a.mint a.destTok amount
  positive : amount > 0
  dexOwner : accOwner s a.dex = accKey s a.percProg
  dexLength : s.readU64 (a.dex + ABI.accDataLenOffset) = DexOff.size
  dexMagic : s.readU32 (a.dex.dataPtr + DexOff.magic) = MAGIC_DEX
  portfolioOwner : accOwner s a.vaultPfl = accKey s a.percProg
  portfolioLength : s.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size
  portfolioMagic : s.readU32 (a.vaultPfl.dataPtr + PflOff.magic) = MAGIC_PORTFOLIO
  portfolioDex : accKey s a.dex = readPubkey s (a.vaultPfl.dataPtr + PflOff.dex)
  portfolioAuthority : accKey s a.vaultAuthPda = readPubkey s (a.vaultPfl.dataPtr + PflOff.owner)
  capital : amount.toNat ≤ (s.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat
  totalCapital : amount.toNat ≤ (s.readU64 (a.dex.dataPtr + DexOff.totalCapital)).toNat
  vaultBalance : amount.toNat ≤ (s.readU64 (a.dex.dataPtr + DexOff.vaultBalance)).toNat
  noOverflow : (s.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat - amount.toNat +
    (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64
  five : 5 * (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm)).toNat ≤
    (s.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat - amount.toNat +
      (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat
  marketLengths : ∀ m ∈ mkts, s.readU64 (m + ABI.accDataLenOffset) = Market.size
  fresh : OpenLegFacts a.vaultPfl.dataPtr (a.percProg + ABI.accKeyOffset) s.slot mkts s

private theorem add_ptr_nat (p off : Ptr) (j : Nat) :
    p + off + UInt64.ofNat j = p + UInt64.ofNat (off.toNat + j) := by
  rw [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]

private structure CalleeReloc {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64} {inv : CpiInvocation}
    (h : GeneralOp7TrailHyps s a mkts amount)
    (geom : TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs) : Prop where
  len : inv.infos.length = 7 + mkts.length
  hdr : ∀ v ∈ a.percProg :: WViews a mkts, HdrEq s P v
  header : ∀ i (hi : i < inv.infos.length),
    accKey { cs with slot := P.slot } (calleeView u inv i) =
      accKey s ((WViews a mkts)[i]'(geom.lengthEq ▸ hi)) ∧
    accOwner { cs with slot := P.slot } (calleeView u inv i) =
      accOwner s ((WViews a mkts)[i]'(geom.lengthEq ▸ hi)) ∧
    ({ cs with slot := P.slot } : SvmState).readU64 (calleeView u inv i + ABI.accDataLenOffset) =
      s.readU64 ((WViews a mkts)[i]'(geom.lengthEq ▸ hi) + ABI.accDataLenOffset)
  infoLen : ∀ i (hi : i < inv.infos.length),
    (inv.infos[i]'hi).dataLen =
      s.readU64 ((WViews a mkts)[i]'(geom.lengthEq ▸ hi) + ABI.accDataLenOffset)
  sizes : (inv.infos[0]'(by omega)).dataLen = DexOff.size ∧
    (inv.infos[1]'(by omega)).dataLen = PflOff.size ∧
    (inv.infos[3]'(by omega)).dataLen = 165 ∧
    (inv.infos[4]'(by omega)).dataLen = 82 ∧
    (inv.infos[5]'(by omega)).dataLen = 165
  byte : ∀ i (hi : i < inv.infos.length) (off : Nat),
    off < (inv.infos[i]'hi).dataLen.toNat →
    ({ cs with slot := P.slot } : SvmState).mem ((calleeView u inv i).dataPtr + UInt64.ofNat off) =
      s.mem (((WViews a mkts)[i]'(geom.lengthEq ▸ hi)).dataPtr + UInt64.ofNat off)
  bounds : ∀ i (hi : i < inv.infos.length),
    inAccMem (calleeView u inv i) (88 + (inv.infos[i]'hi).dataLen.toNat)
  subDisjoint : ∀ i j (hi : i < inv.infos.length) (hj : j < inv.infos.length)
    (o n p q : Nat),
    o + n ≤ 88 + (inv.infos[i]'hi).dataLen.toNat →
    p + q ≤ 88 + (inv.infos[j]'hj).dataLen.toNat →
    (i ≠ j ∨ o + n ≤ p ∨ p + q ≤ o) →
    spansDisjoint (calleeView u inv i + UInt64.ofNat o) (UInt64.ofNat n)
      (calleeView u inv j + UInt64.ofNat p) (UInt64.ofNat q)
  programSpan : inAccMem (calleeProgram u inv) 32
  programKey : readPubkey { cs with slot := P.slot } (calleeProgram u inv) = accKey s a.percProg
  dataSpan : ∀ v ∈ WViews a mkts, SpanValid v.dataPtr (s.readU64 (v + ABI.accDataLenOffset))
  calleeSpan : ∀ i (hi : i < inv.infos.length),
    SpanValid (calleeView u inv i).dataPtr (inv.infos[i]'hi).dataLen

private theorem calleeReloc_of_general {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64} {call : CpiCallArgs}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    (h : GeneralOp7TrailHyps s a mkts amount)
    (frame : MemStackOr s P (Wall a)) (step : StackStep s P 592)
    (wire : CpiInvokeSpec P u call a.percProg ix entries (WViews a mkts))
    (geom : TrailCpiTransport u (call.inv u) (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem (call.inv u) = some cs) :
    CalleeReloc h geom marshal := by
  let inv := call.inv u
  let t := { cs with slot := P.slot }
  let cv := calleeView u inv
  let vs := WViews a mkts
  have len : inv.infos.length = 7 + mkts.length := by
    rw [geom.lengthEq]
    simp only [vtViewsTrail, List.length_append, List.length_cons, List.length_nil]
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have stack : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans step.2 h.room.2
  have hdr (v : AccountView) (hv : v ∈ a.percProg :: vs) : HdrEq s P v := by
    have hv' : inAccMem v 88 := by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.program
      · exact h.serialized.headers v hv
    exact HdrEq.of_avoids frame hv' (h.headerClear v hv)
  have mem (i : Nat) (hi : i < inv.infos.length) : vs[i]'(geom.lengthEq ▸ hi) ∈ vs :=
    List.getElem_mem _
  have header (i : Nat) (hi : i < inv.infos.length) :
      accKey t (cv i) = accKey s (vs[i]'(geom.lengthEq ▸ hi)) ∧
      accOwner t (cv i) = accOwner s (vs[i]'(geom.lengthEq ▸ hi)) ∧
      t.readU64 (cv i + ABI.accDataLenOffset) =
        s.readU64 (vs[i]'(geom.lengthEq ▸ hi) + ABI.accDataLenOffset) := by
    obtain ⟨k, o, sz⟩ := callee_header_from_caller wire geom marshal h.serialized.headers stack i hi
    have hh := hdr _ (List.mem_cons_of_mem _ (mem i hi))
    exact ⟨k.trans hh.key, o.trans hh.owner, sz.trans hh.dataLen⟩
  have infoLen (i : Nat) (hi : i < inv.infos.length) :
      (inv.infos[i]'hi).dataLen = s.readU64 (vs[i]'(geom.lengthEq ▸ hi) + ABI.accDataLenOffset) :=
    (callee_header_of_transport geom marshal i hi).2.2.2.symm.trans (header i hi).2.2
  have sizes : (inv.infos[0]'(by omega)).dataLen = DexOff.size ∧
      (inv.infos[1]'(by omega)).dataLen = PflOff.size ∧
      (inv.infos[3]'(by omega)).dataLen = 165 ∧
      (inv.infos[4]'(by omega)).dataLen = 82 ∧
      (inv.infos[5]'(by omega)).dataLen = 165 := by
    simp only [infoLen, vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ]
    exact ⟨h.dexLength, h.portfolioLength, h.spl.destSz, h.spl.mintSz, h.spl.vaultSz⟩
  have dSpan (v : AccountView) (hv : v ∈ vs) :
      SpanValid v.dataPtr (s.readU64 (v + ABI.accDataLenOffset)) := by
    have hd := h.serialized.headers v hv
    have bd := h.serialized.bounds v hv
    have lt : v.toNat + 88 < 2 ^ 64 := by
      have := hd.2
      omega
    have dp := dataPtr_toNat_of_lt (a := v) lt
    exact ⟨by
      have := hd.1
      omega, by omega⟩
  have byte (i : Nat) (hi : i < inv.infos.length) (off : Nat)
      (fit : off < (inv.infos[i]'hi).dataLen.toNat) :
      t.mem ((cv i).dataPtr + UInt64.ofNat off) =
        s.mem ((vs[i]'(geom.lengthEq ▸ hi)).dataPtr + UInt64.ofNat off) := by
    have viSpan : SpanValid (vs[i]'(geom.lengthEq ▸ hi)).dataPtr (inv.infos[i]'hi).dataLen :=
      infoLen i hi ▸ dSpan _ (mem i hi)
    have unch := frame.accMemUnchanged viSpan (by
      change Avoids (vs[i]'(geom.lengthEq ▸ hi)).dataPtr (inv.infos[i]'hi).dataLen (Wall a)
      rw [infoLen]
      exact h.dataClear _ (mem i hi))
    have offNat : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt (Nat.lt_trans fit (UInt64.toNat_lt _))
    have nw : ((vs[i]'(geom.lengthEq ▸ hi)).dataPtr + UInt64.ofNat off).toNat =
        (vs[i]'(geom.lengthEq ▸ hi)).dataPtr.toNat + off := by
      have := viSpan.2
      rw [u64_add_ofNat_toNat_noWrap]
      omega
    have hsp := viSpan.2
    have hIn : inSpan (vs[i]'(geom.lengthEq ▸ hi)).dataPtr (inv.infos[i]'hi).dataLen
        ((vs[i]'(geom.lengthEq ▸ hi)).dataPtr + UInt64.ofNat off) := ⟨by omega, by omega⟩
    exact (initial_byte_from_caller wire stack geom marshal i hi off fit).trans (unch _ hIn).symm
  have bounds (i : Nat) (hi : i < inv.infos.length) :
      inAccMem (cv i) (88 + (inv.infos[i]'hi).dataLen.toNat) := calleeView_inAccMem geom marshal i hi
  have fullNat (i : Nat) (hi : i < inv.infos.length) :
      (88 + (inv.infos[i]'hi).dataLen).toNat = 88 + (inv.infos[i]'hi).dataLen.toNat := by
    have := (bounds i hi).2
    exact u64_add_toNat_noWrap (by
      change (88 : UInt64).toNat + _ < 2 ^ 64
      omega)
  have subDisjoint (i j : Nat) (hi : i < inv.infos.length) (hj : j < inv.infos.length)
      (o n p q : Nat) (fi : o + n ≤ 88 + (inv.infos[i]'hi).dataLen.toNat)
      (fj : p + q ≤ 88 + (inv.infos[j]'hj).dataLen.toNat)
      (sep : i ≠ j ∨ o + n ≤ p ∨ p + q ≤ o) :
      spansDisjoint (cv i + UInt64.ofNat o) (UInt64.ofNat n)
        (cv j + UInt64.ofNat p) (UInt64.ofNat q) := by
    have bi := (bounds i hi).2
    have bj := (bounds j hj).2
    have addr (k : Nat) (hk : k < inv.infos.length) (off : Nat)
        (ft : off ≤ 88 + (inv.infos[k]'hk).dataLen.toNat) :
        (cv k + UInt64.ofNat off).toNat = (cv k).toNat + off := by
      have := (bounds k hk).2
      exact u64_add_ofNat_toNat_noWrap (by omega)
    have nn : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have qn : (UInt64.ofNat q).toNat = q := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    unfold spansDisjoint
    rw [addr i hi o (by omega), addr j hj p (by omega), nn, qn]
    by_cases eq : i = j
    · subst j
      rcases sep with ne | left | right
      · exact False.elim (ne rfl)
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · have dj := callee_disjoint (inv := inv) geom marshal i j hi hj eq
      unfold spansDisjoint at dj
      rw [fullNat i hi, fullNat j hj] at dj
      dsimp only [cv]
      rcases dj with left | right
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  have programSpan : inAccMem (calleeProgram u inv) 32 := by
    have valid : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) inv.dataLen :=
      marshalCpiCalleeState_valid_input marshal
    have after := valid.accPtr_toNat (Nat.le_refl _)
    change (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem inv) at after
    have nw := valid.noWrap
    have lt1 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv)).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
      change _ + 8 < 2 ^ 64
      omega
    have add8 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem inv) + 8 := by
      rw [u64_add_toNat_noWrap lt1, after]
      rfl
    have lt2 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8).toNat + inv.dataLen.toNat < 2 ^ 64 := by
      rw [add8]
      omega
    have ptr : (calleeProgram u inv).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem inv) + 8 + inv.dataLen.toNat := by
      change (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8 + inv.dataLen).toNat = _
      rw [u64_add_toNat_noWrap lt2, add8]
    have lower : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    change STACK_MEM_HI.toNat ≤ (calleeProgram u inv).toNat ∧ _
    exact ⟨by omega, by omega⟩
  have cSpan (i : Nat) (hi : i < inv.infos.length) :
      SpanValid (cv i).dataPtr (inv.infos[i]'hi).dataLen :=
    (inAccMem_sub (off := 88) (bounds i hi) (by
      change 88 + _ ≤ _
      omega)).spanValid (Nat.le_refl _)
  exact ⟨len, hdr, header, infoLen, sizes, byte, bounds, subDisjoint, programSpan,
    (marshalCpiCalleeState_progId (innerCpi := defaultCpiHandler) marshal).trans
      (hdr a.percProg (by simp)).key,
    dSpan, cSpan⟩

private def minSlotLen : Nat → Nat
  | 0 => DexOff.size.toNat
  | 1 => PflOff.size.toNat
  | 3 => 165
  | 4 => 82
  | 5 => 165
  | _ => 0

section RelocHelpers

variable {s P u cs : SvmState} {a : Accs} {mkts : List AccountView} {amount : UInt64}
  {inv : CpiInvocation} {h : GeneralOp7TrailHyps s a mkts amount}
  {geom : TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg)}
  {marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs}

private theorem reloc_slotSz (rel : CalleeReloc h geom marshal) {i : Nat} (hi : i < 7) :
    minSlotLen i ≤ (inv.infos[i]'(by
      have := rel.len
      omega)).dataLen.toNat := by
  have len := rel.len
  have sizes := rel.sizes
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [sizes.1]
    exact Nat.le_refl _
  · rw [sizes.2.1]
    exact Nat.le_refl _
  · exact Nat.zero_le _
  · rw [sizes.2.2.1]
    decide
  · rw [sizes.2.2.2.1]
    decide
  · rw [sizes.2.2.2.2]
    decide
  · exact Nat.zero_le _

private theorem reloc_bytes (rel : CalleeReloc h geom marshal) (i : Nat) (hi : i < inv.infos.length)
    (off : UInt64) (n : Nat) (fit : off.toNat + n ≤ (inv.infos[i]'hi).dataLen.toNat) :
    memReadBytes ({ cs with slot := P.slot } : SvmState).mem ((calleeView u inv i).dataPtr + off) n =
      memReadBytes s.mem (((WViews a mkts)[i]'(geom.lengthEq ▸ hi)).dataPtr + off) n := by
  refine bytes_eq_of_offsets fun j hj => ?_
  rw [add_ptr_nat, add_ptr_nat]
  exact rel.byte i hi (off.toNat + j) (by omega)

private theorem reloc_bFit (rel : CalleeReloc h geom marshal) (i : Nat) (off : UInt64)
    (hi : i < 7 := by decide) (f : off.toNat < minSlotLen i := by decide) :
    ({ cs with slot := P.slot } : SvmState).mem ((calleeView u inv i).dataPtr + off) =
      s.mem (((WViews a mkts)[i]'(by
        rw [← geom.lengthEq]
        have := rel.len
        omega)).dataPtr + off) := by
  have len := rel.len
  simpa only [UInt64.ofNat_toNat] using
    rel.byte i (by omega) off.toNat (Nat.lt_of_lt_of_le f (reloc_slotSz rel hi))

private theorem reloc_zFit (rel : CalleeReloc h geom marshal) (i : Nat) (off : UInt64)
    (hi : i < 7 := by decide) (f : off.toNat + 4 ≤ minSlotLen i := by decide) :
    ({ cs with slot := P.slot } : SvmState).readU32 ((calleeView u inv i).dataPtr + off) =
      s.readU32 (((WViews a mkts)[i]'(by
        rw [← geom.lengthEq]
        have := rel.len
        omega)).dataPtr + off) := by
  have len := rel.len
  have eq := reloc_bytes rel i (by omega) off 4 (Nat.le_trans f (reloc_slotSz rel hi))
  simp only [memReadBytes_4_eq_u32ToLeBytes] at eq
  exact u32ToLeBytes_injective eq

private theorem reloc_wFit (rel : CalleeReloc h geom marshal) (i : Nat) (off : UInt64)
    (hi : i < 7 := by decide) (f : off.toNat + 8 ≤ minSlotLen i := by decide) :
    ({ cs with slot := P.slot } : SvmState).readU64 ((calleeView u inv i).dataPtr + off) =
      s.readU64 (((WViews a mkts)[i]'(by
        rw [← geom.lengthEq]
        have := rel.len
        omega)).dataPtr + off) := by
  have len := rel.len
  have eq := reloc_bytes rel i (by omega) off 8 (Nat.le_trans f (reloc_slotSz rel hi))
  simp only [memReadBytes_8_eq_u64ToLeBytes] at eq
  exact u64ToLeBytes_injective eq

private theorem reloc_kFit (rel : CalleeReloc h geom marshal) (i : Nat) (off : UInt64)
    (hi : i < 7 := by decide) (f : off.toNat + 32 ≤ minSlotLen i := by decide) :
    readPubkey { cs with slot := P.slot } ((calleeView u inv i).dataPtr + off) =
      readPubkey s (((WViews a mkts)[i]'(by
        rw [← geom.lengthEq]
        have := rel.len
        omega)).dataPtr + off) := by
  have len := rel.len
  have eq := reloc_bytes rel i (by omega) off 32 (Nat.le_trans f (reloc_slotSz rel hi))
  simp only [memReadBytes_32_eq_pubkeyToBytes] at eq
  exact pubkeyToBytes_injective eq

private theorem reloc_wD (rel : CalleeReloc h geom marshal) (i j : Nat) (n q : UInt64)
    (hi : i < 7 := by decide) (hj : j < 7 := by decide) (ne : i ≠ j := by decide)
    (fi : n.toNat ≤ 88 + minSlotLen i := by decide)
    (fj : q.toNat ≤ 88 + minSlotLen j := by decide) :
    spansDisjoint (calleeView u inv i) n (calleeView u inv j) q := by
  have len := rel.len
  have dj := rel.subDisjoint i j (by omega) (by omega) 0 n.toNat 0 q.toNat
    (by simpa using Nat.le_trans fi (Nat.add_le_add_left (reloc_slotSz rel hi) 88))
    (by simpa using Nat.le_trans fj (Nat.add_le_add_left (reloc_slotSz rel hj) 88)) (Or.inl ne)
  simpa only [UInt64.ofNat_toNat, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using dj

private theorem reloc_dataAvoids (rel : CalleeReloc h geom marshal)
    (i j : Nat) (hi : i < inv.infos.length) (hj : j < inv.infos.length) (o n p q : Nat)
    (fi : o + n ≤ 88 + (inv.infos[i]'hi).dataLen.toNat)
    (fj : 88 + p + q ≤ 88 + (inv.infos[j]'hj).dataLen.toNat)
    (sep : i ≠ j ∨ o + n ≤ 88 + p ∨ 88 + p + q ≤ o) :
    Avoids (calleeView u inv i + UInt64.ofNat o) (UInt64.ofNat n)
      (inSpan ((calleeView u inv j).dataPtr + UInt64.ofNat p) (UInt64.ofNat q)) := by
  refine Avoids.span ?_
  change spansDisjoint _ _ (calleeView u inv j + 88 + UInt64.ofNat p) _
  rw [UInt64.add_assoc, show (88 : Ptr) = UInt64.ofNat 88 from rfl, ← UInt64.ofNat_add]
  exact rel.subDisjoint i j hi hj o n (88 + p) q fi fj sep

private theorem reloc_fullDisj (rel : CalleeReloc h geom marshal)
    {i j : Nat} (hi : i < inv.infos.length) (hj : j < inv.infos.length)
    {sz : UInt64} (hsz : (inv.infos[j]'hj).dataLen = sz) (ne : i ≠ j) :
    spansDisjoint (calleeView u inv i) (88 + (inv.infos[i]'hi).dataLen)
      (calleeView u inv j) (88 + sz) := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have fi : (88 + (inv.infos[i]'hi).dataLen).toNat = 88 + (inv.infos[i]'hi).dataLen.toNat := by
    have := (rel.bounds i hi).2
    exact u64_add_toNat_noWrap (by omega)
  have fj : (88 + sz).toNat = 88 + (inv.infos[j]'hj).dataLen.toNat := by
    rw [← hsz]
    have := (rel.bounds j hj).2
    exact u64_add_toNat_noWrap (by omega)
  have dj := rel.subDisjoint i j hi hj 0 (88 + (inv.infos[i]'hi).dataLen).toNat 0 (88 + sz).toNat
    (by omega) (by omega) (Or.inl ne)
  simpa only [UInt64.ofNat_toNat, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using dj

private theorem reloc_struct {α : Type} (c : TypedStructCodec α) {t : SvmState} {p q : Ptr}
    (hp : SpanValid p c.size) (hq : SpanValid q c.size)
    (eq : ∀ k, k < c.size.toNat → t.mem (p + UInt64.ofNat k) = s.mem (q + UInt64.ofNat k)) :
    c.read t p = c.read s q :=
  (c.readBytes_eq hp (ba := readByteArray s q c.size.toNat) fun k hk =>
    (byteArrayRead_readByteArray s q c.size.toNat k hk).trans (eq k hk).symm).symm.trans
    (c.readBytes_eq hq (ba := readByteArray s q c.size.toNat) fun k hk =>
      byteArrayRead_readByteArray s q c.size.toNat k hk)

end RelocHelpers

private theorem callee_trailCursors {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} {t : SvmState}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (hmem : t.mem = raw.mem) (n k : Nat) (fit : k + n ≤ inv.infos.length) :
    TrailCursors (calleeView u inv k) ((List.range n).map (fun i => calleeView u inv (k + i))) t := by
  have valid := validSerializedInput_of_mem_eq (s1 := raw) (s2 := t) (by rw [hmem])
    (marshalCpiCalleeState_valid_input marshal)
  induction n generalizing k with
  | zero => trivial
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero]
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Function.comp_def]
      have run := valid.nextCursor_at (k := k) (by
        rw [cpiCalleeAccSpecs_length geom.resolve]
        omega)
      rw [nextCursor_ok_iff] at run
      refine ⟨rfl, (nextCursor_ok_iff ..).mpr ⟨rfl, run.2⟩, ?_⟩
      simpa only [List.range_succ_eq_map, List.map_cons, List.map_map,
        Function.comp_def, Nat.add_zero, Nat.add_succ, Nat.succ_add] using ih (k + 1) (by omega)

/-- Caller freshness survives the vault prefix and positional callee serialization. -/
theorem callee_fresh_of_general {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64} {call : CpiCallArgs}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    (h : GeneralOp7TrailHyps s a mkts amount)
    (frame : MemStackOr s P (Wall a)) (plain : Plain s P) (step : StackStep s P 592)
    (wire : CpiInvokeSpec P u call a.percProg ix entries (WViews a mkts))
    (geom : TrailCpiTransport u (call.inv u) (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem (call.inv u) = some cs) :
    let inv := call.inv u
    OpenPortfolioFresh (calleeView u inv 1).dataPtr (calleeProgram u inv) (calleeView u inv 7)
      (UInt64.ofNat (inv.infos.length - 7)) { cs with slot := P.slot }.slot
      (calleeMarkets u inv) { cs with slot := P.slot } := by
  let inv := call.inv u
  let t := { cs with slot := P.slot }
  have rel := calleeReloc_of_general h frame step wire geom marshal
  change TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg) at geom
  change marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs at marshal
  change CalleeReloc h geom marshal at rel
  change OpenPortfolioFresh (calleeView u inv 1).dataPtr (calleeProgram u inv) (calleeView u inv 7)
    (UInt64.ofNat (inv.infos.length - 7)) t.slot (calleeMarkets u inv) t
  have len := rel.len
  have bounded : mkts.length < 2 ^ 64 := Nat.lt_of_le_of_lt h.eight (by decide)
  have slot : P.slot = s.slot := by
    obtain ⟨m, stk, rfl⟩ := plain
    rfl
  have atMkt (i : Nat) (hi : i < mkts.length) :
      (WViews a mkts)[7 + i]'(by
        simp only [WViews, vtViewsTrail, List.length_append, List.length_cons, List.length_nil]
        omega) = mkts[i] := by
    simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
      Nat.add_comm 7 i, Nat.add_succ, Nat.add_zero, List.getElem_cons_succ]
  have pflSpan : SpanValid a.vaultPfl.dataPtr PflOff.size := by
    simpa only [h.portfolioLength] using rel.dataSpan a.vaultPfl (by simp [WViews, vtViewsTrail])
  have legOff (p j : Ptr) : Core.Kernels.legPtrAt p j = p + UInt64.ofNat (144 + j.toNat * 104) := by
    simp [Core.Kernels.legPtrAt, slotAddr, PortfolioHeader.size, Leg.size,
      UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.add_assoc]
  have legFit (j : UInt64) (hj : j.toNat < 8) :
      (UInt64.ofNat (144 + j.toNat * 104)).toNat + Leg.size.toNat ≤ PflOff.size.toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    change 144 + j.toNat * 104 + 104 ≤ 976
    omega
  have cpSpan : SpanValid (calleeView u inv 1).dataPtr PflOff.size := by
    simpa only [rel.sizes.2.1] using rel.calleeSpan 1 (by omega)
  have legRead (j : UInt64) (hj : j.toNat < 8) :
      Leg.read t (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j) =
        Leg.read s (Core.Kernels.legPtrAt a.vaultPfl.dataPtr j) := by
    have cpLeg : SpanValid (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j) Leg.size := by
      rw [legOff]
      exact cpSpan.subspan (legFit j hj)
    have pflLeg : SpanValid (Core.Kernels.legPtrAt a.vaultPfl.dataPtr j) Leg.size := by
      rw [legOff]
      exact pflSpan.subspan (legFit j hj)
    refine reloc_struct (svm_codec Leg) cpLeg pflLeg fun k hk => ?_
    rw [legOff, legOff, UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add]
    simpa [WViews, vtViewsTrail] using rel.byte 1 (by omega) (144 + j.toNat * 104 + k) (by
      rw [rel.sizes.2.1]
      change 144 + j.toNat * 104 + k < 976
      change k < 104 at hk
      omega)
  have mktLen (i : Nat) (hi : i < mkts.length) : (inv.infos[7 + i]'(by omega)).dataLen = Market.size := by
    rw [rel.infoLen, atMkt i hi]
    exact h.marketLengths _ (List.getElem_mem hi)
  have marketRead (i : Nat) (hi : i < mkts.length) :
      Market.read t (calleeView u inv (7 + i)).dataPtr = Market.read s mkts[i].dataPtr := by
    have cmSpan : SpanValid (calleeView u inv (7 + i)).dataPtr Market.size := by
      simpa only [mktLen i hi] using rel.calleeSpan (7 + i) (by omega)
    have hm := List.getElem_mem hi
    have smSpan : SpanValid mkts[i].dataPtr Market.size := by
      simpa only [h.marketLengths _ hm] using rel.dataSpan mkts[i] (by simp [WViews, vtViewsTrail, hm])
    refine reloc_struct (svm_codec Market) cmSpan smSpan fun k hk => ?_
    simpa only [atMkt i hi] using rel.byte (7 + i) (by omega) k (by rwa [mktLen i hi])
  have members (m : AccountView) (hm : m ∈ calleeMarkets u inv) :
      ∃ i, ∃ hi : i < mkts.length, m = calleeView u inv (7 + i) := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    have bound := List.mem_range.mp hi
    exact ⟨i, by omega, rfl⟩
  refine ⟨?_, ?_, callee_trailCursors geom marshal (t := t) rfl (inv.infos.length - 7) 7 (by omega),
      ?_, ?_, ?_, rel.programSpan, ?_, ?_, ?_⟩
  · apply UInt64.lt_iff_toNat_lt.mpr
    change 0 < (UInt64.ofNat (inv.infos.length - 7)).toNat
    rw [len, Nat.add_sub_cancel_left, UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded]
    exact h.nonempty
  · change (UInt64.ofNat (inv.infos.length - 7)).toNat = (calleeMarkets u inv).length
    simp only [calleeMarkets, List.length_map, List.length_range, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := members m hm
    have span := rel.bounds (7 + i) (by omega)
    exact ⟨span.1, by
      have := span.2
      omega⟩
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := members m hm
    simpa only [mktLen i hi] using rel.calleeSpan (7 + i) (by omega)
  · intro j hj
    rw [legOff]
    exact cpSpan.subspan (legFit j hj)
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := members m hm
    exact (callee_header_of_transport geom marshal (7 + i) (by omega)).1
  · intro x hx y hy eq
    obtain ⟨i, hi, rfl⟩ := members x hx
    obtain ⟨j, hj, rfl⟩ := members y hy
    rw [(rel.header (7 + i) (by omega)).1, atMkt i hi, (rel.header (7 + j) (by omega)).1, atMkt j hj] at eq
    have viewsLen := geom.lengthEq
    have same : 7 + i = 7 + j := h.serialized.unique.eq_of_getElem_eq
      (by
        simp only [List.length_map]
        omega)
      (by
        simp only [List.length_map]
        omega)
      (by simpa only [List.getElem_map, atMkt i hi, atMkt j hj] using eq)
    exact congrArg (calleeView u inv) same
  · intro j hj
    dsimp only [OpenLegFacts]
    rw [legRead j hj]
    rcases h.fresh j hj with inactive | flat | ⟨m, hm, ne, key, own, sz, mag, rest⟩
    · exact Or.inl inactive
    · exact Or.inr (Or.inl flat)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      have hhi := rel.header (7 + i) (by omega)
      refine Or.inr (Or.inr ⟨calleeView u inv (7 + i),
        List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩, ?_, ?_, ?_, ?_, ?_⟩)
      · have span := rel.bounds (7 + i) (by omega)
        intro zero
        rw [zero] at span
        exact (by decide : ¬ STACK_MEM_HI.toNat ≤ (0 : UInt64).toNat) span.1
      · exact hhi.1.trans (by simpa only [atMkt i hi] using key)
      · rw [rel.programKey]
        exact hhi.2.1.trans (by simpa only [atMkt i hi, accKey, AccountView.keyPtr] using own)
      · exact hhi.2.2.trans (by simpa only [atMkt i hi] using sz)
      · simpa only [marketRead i hi, show t.slot = s.slot from slot] using And.intro mag rest

private theorem marshal_callerSlotPrivileges {pid : Pubkey} {m : Ptr → UInt8}
    {inv : CpiInvocation} {cs : SvmState} (hm : marshalCpiCalleeState pid m inv = some cs) :
    cs.callerSlotPrivileges = pinCpiCallerSlots (fun p =>
      ((List.range (cpiCalleeAccSpecs m inv).length).find? fun i =>
        p == calleeView { mem := m } inv i + ABI.accLamportsOffset).bind fun i =>
        match (cpiCalleeAccSpecs m inv)[i]? with
        | some e => if e.isDup then none else some (e.isSigner != 0, e.isWritable != 0)
        | none => none) := by
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hm
  split at hm
  · cases hm
    rfl
  · cases hm

private structure CalleeMetaOk {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64} {inv : CpiInvocation}
    (h : GeneralOp7TrailHyps s a mkts amount)
    (geom : TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs) : Prop where
  wr : ∀ i (hi : i < inv.infos.length), i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5 →
    ({ cs with slot := P.slot } : SvmState).mem (calleeView u inv i + ABI.accIsWritableOffset) ≠ 0 ∧
      ((cpiCalleeAccSpecs u.mem inv)[i]'(cpiCalleeAccSpecs_length geom.resolve ▸ hi)).isWritable = 1
  ownerSig : ({ cs with slot := P.slot } : SvmState).mem (calleeView u inv 2 + ABI.accIsSignerOffset) ≠ 0
  caller : ∀ i (_hi : i < inv.infos.length), CallerAccount { cs with slot := P.slot } (calleeView u inv i)
  callerWr : ∀ i (_hi : i < inv.infos.length), i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5 →
    SplTokenSpecs.accCallerWritable { cs with slot := P.slot } (calleeView u inv i) = true
  baseOk : CoreBaselineOk { cs with slot := P.slot } (calleeView u inv 0) (calleeView u inv 1) PflOff.size

private theorem calleeMetaOk_of_general {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64} {inv : CpiInvocation}
    (h : GeneralOp7TrailHyps s a mkts amount)
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat =
      expectedCpiMetasList (vtEntriesTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts))
    (geom : TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs)
    (priv : cpiPrivilegesValid u.mem inv = true)
    (rel : CalleeReloc h geom marshal) : CalleeMetaOk h geom marshal := by
  let t := { cs with slot := P.slot }
  let cv := calleeView u inv
  let specs := cpiCalleeAccSpecs u.mem inv
  have len := rel.len
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have sizes := rel.sizes
  have slen : specs.length = inv.infos.length := cpiCalleeAccSpecs_length geom.resolve
  have valid := marshalCpiCalleeState_valid_input marshal
  have fields := marshalCpiCalleeState_fields marshal
  have spec (i : Nat) (hi : i < inv.infos.length) :
      specs[i]'(by omega) = cpiCalleeAccSpec u.mem inv (inv.infos[i]'hi) := by
    have hsp : specs = inv.infos.map (cpiCalleeAccSpec u.mem inv) := callee_specs_of_transport geom
    simp only [hsp, List.getElem_map]
  have nd (i : Nat) (hi : i < inv.infos.length) : (specs[i]'(by omega)).isDup = false := by
    rw [spec i hi]
    rfl
  have signer := trail_signer_of_meta metas geom priv (by omega)
  have wr (i : Nat) (hi : i < inv.infos.length) (sel : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5) :
      t.mem (cv i + ABI.accIsWritableOffset) ≠ 0 ∧
        (specs[i]'(cpiCalleeAccSpecs_length geom.resolve ▸ hi)).isWritable = 1 := by
    have sv := valid.slotsValid i (by omega : i < specs.length)
    unfold ValidAccSlot at sv
    rw [nd i hi] at sv
    have sw : (specs[i]'(cpiCalleeAccSpecs_length geom.resolve ▸ hi)).isWritable = 1 := by
      rw [spec i hi]
      simp only [cpiCalleeAccSpec, trail_writable_of_sel metas geom priv i hi sel, ↓reduceIte]
    refine ⟨?_, sw⟩
    change cs.readU8 (cv i + ABI.accIsWritableOffset) ≠ 0
    rw [sv.2.2.1, sw]
    decide
  have ownerSig : t.mem (cv 2 + ABI.accIsSignerOffset) ≠ 0 := by
    have sv := valid.slotsValid 2 (by omega : 2 < specs.length)
    unfold ValidAccSlot at sv
    rw [nd 2 (by omega)] at sv
    change cs.readU8 (cv 2 + ABI.accIsSignerOffset) ≠ 0
    rw [sv.2.1, spec 2 (by omega)]
    simp only [cpiCalleeAccSpec, signer, ↓reduceIte]
    decide
  have slotTable : t.callerSlotPrivileges = pinCpiCallerSlots (fun p =>
      ((List.range specs.length).find? fun i => p == cv i + ABI.accLamportsOffset).bind fun i =>
        match specs[i]? with
        | some specEntry => if specEntry.isDup then none else some (specEntry.isSigner != 0, specEntry.isWritable != 0)
        | none => none) := by
    change cs.callerSlotPrivileges = _
    exact marshal_callerSlotPrivileges marshal
  have slotLookup (i : Nat) (hi : i < inv.infos.length) :
      t.callerSlotPrivileges (cv i + ABI.accLamportsOffset) =
        some ((specs[i]'(by omega)).isSigner != 0, (specs[i]'(by omega)).isWritable != 0) := by
    dsimp only [cv]
    have ptr (j : Nat) (hj : j < inv.infos.length) :
        (calleeView u inv j + ABI.accLamportsOffset).toNat = (calleeView u inv j).toNat + 72 := by
      have := (rel.bounds j hj).2
      exact u64_add_toNat_noWrap (by
        change (calleeView u inv j).toNat + 72 < 2 ^ 64
        omega)
    have nz : calleeView u inv i + ABI.accLamportsOffset ≠ 0 := fun eq => by
      have lo := (rel.bounds i hi).1
      have pos : 0 < STACK_MEM_HI.toNat := by decide
      have eqNat := congrArg UInt64.toNat eq
      rw [ptr i hi] at eqNat
      change (calleeView u inv i).toNat + 72 = 0 at eqNat
      omega
    have neq (j : Nat) (hj : j < inv.infos.length) (ne : j ≠ i) :
        calleeView u inv i + ABI.accLamportsOffset ≠ calleeView u inv j + ABI.accLamportsOffset := fun eq => by
      have eqNat := congrArg UInt64.toNat eq
      rw [ptr i hi, ptr j hj] at eqNat
      have dj := reloc_fullDisj rel hi hj rfl (Ne.symm ne)
      unfold spansDisjoint at dj
      have fi : (88 + (inv.infos[i]'hi).dataLen).toNat = 88 + (inv.infos[i]'hi).dataLen.toNat := by
        have := (rel.bounds i hi).2
        exact u64_add_toNat_noWrap (by omega)
      have fj : (88 + (inv.infos[j]'hj).dataLen).toNat = 88 + (inv.infos[j]'hj).dataLen.toNat := by
        have := (rel.bounds j hj).2
        exact u64_add_toNat_noWrap (by omega)
      rw [fi, fj] at dj
      rcases dj with left | right
      all_goals omega
    have find : ∀ xs : List Nat, (∀ j ∈ xs, j < inv.infos.length) → i ∈ xs →
        xs.find? (fun j => calleeView u inv i + ABI.accLamportsOffset ==
          calleeView u inv j + ABI.accLamportsOffset) = some i := by
      intro xs
      induction xs with
      | nil => simp
      | cons j js ih =>
        intro bound member
        by_cases eq : j = i
        · subst j
          simp only [List.find?, beq_self_eq_true]
        · simp only [List.find?, beq_false_of_ne (neq j (bound j (by simp)) eq)]
          exact ih (fun k hk => bound k (List.mem_cons_of_mem _ hk))
            ((List.mem_cons.mp member).resolve_left (Ne.symm eq))
    rw [slotTable]
    unfold pinCpiCallerSlots
    rw [beq_false_of_ne nz]
    dsimp only
    rw [find _ (fun j hj => by
      have := List.mem_range.mp hj
      omega) (List.mem_range.mpr (by omega))]
    simp only [Option.bind_some, List.getElem?_eq_getElem (by omega : i < specs.length),
      nd i hi, Bool.false_eq_true, ↓reduceIte]
  have caller (i : Nat) (hi : i < inv.infos.length) : CallerAccount t (cv i) := by
    dsimp only [cv]
    have loc := valid.accPtr_toNat (k := i) (by
      change i ≤ specs.length
      omega)
    change (calleeView u inv i).toNat = _ at loc
    have bd := (rel.bounds i hi).2
    refine ⟨by omega, by omega, ?_⟩
    rw [slotLookup i hi]
    simp only [Option.isSome_some, Bool.or_true]
  have callerWr (i : Nat) (hi : i < inv.infos.length) (sel : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5) :
      SplTokenSpecs.accCallerWritable t (cv i) = true := by
    unfold SplTokenSpecs.accCallerWritable
    rw [slotLookup i hi, (wr i hi sel).2]
    rfl
  have baselineSlots (sl : UInt64 × Bool) (hs : sl ∈ t.cpiBaselineSlots) :
      ∃ i, ∃ hi : i < inv.infos.length, sl = (cv i, (specs[i]'(by omega)).isWritable != 0) := by
    have base := marshalCpiCalleeStateWith_baseline marshal
    change sl ∈ cs.cpiBaselineSlots at hs
    rw [base.2] at hs
    obtain ⟨⟨specEntry, i⟩, member, eq⟩ := List.mem_filterMap.mp hs
    obtain ⟨hi, spEq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp member)
    dsimp only at spEq
    change i < specs.length at hi
    have ii : i < inv.infos.length := by omega
    refine ⟨i, ii, ?_⟩
    rw [← spEq] at eq
    change (if (specs[i]'hi).isDup = true then none else some (cv i, (specs[i]'hi).isWritable != 0)) = some sl at eq
    rw [nd i ii] at eq
    exact (Option.some.inj eq).symm
  have lenRead (i : Nat) (hi : i < inv.infos.length) :
      memReadU64 t.mem (cv i + 80) = (inv.infos[i]'hi).dataLen :=
    (memReadU64_eq_readU64 t _).trans (callee_header_of_transport geom marshal i hi).2.2.2
  have baseOk : CoreBaselineOk t (cv 0) (cv 1) PflOff.size := by
    intro _
    refine ⟨t.mem, (marshalCpiCalleeStateWith_baseline marshal).1, ?_, ?_⟩
    · change cpiDirectDiffValid cs.mem cs.mem cs.callerProgramId cs.cpiBaselineSlots = true
      rw [fields.2.2.2.1]
      refine TypedCoreCpiDischarge.cpiDirectDiffValid_refl _ _ _ fun sl hs => ?_
      obtain ⟨i, hi, rfl⟩ := baselineSlots sl hs
      dsimp only
      rw [lenRead i hi]
      have max := UInt64.le_iff_toNat_le.mp (geom.originalLength i hi).2
      change (inv.infos[i]'hi).dataLen.toNat ≤ 10485760 at max
      change (inv.infos[i]'hi).dataLen.toNat + 10240 < 2 ^ 64
      omega
    · intro sl hs
      obtain ⟨i, hi, rfl⟩ := baselineSlots sl hs
      dsimp only [cv]
      have bd := rel.bounds i hi
      rw [lenRead i hi]
      refine ⟨bd.1, by
        have := bd.2
        omega, ?_⟩
      by_cases special : i = 0 ∨ i = 1
      · left
        have writableSlot : (specs[i]'(by omega)).isWritable = 1 :=
          (wr i hi (special.elim Or.inl (Or.inr ∘ Or.inl))).2
        refine ⟨by
          rw [writableSlot]
          rfl, ?_, fun x hx writes => ?_⟩
        · rw [memReadBytes_32_eq_pubkeyToBytes]
          change (pubkeyToBytes (accOwner t (cv i)) == cs.callerProgramId) = true
          rw [fields.2.2.2.1, (rel.header i hi).2.1]
          have ownS : accOwner s ((WViews a mkts)[i]'(geom.lengthEq ▸ hi)) = accKey s a.percProg := by
            rcases special with rfl | rfl
            · exact h.dexOwner
            · exact h.portfolioOwner
          rw [ownS.trans (rel.hdr a.percProg (by simp)).key.symm]
          exact beq_self_eq_true _
        · rcases writes with dexWrite | pflWrite
          · have sep : i ≠ 0 ∨ 80 + 8 ≤ 88 + 88 ∨ 88 + 88 + 48 ≤ 80 := by
              by_cases eq : i = 0
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inl eq
            have dj := reloc_dataAvoids rel i 0 hi (by omega) 80 8 88 48 (by omega) (by
              rw [sizes.1]
              decide) sep
            exact dj x hx dexWrite
          · have sep : i ≠ 1 ∨ 80 + 8 ≤ 88 + 88 ∨ 88 + 88 + 320 ≤ 80 := by
              by_cases eq : i = 1
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inl eq
            have dj := reloc_dataAvoids rel i 1 hi (by omega) 80 8 88 320 (by omega) (by
              rw [sizes.2.1]
              decide) sep
            exact dj x hx pflWrite
      · right
        have ne0 : i ≠ 0 := fun eq => special (Or.inl eq)
        have ne1 : i ≠ 1 := fun eq => special (Or.inr eq)
        exact ⟨reloc_fullDisj rel hi (by omega) sizes.1 ne0,
          reloc_fullDisj rel hi (by omega) sizes.2.1 ne1⟩
  exact ⟨wr, ownerSig, caller, callerWr, baseOk⟩

private theorem general_spl_facts {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64} {inv : CpiInvocation}
    (h : GeneralOp7TrailHyps s a mkts amount) (plain : Plain s P)
    (invAlloc : inv.txDataAllocated = P.txDataAllocated)
    (geom : TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs)
    (rel : CalleeReloc h geom marshal) (metaOk : CalleeMetaOk h geom marshal) :
    CoreSplFacts { cs with slot := P.slot }
      (calleeView u inv 0) (calleeView u inv 6) (calleeView u inv 5)
      (calleeView u inv 4) (calleeView u inv 3) amount := by
  let t := { cs with slot := P.slot }
  let cv := calleeView u inv
  have len := rel.len
  have sizes := rel.sizes
  have fields := marshalCpiCalleeState_fields marshal
  have h0 := rel.header 0 (by omega)
  have h3 := rel.header 3 (by omega)
  have h4 := rel.header 4 (by omega)
  have h5 := rel.header 5 (by omega)
  have h6 := rel.header 6 (by omega)
  simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
    List.getElem_cons_zero, List.getElem_cons_succ] at h0 h3 h4 h5 h6
  have noLinked : cs.linkedCalleeProgs = [] := by
    unfold marshalCpiCalleeState marshalCpiCalleeStateWith at marshal
    split at marshal
    · cases marshal
      rfl
    · cases marshal
  exact {
    handler := fields.2.2.2.2.2
    budget := by
      change cs.txDataAllocated ≤ MAX_TX_DATA_ALLOC
      rw [fields.2.2.2.2.1, invAlloc]
      obtain ⟨m, stk, rfl⟩ := plain
      exact h.spl.budget
    directMode := by
      change ¬ cs.linkedCalleeProgs.contains _
      rw [noLinked]
      decide
    callerLen := by
      change cs.callerProgramId.length = 32
      rw [fields.2.2.2.1]
      simp only [pubkeyToBytes, u64ToLeBytes, List.length_append, List.length_cons, List.length_nil]
    dexSpan := ⟨(rel.bounds 0 (by omega)).1, by
      have := sizes.1 ▸ (rel.bounds 0 (by omega)).2
      have : 224 ≤ 88 + DexOff.size.toNat := by decide
      omega⟩
    tokSpan := ⟨(rel.bounds 6 (by omega)).1, by
      have := (rel.bounds 6 (by omega)).2
      omega⟩
    vaultSpan := by simpa [sizes.2.2.2.2] using rel.bounds 5 (by omega)
    mintSpan := by simpa [sizes.2.2.2.1] using rel.bounds 4 (by omega)
    destSpan := by simpa [sizes.2.2.1] using rel.bounds 3 (by omega)
    disjDV := reloc_wD rel 0 5 224 253
    disjDM := reloc_wD rel 0 4 224 170
    disjDD := reloc_wD rel 0 3 224 253
    disjDT := reloc_wD rel 0 6 224 88
    disjVD := reloc_wD rel 5 3 253 253
    disjVM := reloc_wD rel 5 4 253 170
    disjDMt := reloc_wD rel 3 4 253 170
    disjBal := by
      change spansDisjoint (cv 5 + 88 + 64) 8 (cv 3 + 88 + 64) 8
      rw [UInt64.add_assoc, UInt64.add_assoc]
      exact rel.subDisjoint 5 3 (by omega) (by omega) 152 8 152 8
        (by
          rw [sizes.2.2.2.2]
          decide)
        (by
          rw [sizes.2.2.1]
          decide)
        (Or.inl (by decide))
    tokNonDup := (callee_header_of_transport geom marshal 6 (by omega)).1
    mintNonDup := (callee_header_of_transport geom marshal 4 (by omega)).1
    vaultNonDup := (callee_header_of_transport geom marshal 5 (by omega)).1
    tokKey := h6.1.trans h.spl.tokKey
    dexMint := (h4.1.trans h.spl.dexMint).trans (reloc_kFit rel 0 DexOff.quoteMint).symm
    dexVault := (h5.1.trans h.spl.dexVault).trans (reloc_kFit rel 0 DexOff.vaultPda).symm
    destNeVault := fun eq => h.spl.destNeVault (h3.1.symm.trans (eq.trans h5.1))
    mintNeDest := fun eq => h.spl.mintNeDest (h4.1.symm.trans (eq.trans h3.1))
    vaultNeMint := fun eq => h.spl.vaultNeMint (h5.1.symm.trans (eq.trans h4.1))
    vaultOwn := h5.2.1.trans h.spl.vaultOwn
    mintOwn := h4.2.1.trans h.spl.mintOwn
    destOwn := h3.2.1.trans h.spl.destOwn
    vaultSz := h5.2.2.trans h.spl.vaultSz
    mintSz := h4.2.2.trans h.spl.mintSz
    destSz := h3.2.2.trans h.spl.destSz
    vaultWritable := metaOk.callerWr 5 (by omega) (by simp)
    destWritable := metaOk.callerWr 3 (by omega) (by simp)
    mintInit := (reloc_bFit rel 4 45).trans h.spl.mintInit
    mintDec := (reloc_bFit rel 4 44).trans (h.spl.mintDec.trans (reloc_bFit rel 0 DexOff.decimals).symm)
    vaultInit := (reloc_bFit rel 5 108).trans h.spl.vaultInit
    destInit := (reloc_bFit rel 3 108).trans h.spl.destInit
    vaultMint := by
      have eq := reloc_kFit rel 5 0
      simp only [UInt64.add_zero] at eq
      rw [eq, h4.1]
      exact h.spl.vaultMint
    destMint := by
      have eq := reloc_kFit rel 3 0
      simp only [UInt64.add_zero] at eq
      rw [eq, h4.1]
      exact h.spl.destMint
    vaultNN := (reloc_zFit rel 5 109).trans h.spl.vaultNN
    destNN := (reloc_zFit rel 3 109).trans h.spl.destNN
    vaultAuth := (reloc_kFit rel 5 32).trans (h.spl.vaultAuth.trans h5.1.symm)
    noDel := by
      rw [reloc_zFit rel 5 72, reloc_kFit rel 5 76, h5.1]
      exact h.spl.noDel
    debit := by
      change amount.toNat ≤ (t.readU64 ((cv 5).dataPtr + 64)).toNat
      rw [reloc_wFit rel 5 64]
      exact h.spl.debit
    credit := by
      change (t.readU64 ((cv 3).dataPtr + 64)).toNat + amount.toNat < 2 ^ 64
      rw [reloc_wFit rel 3 64]
      exact h.spl.credit
    slots := fun v member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact metaOk.caller 5 (by omega)
      · exact metaOk.caller 4 (by omega)
      · exact metaOk.caller 3 (by omega)
    pda := by
      change pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey t (cv 0))
            (t.mem ((cv 0).dataPtr + DexOff.vaultBump))) cs.callerProgramId = _
      have pk := (rel.hdr a.percProg (by simp)).key
      have hBump := reloc_bFit rel 0 DexOff.vaultBump
      simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append, List.getElem_cons_zero] at hBump
      rw [h0.1, h5.1, hBump, fields.2.2.2.1, pk]
      exact h.spl.pda
    offCurve := h5.1 ▸ h.spl.offCurve }

/-- Caller collateral facts relocate through the vault prefix and the resolved CPI image. -/
theorem callee_collateral_of_general {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64}
    (h : GeneralOp7TrailHyps s a mkts amount)
    (frame : MemStackOr s P (Wall a)) (plain : Plain s P) (step : StackStep s P 592)
    (allocated : u.txDataAllocated = P.txDataAllocated)
    (wire : CpiInvokeSpec P u
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = some cs)
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true)
    (bytes : memReadBytes u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).dataPtr
      9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount) :
    let inv :=
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
    CoreCollateralHyps { cs with slot := P.slot } ACC_MEM_LO
      (calleeView u inv 0) (calleeView u inv 1) (calleeView u inv 2) (calleeView u inv 3)
      (calleeView u inv 4) (calleeView u inv 5) (calleeView u inv 6) (calleeView u inv 7)
      (UInt64.ofNat (inv.infos.length - 7)) (calleeIx u inv) (calleeProgram u inv) amount := by
  let inv := (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
  have rel : CalleeReloc h (inv := inv) geom marshal := calleeReloc_of_general h frame step wire geom marshal
  have metaOk := calleeMetaOk_of_general h (inv := inv) wire.metas geom marshal priv rel
  have spl := general_spl_facts h plain allocated geom marshal rel metaOk
  have len := rel.len
  have len' :
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).infos.length =
      7 + mkts.length := rel.len
  have h0 := rel.header 0 (by omega)
  have h1 := rel.header 1 (by omega)
  have h2 := rel.header 2 (by omega)
  simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
    List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  have room : StackRoom { cs with slot := P.slot } 529 ∧
      ({ cs with slot := P.slot } : SvmState).stackSp.toNat % 8 = 0 :=
    ⟨(callee_stack_room marshal).1.mono (by omega), (callee_stack_room marshal).2⟩
  refine {
    spl := spl
    parse := parseStrict7Trail_of_mem_eq geom marshal (by omega) rfl
    pflSpan := by simpa only [rel.sizes.2.1] using rel.bounds 1 (by omega)
    disjDP := reloc_wD rel 0 1 224 (88 + PflOff.size)
    disjPV := reloc_wD rel 1 5 (88 + PflOff.size) 253
    disjPM := reloc_wD rel 1 4 (88 + PflOff.size) 170
    disjPD := reloc_wD rel 1 3 (88 + PflOff.size) 253
    disjPT := reloc_wD rel 1 6 (88 + PflOff.size) 88
    ixLen := by
      change inv.dataLen ≥ 9
      rw [geom.ixLen]
      exact UInt64.le_refl _
    amtLoad := (callee_ix_read geom.ixLen bytes marshal).2
    amtPos := h.positive
    ownerSig := metaOk.ownerSig
    dexWr := (metaOk.wr 0 (by omega) (by simp)).1
    pflWr := (metaOk.wr 1 (by omega) (by simp)).1
    dexOwn := h0.2.1.trans (h.dexOwner.trans rel.programKey.symm)
    dexLen := h0.2.2.trans h.dexLength
    dexMagic := (reloc_zFit rel 0 DexOff.magic).trans h.dexMagic
    pflOwn := h1.2.1.trans (h.portfolioOwner.trans rel.programKey.symm)
    pflLen := h1.2.2.trans h.portfolioLength
    pflMagic := (reloc_zFit rel 1 PflOff.magic).trans h.portfolioMagic
    pflDex := (h0.1.trans h.portfolioDex).trans (reloc_kFit rel 1 PflOff.dex).symm
    pflOwner := (h2.1.trans h.portfolioAuthority).trans (reloc_kFit rel 1 PflOff.owner).symm
    tokND := spl.tokNonDup, mintND := spl.mintNonDup, vaultND := spl.vaultNonDup
    tokId := spl.tokKey, dexMint := spl.dexMint, dexVault := spl.dexVault, destNeVault := spl.destNeVault
    capGe := (reloc_wFit rel 1 PflOff.capital).symm ▸ h.capital
    noOvTot := by
      rw [reloc_wFit rel 1 PflOff.capital, reloc_wFit rel 1 PflOff.totalLockedMm]
      exact h.noOverflow
    imOk := by
      rw [reloc_wFit rel 1 PflOff.capital, reloc_wFit rel 1 PflOff.totalLockedMm, reloc_wFit rel 1 PflOff.totalIm]
      simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
        List.getElem_cons_zero, List.getElem_cons_succ]
      have five := h.five
      unfold FiveImGateWords at five
      omega
    totCapGe := (reloc_wFit rel 0 DexOff.totalCapital).symm ▸ h.totalCapital
    vBalGe := (reloc_wFit rel 0 DexOff.vaultBalance).symm ▸ h.vaultBalance
    room := room.1, align := room.2, baseOk := metaOk.baseOk }

theorem callee_open_of_general {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64}
    (h : GeneralOp7TrailHyps s a mkts amount)
    (frame : MemStackOr s P (Wall a)) (plain : Plain s P) (step : StackStep s P 592)
    (allocated : u.txDataAllocated = P.txDataAllocated)
    (wire : CpiInvokeSpec P u
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = some cs)
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true)
    (bytes : memReadBytes u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).dataPtr
      9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount) :
    OpenOp7CalleeFacts u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      amount { cs with slot := P.slot } := by
  let inv := (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
  have rel : CalleeReloc h (inv := inv) geom marshal := calleeReloc_of_general h frame step wire geom marshal
  have len := rel.len
  have clear (i : Nat) (hi : i < inv.infos.length) (j : Nat) (off : Nat)
      (hj : j < 7 := by decide) (fit : off + 8 ≤ minSlotLen j := by decide) :
      Avoids (calleeView u inv i) 88 (inSpan ((calleeView u inv j).dataPtr + UInt64.ofNat off) 8) := by
    have jL : j < inv.infos.length := by omega
    have fitL := Nat.le_trans fit (reloc_slotSz rel hj)
    have sep : i ≠ j ∨ 0 + 88 ≤ 88 + off ∨ 88 + off + 8 ≤ 0 := by
      by_cases eq : i = j
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl eq
    have dj := reloc_dataAvoids rel i j hi jL 0 88 off 8 (Nat.le_add_right 88 _) (by omega) sep
    simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, show UInt64.ofNat 88 = 88 from rfl,
      show UInt64.ofNat 8 = 8 from rfl] using dj
  refine {
    collateral := callee_collateral_of_general h frame plain step allocated wire geom marshal priv bytes
    parsed := by
      have valid := validSerializedInput_of_mem_eq (s1 := cs) (s2 := { cs with slot := P.slot }) rfl
        (marshalCpiCalleeState_valid_input marshal)
      simpa only [cpiCalleeAccSpecs_length geom.resolve] using valid.parseIxOnly_valid
    opcode := (callee_ix_read geom.ixLen bytes marshal).1
    fresh := callee_fresh_of_general h frame plain step wire geom marshal
    room := (callee_stack_room marshal).1
    five := by
      rw [reloc_wFit rel 1 PflOff.totalIm, reloc_wFit rel 1 PflOff.capital, reloc_wFit rel 1 PflOff.totalLockedMm]
      exact h.five
    headerMem := fun i hi => ⟨(rel.bounds i hi).1, by
      have := (rel.bounds i hi).2
      change (calleeView u inv i).toNat + 88 < 2 ^ 64
      omega⟩
    headerClear := fun i hi x hx writes => by
      rcases writes with cap | total | balance | vault | dest
      · exact (clear i hi 1 PflOff.capital.toNat) x hx cap
      · exact (clear i hi 0 DexOff.totalCapital.toNat) x hx total
      · exact (clear i hi 0 DexOff.vaultBalance.toNat) x hx balance
      · exact (clear i hi 5 64) x hx vault
      · exact (clear i hi 3 64) x hx dest }

private theorem payment_access_of_sizes {s P u : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} (h : GeneralOp7TrailHyps s a mkts amount)
    (wire : CpiInvokeSpec P u
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey P a.percProg))
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true)
    (hPfl : P.readU64 (a.vaultPfl + ABI.accDataLenOffset) = s.readU64 (a.vaultPfl + ABI.accDataLenOffset))
    (hDest : P.readU64 (a.destTok + ABI.accDataLenOffset) = s.readU64 (a.destTok + ABI.accDataLenOffset))
    (hVault : P.readU64 (a.dexVault + ABI.accDataLenOffset) = s.readU64 (a.dexVault + ABI.accDataLenOffset)) :
    TrailPaymentAccess u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) :=
  trail_payment_access_core wire geom priv
    (by
      rw [hPfl, h.portfolioLength]
      exact Nat.le_refl _)
    (by
      have sz : s.readU64 (a.destTok + ABI.accDataLenOffset) = 165 := h.spl.destSz
      rw [hDest, sz]
      decide)
    (by
      have sz : s.readU64 (a.dexVault + ABI.accDataLenOffset) = 165 := h.spl.vaultSz
      rw [hVault, sz]
      decide)

theorem payment_access_of_general {s u : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} (h : GeneralOp7TrailHyps s a mkts amount)
    (wire : CpiInvokeSpec s u
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨s.stackSp - 1208 + 1120, 9⟩
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey s a.percProg))
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true) :
    TrailPaymentAccess u
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) :=
  payment_access_of_sizes h wire geom priv rfl rfl rfl

/-- General caller read facts survive the vault prefix for every nonempty trail up to eight markets. -/
theorem stable_core_op7_of_general {s : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} (h : GeneralOp7TrailHyps s a mkts amount)
    (fallback : VerifyCpiHandler)
    (handler : s.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) :
    StableCoreOp7TrailReadFacts s a mkts amount := by
  intro P frame plain step
  have hdr (v : AccountView) (hv : v ∈ a.percProg :: WViews a mkts) : HdrEq s P v := by
    have hv' : inAccMem v 88 := by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.program
      · exact h.serialized.headers v hv
    exact HdrEq.of_avoids frame hv' (h.headerClear v hv)
  have serial := h.serialized.mem_frame frame (fun v hv => h.headerClear v (List.mem_cons_of_mem _ hv))
  have fields : P.cpiHandler = s.cpiHandler ∧ P.slot = s.slot ∧ P.txDataAllocated = s.txDataAllocated := by
    obtain ⟨m, stk, rfl⟩ := plain
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨fallback, ?_, fields.2.2 ▸ budget, ?_⟩
  · rw [fields.1, fields.2.1, (hdr a.percProg (by simp)).key]
    exact handler
  · intro u allocated wire inv bytes priv
    have order :
        (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries.map
          (·.1) = WViews a mkts := by
      simp [VLTrail, vtLayoutTrail, vtEntriesTrail, vtEntries, trailEntries, WViews, vtViewsTrail,
        List.map_map, Function.comp_def]
    change CpiInvokeSpec P u
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts) at wire
    obtain ⟨raw, marshal, geom, _, _⟩ := trail_transport_of_serialized (k := mkts.length) wire
      (Nat.le_trans step.2 h.room.2) serial order
      (by simp only [WViews, vtViewsTrail, List.length_append, List.length_cons, List.length_nil])
      h.eight rfl h.program
    exact ⟨geom, payment_access_of_sizes h wire geom priv
        (hdr a.vaultPfl (by simp [WViews, vtViewsTrail])).dataLen
        (hdr a.destTok (by simp [WViews, vtViewsTrail])).dataLen
        (hdr a.dexVault (by simp [WViews, vtViewsTrail])).dataLen,
      fun cs hm => callee_open_of_general h frame plain step allocated wire geom hm priv bytes⟩

/-- Exact DEX bucket readback (totalCapital, totalInsurance, totalBuffer) after real linked Core Op 7. -/
theorem dex_buckets_of_general {s P u v : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} {fallback : VerifyCpiHandler} {reserve : Nat}
    (h : GeneralOp7TrailHyps s a mkts amount)
    (handler : s.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (frame : MemStackOr s P (Wall a)) (plain : Plain s P) (step : StackStep s P 592)
    (allocated : u.txDataAllocated = P.txDataAllocated)
    (bytes : memReadBytes u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).dataPtr
      9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount)
    (dexPad : a.dex.dataPtr.toNat + DexOff.size.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (spec : CpiForwardSpec P u v
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts) reserve) :
    v.readU64 (a.dex.dataPtr + DexOff.totalCapital) =
      s.readU64 (a.dex.dataPtr + DexOff.totalCapital) - amount ∧
    v.readU64 (a.dex.dataPtr + DexOff.totalInsurance) =
      s.readU64 (a.dex.dataPtr + DexOff.totalInsurance) ∧
    v.readU64 (a.dex.dataPtr + DexOff.totalBuffer) =
      s.readU64 (a.dex.dataPtr + DexOff.totalBuffer) := by
  obtain ⟨fb, hH, _, hOpen⟩ := stable_core_op7_of_general h fallback handler budget P frame plain step
  obtain ⟨geom, _, hCallee⟩ := hOpen u allocated spec.wire bytes spec.ok.privileges
  obtain ⟨raw, marshal⟩ := geom.marshal_exists
  have facts := hCallee raw marshal
  obtain ⟨t, dispatch, linked, _, _, _, _, _, _⟩ :=
    linked_core_op7_trail_exists_at_slot fb geom marshal facts spec.ok.privileges
  let inv := (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
  let cv := calleeView u inv
  have rel : CalleeReloc h (inv := inv) geom marshal := calleeReloc_of_general h frame step spec.wire geom marshal
  change TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg) at geom
  change marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some raw at marshal
  have len := rel.len
  have len' :
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).infos.length =
      7 + mkts.length := rel.len
  have sizes := rel.sizes
  obtain ⟨t', dispatch', _, cap, _, _, _, cFrame, _⟩ :=
    core_withdraw_open_exists facts.collateral (calleeMarkets u inv) facts.fresh facts.room
  have eqT : t' = t := by
    have route : TypedChainComposition.route IxOp.withdrawCollateral ACC_MEM_LO =
        Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO := by
      unfold TypedChainComposition.route
      repeat (rw [ite_eq_right (by decide)])
      simp only [beq_self_eq_true, ↓reduceIte]
    have len1 : 1 ≤ (calleeIx u inv).len.toNat := by
      change 1 ≤ inv.dataLen.toNat
      rw [geom.ixLen]
      decide
    rw [TypedChainComposition.dispatch_eq_route facts.parsed len1, facts.opcode, route, dispatch'] at dispatch
    exact (SvmStep.ok.inj dispatch).2
  subst t'
  have proposalEq : proposal
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call u =
      commitCpiCalleeWritable u.mem inv t := by
    have hCall := spec.ok.success
    rw [spec.wire.handler, hH] at hCall
    exact (Prod.mk.inj (hCall.symm.trans linked)).2
  have serP := h.serialized.mem_frame frame (fun v hv => h.headerClear v (List.mem_cons_of_mem _ hv))
  have hdrDex := rel.hdr a.dex (by simp [WViews, vtViewsTrail])
  have dexLenP : P.readU64 (a.dex + ABI.accDataLenOffset) = DexOff.size := hdrDex.dataLen.trans h.dexLength
  have dexWritable := trail_writable_of_sel spec.wire.metas geom spec.ok.privileges 0
    (by
      rw [len']
      omega) (Or.inl rfl)
  have initDexWord (off : UInt64) (fit : off.toNat + 8 ≤ DexOff.size.toNat) :
      ({ raw with slot := P.slot } : SvmState).readU64 ((cv 0).dataPtr + off) =
        s.readU64 (a.dex.dataPtr + off) := by
    simpa only [WViews, vtViewsTrail, List.cons_append, List.nil_append, List.getElem_cons_zero] using
      reloc_wFit rel 0 off (by decide) fit
  have bucketKept (off : UInt64) (hOff : off = DexOff.totalInsurance ∨ off = DexOff.totalBuffer) :
      t.readU64 ((cv 0).dataPtr + off) = ({ raw with slot := P.slot } : SvmState).readU64 ((cv 0).dataPtr + off) := by
    have bd0 : inAccMem (cv 0) (88 + DexOff.size.toNat) := by
      simpa only [sizes.1] using rel.bounds 0 (by omega)
    have fitOff : off.toNat + 8 ≤ DexOff.size.toNat := by
      rcases hOff with rfl | rfl
      all_goals decide
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have dp := dataPtr_toNat_of_lt (a := cv 0) (by
      have := bd0.2
      omega)
    have add := u64_add_toNat_noWrap (a := (cv 0).dataPtr) (b := off) (by
      have := bd0.2
      omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have spOff : SpanValid ((cv 0).dataPtr + off) 8 :=
      ⟨by
        have := bd0.1
        omega, by
        have := bd0.2
        omega⟩
    have ptrEq : (cv 0).dataPtr + off = cv 0 + UInt64.ofNat (88 + off.toNat) := by
      change cv 0 + 88 + off = _
      rw [UInt64.add_assoc, show (88 : Ptr) = UInt64.ofNat 88 from rfl, UInt64.ofNat_add, UInt64.ofNat_toNat]
    have clear (j : Nat) (o : UInt64)
        (sep : 0 ≠ j ∨ 88 + off.toNat + 8 ≤ 88 + o.toNat ∨ 88 + o.toNat + 8 ≤ 88 + off.toNat)
        (hj : j < 7 := by decide) (fo : o.toNat + 8 ≤ minSlotLen j := by decide) :
        Avoids ((cv 0).dataPtr + off) 8 (inSpan ((cv j).dataPtr + o) 8) := by
      have jL : j < inv.infos.length := by omega
      have fitL := Nat.le_trans fo (reloc_slotSz rel hj)
      have dj := reloc_dataAvoids rel 0 j (by omega) jL (88 + off.toNat) 8 o.toNat 8
        (by
          rw [sizes.1]
          omega) (by omega) sep
      dsimp only [cv] at ptrEq ⊢
      simpa only [← ptrEq, UInt64.ofNat_toNat, show UInt64.ofNat 8 = 8 from rfl] using dj
    refine CpiBufAuto.readU64_outside_writes cFrame spOff fun x hx writes => ?_
    rcases writes with p | c | b | d | cr
    · exact (clear 1 PflOff.capital (Or.inl (by decide))) x hx p
    · exact (clear 0 DexOff.totalCapital (Or.inr (by
        rcases hOff with rfl | rfl
        all_goals decide))) x hx c
    · exact (clear 0 DexOff.vaultBalance (Or.inr (by
        rcases hOff with rfl | rfl
        all_goals decide))) x hx b
    · exact (clear 5 64 (Or.inl (by decide))) x hx d
    · exact (clear 3 64 (Or.inl (by decide))) x hx cr
  have readback (off : UInt64) (fit : off.toNat + 8 ≤ DexOff.size.toNat) :
      v.readU64 (a.dex.dataPtr + off) = t.readU64 ((cv 0).dataPtr + off) := by
    have committed := geom.committed_word (t := t) marshal 0 (by
      rw [len']
      omega) dexWritable off (sizes.1 ▸ fit)
    have wins : ∀ w ∈ WViews a mkts, AccWindow w := fun w hw =>
      ⟨(serP.headers w hw).1, by
        have := (serP.headers w hw).2
        omega⟩
    obtain ⟨q, found⟩ := resolve_mem (WViews a mkts)
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.infosPtr
      serP.unique (a := a.dex) (by simp [WViews, vtViewsTrail])
    have progWin : AccWindow a.percProg := ⟨h.program.1, by
      have := h.program.2
      omega⟩
    have result := spec.writeback_view_owned_u64 (Nat.le_trans step.2 h.room.2)
      (wins _ (by simp [WViews, vtViewsTrail])) progWin wins
      (i := 0) (w := 1) (sg := 0) (infoPtr := q) (off := off) rfl found (by decide)
      (hdrDex.owner.trans (h.dexOwner.trans (rel.hdr a.percProg (by simp)).key.symm))
      (dexLenP ▸ dexPad) (dexLenP ▸ fit)
    rw [proposalEq] at result
    exact result.trans (by simpa only [WViews, vtViewsTrail, List.cons_append, List.getElem_cons_zero] using committed)
  exact ⟨(readback DexOff.totalCapital (by decide)).trans
      (cap.trans (by rw [initDexWord DexOff.totalCapital (by decide)])),
    (readback DexOff.totalInsurance (by decide)).trans
      ((bucketKept DexOff.totalInsurance (Or.inl rfl)).trans (initDexWord DexOff.totalInsurance (by decide))),
    (readback DexOff.totalBuffer (by decide)).trans
      ((bucketKept DexOff.totalBuffer (Or.inr rfl)).trans (initDexWord DexOff.totalBuffer (by decide)))⟩

open Percolator.PercolatorVault

theorem vault_withdraw_open_lp_dispatch_general {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hOpen : 1 ≤ mkts.length ∧ mkts.length ≤ 8)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (general : 0 < (payoutOfFull a ix s).toNat →
      GeneralOp7TrailHyps s a mkts (payoutOfFull a ix s))
    (fallback : VerifyCpiHandler)
    (handler : s.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧ 1 ≤ mkts.length ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) := by
  exact vault_withdraw_open_lp_of_core_op7 input a mkts ix progId s hOpen safe hdr room align layT nh fh
    h qh BH PH (fun hp => stable_core_op7_of_general (general hp) fallback handler budget) opcode

theorem vault_withdraw_delayed_dispatch_general {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hOpen : 1 ≤ mkts.length ∧ mkts.length ≤ 8)
    (hDelay : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (hPendPos : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (hBurnLe : s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (hMatured : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (general : 0 < (payoutOfFull a ix s).toNat →
      GeneralOp7TrailHyps s a mkts (payoutOfFull a ix s))
    (fallback : VerifyCpiHandler)
    (handler : s.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) ∧
      payoutOfFull a ix s =
        (let live := payoutOf a ix s
         let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
         if live ≤ capLim then live else capLim) ∧
      (s.readU64 (ix.ptr + 1) = s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) →
        payoutOfFull a ix s =
          (let live := payoutOf a ix s
           let exitCap := s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)
           if live ≤ exitCap then live else exitCap) ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) := by
  have _ := hOpen
  exact vault_withdraw_delayed_of_core_op7 input a mkts ix progId s hDelay hPendPos hBurnLe hMatured
    safe hdr room align layT nh fh h BH PH
    (fun hp => stable_core_op7_of_general (general hp) fallback handler budget) opcode

theorem vault_delayed_request_and_dispatch_general {nAccounts : UInt64}
    (inputR inputW : Ptr) (r : ReqAccs) (a : Accs) (mktsR mktsW : List AccountView)
    (ixR ixW : LeanSVM.ByteSlice) (progIdR progIdW : Ptr) (s0 s1' : SvmState)
    (hOpen : 1 ≤ mktsW.length ∧ mktsW.length ≤ 8)
    (hDelay : s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) > 0)
    (hdrR : ReqHdr (11 - 6 + UInt64.ofNat mktsR.length) inputR r ixR progIdR s0)
    (roomR : StackRoom s0 400) (alignR : s0.stackSp.toNat % 8 = 0)
    (layR : ReqLay r ixR mktsR) (rh : ReqHyp r ixR s0)
    (fhR : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mktsR s0.slot 2 s0)
    (hMatured : s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) ≤ s1'.slot)
    (hBurnLeReq : s1'.readU64 (ixW.ptr + 1) ≤ s0.readU64 (ixR.ptr + 1))
    (hSync : ∀ s1, handleRequestWithdrawVault inputR s0 = .ok () s1 → ReqPost r ixR s0 s1 →
      CrossTxAccountSync r a s1 s1')
    (safe : WithdrawSafety a mktsW nAccounts s1')
    (hdrW : HdrN nAccounts inputW a ixW progIdW s1')
    (roomW : StackRoom s1' 2000) (alignW : s1'.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ixW mktsW) (nhW : NavHyp a ixW s1'.slot s1')
    (fhW : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mktsW s1'.slot 0 s1')
    (hB1W : B1HypFull a ixW s1') (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ixW s1').toNat → PayHypsTrail a mktsW s1')
    (general : 0 < (payoutOfFull a ixW s1').toNat →
      GeneralOp7TrailHyps s1' a mktsW (payoutOfFull a ixW s1'))
    (fallback : VerifyCpiHandler)
    (handler : s1'.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey s1' a.percProg) (coreDispatchAtSlot s1'.slot) fallback)
    (budget : s1'.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (opcode : s1'.readU8 ixW.ptr = 3) :
    ∃ s1 v,
      handleRequestWithdrawVault inputR s0 = .ok () s1 ∧
      ReqPost r ixR s0 s1 ∧
      CrossTxAccountSync r a s1 s1' ∧
      PercolatorVault.dispatch inputW s1' = .ok () v ∧
      WithdrawPostFull a ixW s1' v (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s1' (WViews a mktsW) x) ∧
      payoutOfFull a ixW s1' =
        (let reqShares := s0.readU64 (ixR.ptr + 1)
         let capAtReq := UInt64.ofNat (floorMulDiv reqShares.toNat
           (s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.capital) +
             s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.totalLockedMm)).toNat
           (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat)
         let live := payoutOf a ixW s1'
         let capLim := UInt64.ofNat (floorMulDiv (s1'.readU64 (ixW.ptr + 1)).toNat capAtReq.toNat reqShares.toNat)
         if live ≤ capLim then live else capLim) ∧
      (s1'.readU64 (ixW.ptr + 1) = s0.readU64 (ixR.ptr + 1) →
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0 ∧
        v.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
          s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares)) := by
  have _ := hOpen
  exact vault_delayed_request_and_dispatch_of_core_op7 inputR inputW r a mktsR mktsW ixR ixW
    progIdR progIdW s0 s1' hDelay hdrR roomR alignR layR rh fhR hMatured hBurnLeReq hSync safe hdrW
    roomW alignW layT nhW fhW hB1W BH PH
    (fun hp => stable_core_op7_of_general (general hp) fallback handler budget) opcode

#print axioms vault_withdraw_open_lp_dispatch_general
#print axioms vault_withdraw_delayed_dispatch_general
#print axioms vault_delayed_request_and_dispatch_general

#print axioms stable_core_op7_of_general
#print axioms callee_open_of_general
#print axioms callee_collateral_of_general
#print axioms callee_fresh_of_general
#print axioms trail_transport_of_serialized
#print axioms coreDispatchAtSlot_of_sameTx_clock

end Percolator.Verify.TypedVaultOpenTrailGeneral

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultOpenTrailGeneral."
