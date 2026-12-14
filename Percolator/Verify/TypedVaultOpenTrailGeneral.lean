import Percolator.Verify.TypedVaultOpenDelayedDischarge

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

private theorem expected_length (s : SvmState) (p : Ptr) (vs : List AccountView) :
    (expectedCpiInfosList s p vs).length = vs.length := by
  induction vs generalizing p with
  | nil => rfl
  | cons _ _ ih => simp only [expectedCpiInfosList, List.length_cons, ih]

private theorem expected_get (s : SvmState) (p : Ptr) (vs : List AccountView)
    (i : Nat) (hi : i < vs.length) :
    ∃ q, (expectedCpiInfosList s p vs)[i]'(by
      rw [expected_length]
      exact hi) = expectedCpiInfo s q vs[i] := by
  induction vs generalizing p i with
  | nil => simp at hi
  | cons _ _ ih =>
    cases i with
    | zero => exact ⟨p, rfl⟩
    | succ i => exact ih (p + 56) i (by simpa using hi)

private theorem wire_frame {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    MemStackOr s u (fun _ => False) :=
  stackOnly_of_forall fun x hx => wire.above x (Nat.le_trans hi hx)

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
  have abv := wire_frame wire hi
  have infos : (call.inv u).infos = expectedCpiInfosList s call.infosPtr views := wire.infos
  have get (i : Nat) (ht : i < (call.inv u).infos.length) :
      ∃ q, (call.inv u).infos[i] = expectedCpiInfo s q (views[i]'(by omega)) := by
    obtain ⟨q, eq⟩ := expected_get s call.infosPtr views i (by omega)
    exact ⟨q, by simpa only [infos] using eq⟩
  have shape : ∀ i (ht : i < (call.inv u).infos.length),
      InfoSlotShape ((call.inv u).infos[i]'ht) (views[i]'(by omega)) := by
    intro i ht
    obtain ⟨_, sh⟩ := expectedCpiInfosList_shape call.infosPtr views wire.infosEnd
      h.headers h.bounds i (by simpa only [infos] using ht)
    simpa only [infos] using sh
  refine ⟨?_, resolve, unique, by omega, wire.dataLen.trans nine, len, shape, ?_, ?_⟩
  · rw [isProgInv_iff_readPubkey, wire.programPtr]
    exact stackOnly_preserves_readPubkey abv (inAccMem_hdr_key programSpan)
  · intro i j ht jt ne
    refine ⟨?_, ?_⟩
    · obtain ⟨q, eq⟩ := get i ht
      obtain ⟨r, er⟩ := get j jt
      rw [eq, er]
      exact h.disjoint i j (by omega) (by omega) ne
    · have d := expectedCpiInfosList_disjoint_ptrs (s := s) call.infosPtr views wire.infosEnd
      simpa only [infos] using d i j (by simpa only [infos] using ht)
        (by simpa only [infos] using jt) ne
  · intro i ht
    obtain ⟨q, eq⟩ := get i ht
    rw [eq]
    have hMem := List.getElem_mem (by omega : i < views.length)
    have hHdr := stackOnly_preserves_hdr abv (h.headers views[i] hMem)
    refine ⟨?_, h.lengths views[i] hMem⟩
    change s.readU64 (views[i] + ABI.accDataLenOffset) =
      u.readU64 (views[i] + ABI.accLamportsOffset + 8)
    rw [UInt64.add_assoc, show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl]
    exact hHdr.dataLen.symm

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
  have hv : i < views.length := by
    rw [← geom.lengthEq]
    exact ht
  have sh := geom.shape i ht
  have am : inAccMem (views[i]'hv) (88 + ((call.inv u).infos[i]'ht).dataLen.toNat) :=
    ⟨sh.accLo, by have := sh.accNW
                  omega⟩
  have rb := geom.initial_word marshal i ht off fit
  rw [memReadU64_eq_readU64 u] at rb
  exact rb.trans (stackOnly_preserves_readU64 (wire_frame wire hi) (inAccMem_data_field am fit))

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
  refine ⟨raw, marshal, geom, fun i ht off fit =>
    initial_word_from_caller wire hi geom marshal i ht off fit,
    fun t i ht writable off fit => ?_⟩
  rw [(geom.shape i ht).dataEq]
  exact geom.committed_word marshal i ht writable off fit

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
  have specs : cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) := by
    unfold cpiCalleeAccSpecs
    rw [geom.resolve]
    exact cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv inv.infos geom.unique
  have nd : ((cpiCalleeAccSpecs u.mem inv)[i]'(by
      rw [cpiCalleeAccSpecs_length geom.resolve]
      exact hi)).isDup = false := by
    simp only [specs, List.getElem_map]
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
  rw [Leg.read_eq_of_memStackOr (legs j hj) frame (legClear j hj)]
  rcases facts j hj with inactive | flat | ⟨m, hm, ne, key, own, sz, mag, rest⟩
  · exact Or.inl inactive
  · exact Or.inr (Or.inl flat)
  · have market := Market.read_eq_of_memStackOr (markets m hm) frame (marketClear m hm)
    have hdr := HdrEq.of_avoids frame (headers m hm) (headerClear m hm)
    refine Or.inr (Or.inr ⟨m, hm, ?_⟩)
    rw [market, hdr.key, hdr.owner, hdr.dataLen, pid]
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
  have clock : ∃ t, getClockSlotWithErr Err.invalidAccountData
      { callee with slot := caller.slot } = .ok caller.slot t := by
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
  have same : Core.Kernels.getClockSlot = getClockSlotWithErr Err.invalidAccountData := by
    simp only [Core.Kernels.getClockSlot, getClockSlotWithErr, LeanSVM.getClock,
      LeanSVM.loadU64, UInt64.add_zero]
  refine ⟨zero, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  rw [same]
  exact clock

/-- Positional resolution makes every serialized callee slot a full account. -/
theorem callee_specs_of_transport {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (geom : TrailCpiTransport u inv views program) :
    cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) := by
  unfold cpiCalleeAccSpecs
  rw [geom.resolve]
  exact cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv inv.infos geom.unique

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
  have h := (marshalCpiCalleeState_valid_input marshal).slotsValid i (by
    rw [cpiCalleeAccSpecs_length geom.resolve]
    exact hi)
  unfold ValidAccSlot at h
  have spec : ((cpiCalleeAccSpecs u.mem inv)[i]'(by
      rw [cpiCalleeAccSpecs_length geom.resolve]
      exact hi)) = cpiCalleeAccSpec u.mem inv (inv.infos[i]'hi) := by
    simp only [callee_specs_of_transport geom, List.getElem_map]
  rw [spec] at h
  exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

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
  have hv : i < views.length := by
    rw [← geom.lengthEq]
    exact hi
  obtain ⟨q, info⟩ := expected_get s call.infosPtr views i hv
  have eq : (call.inv u).infos[i] = expectedCpiInfo s q views[i] := by
    simpa only [wire.infos] using info
  obtain ⟨_, key, owner, len⟩ := callee_header_of_transport geom marshal i hi
  rw [eq] at key owner len
  have hHdr := stackOnly_preserves_hdr (wire_frame wire stack) (headers views[i] (List.getElem_mem hv))
  refine ⟨key.trans ?_, owner.trans ?_, len⟩
  · change memReadPubkey u.mem (views[i] + ABI.accKeyOffset) = accKey s views[i]
    rw [memReadPubkey_eq_readPubkey u]
    exact hHdr.key
  · change memReadPubkey u.mem (views[i] + ABI.accOwnerOffset) = accOwner s views[i]
    rw [memReadPubkey_eq_readPubkey u]
    exact hHdr.owner

/-- The serialized stride contains the complete original account and its header. -/
theorem callee_stride_of_transport {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program) (i : Nat) (hi : i < inv.infos.length) :
    88 + (inv.infos[i]'hi).dataLen.toNat ≤
      ((cpiCalleeAccSpecs u.mem inv)[i]'(by
        rw [cpiCalleeAccSpecs_length geom.resolve]
        exact hi)).stride.toNat := by
  have spec : ((cpiCalleeAccSpecs u.mem inv)[i]'(by
      rw [cpiCalleeAccSpecs_length geom.resolve]
      exact hi)) = cpiCalleeAccSpec u.mem inv (inv.infos[i]'hi) := by
    simp only [callee_specs_of_transport geom, List.getElem_map]
  rw [spec]
  have fit : (inv.infos[i]'hi).dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    have bound := UInt64.le_iff_toNat_le.mp (geom.originalLength i hi).2
    have maxLen : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    have round : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    omega
  have stride := (accStride_bounds (inv.infos[i]'hi).dataLen fit).1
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
  have hs : i < (cpiCalleeAccSpecs u.mem inv).length := by
    rw [cpiCalleeAccSpecs_length geom.resolve]
    exact hi
  have ptr : (calleeView u inv i).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (cpiCalleeAccSpecs u.mem inv) i :=
    valid.accPtr_toNat (Nat.le_of_lt hs)
  have total := accOffsetNat_add_stride_le_total hs
  have stride := callee_stride_of_transport geom i hi
  have nowrap := valid.noWrap
  have lower : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩

/-- Distinct callee accounts have disjoint full header-and-data windows. -/
theorem callee_disjoint {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (i j : Nat) (hi : i < inv.infos.length) (hj : j < inv.infos.length) (ne : i ≠ j) :
    spansDisjoint (calleeView u inv i) (88 + (inv.infos[i]'hi).dataLen)
      (calleeView u inv j) (88 + (inv.infos[j]'hj).dataLen) := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have valid := marshalCpiCalleeState_valid_input marshal
  have is : i < (cpiCalleeAccSpecs u.mem inv).length := by
    rw [cpiCalleeAccSpecs_length geom.resolve]
    exact hi
  have js : j < (cpiCalleeAccSpecs u.mem inv).length := by
    rw [cpiCalleeAccSpecs_length geom.resolve]
    exact hj
  have disj := valid.slots_disjoint is js ne
  have si := callee_stride_of_transport geom i hi
  have sj := callee_stride_of_transport geom j hj
  have bi := calleeView_inAccMem geom marshal i hi
  have bj := calleeView_inAccMem geom marshal j hj
  have ei : (88 + (inv.infos[i]'hi).dataLen).toNat = 88 + (inv.infos[i]'hi).dataLen.toNat :=
    u64_add_toNat_noWrap (by
      have := bi.2
      change (88 : UInt64).toNat + _ < 2 ^ 64
      rw [h88]
      omega)
  have ej : (88 + (inv.infos[j]'hj).dataLen).toNat = 88 + (inv.infos[j]'hj).dataLen.toNat :=
    u64_add_toNat_noWrap (by
      have := bj.2
      change (88 : UInt64).toNat + _ < 2 ^ 64
      rw [h88]
      omega)
  change spansDisjoint (calleeView u inv i) _ (calleeView u inv j) _ at disj
  unfold spansDisjoint at disj ⊢
  rw [ei, ej]
  rcases disj with left | right
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem bytes_eq_of_offsets {mem₁ mem₂ : UInt64 → UInt8} {p q : Ptr} {n : Nat}
    (h : ∀ i, i < n → mem₁ (p + UInt64.ofNat i) = mem₂ (q + UInt64.ofNat i)) :
    memReadBytes mem₁ p n = memReadBytes mem₂ q n := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    have first := h 0 (by omega)
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at first
    simp only [memReadBytes, first, List.cons.injEq, true_and]
    apply ih
    intro i hi
    have add (r : Ptr) : r + 1 + UInt64.ofNat i = r + UInt64.ofNat (i + 1) := by
      rw [UInt64.ofNat_add, UInt64.add_comm (UInt64.ofNat i), ← UInt64.add_assoc]
      rfl
    rw [add, add]
    exact h (i + 1) (by omega)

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
  simp only [memReadBytes, List.singleton_append, List.cons.injEq] at h1
  have hB0 : cs.mem cIxPtr = op := by
    have h := marshalCpiCalleeState_ix_byte hM (off := 0) (by
      rw [hIx9]
      decide)
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h
    exact h.trans h1.1.symm
  have hHv := marshalCpiCalleeState_valid_input hM
  have hAfter : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem inv) :=
    hHv.accPtr_toNat (Nat.le_refl _)
  have hNoW := hHv.noWrap
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have h9 : (9 : UInt64).toNat = 9 := rfl
  rw [hIx9, h9] at hNoW
  have hCIxNW : cIxPtr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem inv) + 8 := by
    change (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8).toNat = _
    rw [u64_add_toNat_noWrap (by omega), hAfter]
    rfl
  have hCIx1NW : (cIxPtr + 1).toNat = cIxPtr.toNat + 1 := u64_add_toNat_noWrap (by omega)
  refine ⟨hB0, ?_⟩
  rw [← memReadU64_eq_readU64 cs]
  apply u64ToLeBytes_injective
  rw [← memReadBytes_8_eq_u64ToLeBytes, h1.2]
  apply bytes_eq_of_offsets
  intro i hi
  have hD : cIxPtr + 1 + UInt64.ofNat i = cIxPtr + UInt64.ofNat (1 + i) := by
    refine UInt64.toNat_inj.mp ?_
    rw [u64_add_ofNat_toNat_noWrap (by omega), hCIx1NW, u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have hS : inv.dataPtr + UInt64.ofNat (1 + i) = inv.dataPtr + UInt64.ofNat 1 + UInt64.ofNat i := by
    rw [UInt64.ofNat_add, UInt64.add_assoc]
  rw [hD, ← hS]
  exact marshalCpiCalleeState_ix_byte hM (off := 1 + i) (by
    rw [hIx9]
    omega)

/-- The outer Core dispatch parser follows directly from the generic marshaling theorem. -/
theorem parseInput_marshalCpiCalleeState {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw) :
    Input.parseIxOnly ACC_MEM_LO raw =
      .ok (UInt64.ofNat inv.infos.length, calleeView u inv 0, calleeIx u inv, calleeProgram u inv) raw := by
  simpa only [cpiCalleeAccSpecs_length geom.resolve] using
    (marshalCpiCalleeState_valid_input marshal).parseIxOnly_valid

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
  have bounded : inv.infos.length < 2 ^ 64 := by
    have := geom.count
    omega
  have ge : decide (UInt64.ofNat inv.infos.length ≥ 7) = true := by
    apply decide_eq_true
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded]
    exact seven
  have sub : UInt64.ofNat inv.infos.length - 7 = UInt64.ofNat (inv.infos.length - 7) := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded]
      exact seven), UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : inv.infos.length - 7 < 2 ^ 64)]
    rfl
  have first : Input.firstAccount ACC_MEM_LO = calleeView u inv 0 := by
    unfold Input.firstAccount calleeView accPtr
    cases cpiCalleeAccSpecs u.mem inv with
    | nil => rfl
    | cons _ _ => rfl
  have nxt (i : Nat) (hi : i < 7) := valid.nextCursor_at (k := i) (by omega)
  have nd (i : Nat) (hi : i < 7) :
      AccountView.requireNonDup (calleeView u inv i) PErr.aliasedAccounts t = .ok () t :=
    (AccountView.requireNonDup_ok_iff ..).mpr
      ⟨by change t.mem _ = _
          rw [hmem]
          exact (callee_header_of_transport geom marshal i (by omega)).1, rfl⟩
  unfold parseStrict7Trail Input.numAccounts
  refine TypedInsWithdrawExists.bind_step ((rawLoadU64_ok_iff ..).mpr ⟨valid.numAccsEq.symm, rfl⟩) ?_
  rw [len]
  refine TypedInsWithdrawExists.bind_step (TypedInsWithdrawExists.guard ge) ?_
  rw [first]
  refine TypedInsWithdrawExists.bind_step (nxt 0 (by decide))
    (TypedInsWithdrawExists.bind_step (nxt 1 (by decide))
    (TypedInsWithdrawExists.bind_step (nxt 2 (by decide))
    (TypedInsWithdrawExists.bind_step (nxt 3 (by decide))
    (TypedInsWithdrawExists.bind_step (nxt 4 (by decide))
    (TypedInsWithdrawExists.bind_step (nxt 5 (by decide))
    (TypedInsWithdrawExists.bind_step (nxt 6 (by decide)) ?_))))))
  rw [sub]
  have skip := valid.skipAccounts_valid 7 (by omega)
  rw [len] at skip
  refine TypedInsWithdrawExists.bind_step skip
    (TypedInsWithdrawExists.bind_step ((rawLoadU64_ok_iff ..).mpr ⟨valid.ixLenEq.symm, rfl⟩)
    (TypedInsWithdrawExists.bind_step (nd 0 (by decide))
    (TypedInsWithdrawExists.bind_step (nd 1 (by decide))
    (TypedInsWithdrawExists.bind_step (nd 2 (by decide))
    (TypedInsWithdrawExists.bind_step (nd 3 (by decide))
    (TypedInsWithdrawExists.bind_step (nd 4 (by decide))
    (TypedInsWithdrawExists.bind_step (nd 5 (by decide))
    (TypedInsWithdrawExists.bind_step (nd 6 (by decide)) rfl))))))))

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
  have hdr (a : AccountView) (ha : a ∈ views) : HdrEq s t a :=
    HdrEq.of_avoids frame (h.headers a ha) (clear a ha)
  have keys : views.map (accKey t) = views.map (accKey s) :=
    List.map_congr_left fun a ha => (hdr a ha).key
  refine ⟨h.headers, keys ▸ h.unique, fun a ha => ?_, fun a ha => ?_, fun i j hi hj ne => ?_⟩
  · rw [(hdr a ha).dataLen]
    exact h.bounds a ha
  · rw [(hdr a ha).dataLen]
    exact h.lengths a ha
  · rw [(hdr views[i] (List.getElem_mem hi)).dataLen, (hdr views[j] (List.getElem_mem hj)).dataLen]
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
  have hv : i < views.length := by
    rw [← geom.lengthEq]
    exact ht
  have sh := geom.shape i ht
  have dp : (views[i]'hv).dataPtr.toNat = views[i].toNat + 88 :=
    dataPtr_toNat_of_lt (by
      have := sh.accNW
      omega)
  have ptr : (views[i].dataPtr + UInt64.ofNat off).toNat = views[i].toNat + 88 + off := by
    rw [u64_add_ofNat_toNat_noWrap (by
      rw [dp]
      have := sh.accNW
      omega), dp]
  refine (initial_byte_of_serialized geom marshal i ht off fit).trans (wire.above _ ?_)
  rw [ptr]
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
  apply bytes_eq_of_offsets
  intro j hj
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
      (fun m => m.isWritable && memEq32 u.mem (inv.infos[i]'hi).keyPtr m.pubkeyPtr) = true := by
    apply List.any_eq_true.mpr
    refine ⟨_, List.getElem_mem hm, ?_⟩
    simp only [writable, key, memEq32_self, Bool.true_and]
  unfold cpiMetaAllowsWrite
  simp only [caller, Bool.not_true, beq_false_of_ne ml, beq_false_of_ne mp,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, any]

private theorem vtTrail_writable {P u : SvmState} {a : Accs} {mkts : List AccountView}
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
    (i : Nat) (hi : i <
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).infos.length)
    (selected : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5) :
    cpiMetaAllowsWrite u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).infos[i]'hi)
      = true := by
  let inv := (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
  have metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat =
      expectedCpiMetasList (vtEntriesTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts) := wire.metas
  have hm : i < (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length := by
    rw [metas]
    rcases selected with rfl | rfl | rfl | rfl
    all_goals simp [vtEntriesTrail, vtEntries, expectedCpiMetasList]
  have hi' : i < inv.infos.length := hi
  change cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi') = true
  apply meta_write_of_resolved (inv := inv) geom priv i hi' hm
  · simp only [metas]
    rcases selected with rfl | rfl | rfl | rfl
    all_goals rfl
  · have key : (inv.infos[i]'hi').keyPtr =
        (WViews a mkts)[i]'(by
          rw [← geom.lengthEq]
          exact hi') + ABI.accKeyOffset := (geom.shape i hi').keyEq
    simp only [metas, key]
    rcases selected with rfl | rfl | rfl | rfl
    all_goals rfl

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
  vtTrail_writable wire geom priv i hi (Or.inr selected)

private theorem payment_access_of_lens {P u : SvmState} {a : Accs} {mkts : List AccountView}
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
    (hPfl : PflOff.size.toNat ≤ (P.readU64 (a.vaultPfl + ABI.accDataLenOffset)).toNat)
    (hDest : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (P.readU64 (a.destTok + ABI.accDataLenOffset)).toNat)
    (hVault : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (P.readU64 (a.dexVault + ABI.accDataLenOffset)).toNat) :
    TrailPaymentAccess u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) := by
  have seven : 7 ≤
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts).call.inv u).infos.length := by
    rw [geom.lengthEq]
    simp only [WViews, vtViewsTrail, List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨seven, fun i hi hs => vtTrail_writable wire geom priv i hi (Or.inr hs), ?_, ?_, ?_⟩
  all_goals
    simpa only [wire.infos, expectedCpiInfosList, List.getElem_cons_succ, List.getElem_cons_zero,
      expectedCpiInfo, WViews, vtViewsTrail, List.cons_append, List.nil_append]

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
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) := by
  exact payment_access_of_lens wire geom priv geometry.pFit geometry.dFit geometry.vFit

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
  fullNat : ∀ i (hi : i < inv.infos.length),
    (88 + (inv.infos[i]'hi).dataLen).toNat = 88 + (inv.infos[i]'hi).dataLen.toNat
  subDisjoint : ∀ i j (hi : i < inv.infos.length) (hj : j < inv.infos.length)
    (o n p q : Nat),
    o + n ≤ 88 + (inv.infos[i]'hi).dataLen.toNat →
    p + q ≤ 88 + (inv.infos[j]'hj).dataLen.toNat →
    (i ≠ j ∨ o + n ≤ p ∨ p + q ≤ o) →
    spansDisjoint (calleeView u inv i + UInt64.ofNat o) (UInt64.ofNat n)
      (calleeView u inv j + UInt64.ofNat p) (UInt64.ofNat q)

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
  change TrailCpiTransport u inv vs (accKey P a.percProg) at geom
  change marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs at marshal
  have len : inv.infos.length = 7 + mkts.length := by
    rw [geom.lengthEq]
    simp only [vs, vtViewsTrail, List.length_append, List.length_cons, List.length_nil]
  have stack : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans step.2 h.room.2
  have hdr (v : AccountView) (hv : v ∈ a.percProg :: vs) : HdrEq s P v :=
    HdrEq.of_avoids frame (by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.program
      · exact h.serialized.headers v hv) (h.headerClear v hv)
  have mem (i : Nat) (hi : i < inv.infos.length) : vs[i]'(geom.lengthEq ▸ hi) ∈ vs :=
    List.getElem_mem _
  have header (i : Nat) (hi : i < inv.infos.length) :
      accKey t (cv i) = accKey s (vs[i]'(geom.lengthEq ▸ hi)) ∧
      accOwner t (cv i) = accOwner s (vs[i]'(geom.lengthEq ▸ hi)) ∧
      t.readU64 (cv i + ABI.accDataLenOffset) = s.readU64 (vs[i]'(geom.lengthEq ▸ hi) + ABI.accDataLenOffset) := by
    obtain ⟨k, o, sz⟩ := callee_header_from_caller wire geom marshal h.serialized.headers stack i hi
    exact ⟨k.trans (hdr _ (List.mem_cons_of_mem _ (mem i hi))).key,
      o.trans (hdr _ (List.mem_cons_of_mem _ (mem i hi))).owner,
      sz.trans (hdr _ (List.mem_cons_of_mem _ (mem i hi))).dataLen⟩
  have infoLen (i : Nat) (hi : i < inv.infos.length) :
      (inv.infos[i]'hi).dataLen = s.readU64 (vs[i]'(geom.lengthEq ▸ hi) + ABI.accDataLenOffset) := by
    rw [← (callee_header_of_transport geom marshal i hi).2.2.2]
    exact (header i hi).2.2
  have sizes : (inv.infos[0]'(by omega)).dataLen = DexOff.size ∧
      (inv.infos[1]'(by omega)).dataLen = PflOff.size ∧
      (inv.infos[3]'(by omega)).dataLen = 165 ∧
      (inv.infos[4]'(by omega)).dataLen = 82 ∧
      (inv.infos[5]'(by omega)).dataLen = 165 := by
    simp only [infoLen, vs, vtViewsTrail, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ]
    exact ⟨h.dexLength, h.portfolioLength, h.spl.destSz, h.spl.mintSz, h.spl.vaultSz⟩
  have byte (i : Nat) (hi : i < inv.infos.length) (off : Nat)
      (fit : off < (inv.infos[i]'hi).dataLen.toNat) :
      t.mem ((cv i).dataPtr + UInt64.ofNat off) =
        s.mem ((vs[i]'(geom.lengthEq ▸ hi)).dataPtr + UInt64.ofNat off) := by
    have hd := h.serialized.headers _ (mem i hi)
    have bd := h.serialized.bounds _ (mem i hi)
    have dp := dataPtr_toNat_of_lt (a := vs[i]'(geom.lengthEq ▸ hi)) (by
      have := hd.2
      omega)
    have offNat : (UInt64.ofNat off).toNat = off :=
      UInt64.toNat_ofNat_of_lt (Nat.lt_trans fit (UInt64.toNat_lt _))
    have inData := inAccMem_data_field (a := vs[i]'(geom.lengthEq ▸ hi))
      (len := (inv.infos[i]'hi).dataLen.toNat) ⟨hd.1, by
        rw [infoLen i hi]
        omega⟩ (off := UInt64.ofNat off) (w := 1) (by
        rw [offNat]
        omega)
    have av := Avoids.sub (h.dataClear _ (mem i hi)) (off := UInt64.ofNat off) (sz := 1) bd (by
      rw [offNat, ← infoLen i hi]
      exact fit)
    exact (initial_byte_from_caller wire stack geom marshal i hi off fit).trans
      (readU8_outside_writes frame inData av)
  have bounds (i : Nat) (hi : i < inv.infos.length) := calleeView_inAccMem geom marshal i hi
  have fullNat (i : Nat) (hi : i < inv.infos.length) :
      (88 + (inv.infos[i]'hi).dataLen).toNat = 88 + (inv.infos[i]'hi).dataLen.toNat :=
    u64_add_toNat_noWrap (by
      have := (bounds i hi).2
      change 88 + _ < 2 ^ 64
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
        (fit : off ≤ 88 + (inv.infos[k]'hk).dataLen.toNat) :
        (cv k + UInt64.ofNat off).toNat = (cv k).toNat + off :=
      u64_add_ofNat_toNat_noWrap (by
        have := (bounds k hk).2
        dsimp only [cv]
        omega)
    have nn : (UInt64.ofNat n).toNat = n := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have qn : (UInt64.ofNat q).toNat = q := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    unfold spansDisjoint
    rw [addr i hi o (by omega), addr j hj p (by omega), nn, qn]
    by_cases eq : i = j
    · subst j
      rcases sep with ne | left | right
      · exact False.elim (ne rfl)
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · have dj := callee_disjoint geom marshal i j hi hj eq
      unfold spansDisjoint at dj
      rw [fullNat i hi, fullNat j hj] at dj
      dsimp only [cv] at dj ⊢
      rcases dj with left | right
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  exact ⟨len, hdr, header, infoLen, sizes, byte, bounds, fullNat, subDisjoint⟩

private def minSlotLen : Nat → Nat
  | 0 => DexOff.size.toNat
  | 1 => PflOff.size.toNat
  | 3 => 165
  | 4 => 82
  | 5 => 165
  | _ => 0

section CalleeRelocHelpers

variable {s P u cs : SvmState} {a : Accs} {mkts : List AccountView} {amount : UInt64}
  {inv : CpiInvocation} {h : GeneralOp7TrailHyps s a mkts amount}
  {geom : TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg)}
  {marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs}

private theorem CalleeReloc.slotSz (rel : CalleeReloc h geom marshal)
    (i : Nat) (hi : i < 7) :
    minSlotLen i ≤ (inv.infos[i]'(by
      have := rel.len
      have := h.nonempty
      omega)).dataLen.toNat := by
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

private theorem CalleeReloc.bytesFit (rel : CalleeReloc h geom marshal)
    (i : Nat) (hi : i < 7) (off : UInt64) (n : Nat) (f : off.toNat + n ≤ minSlotLen i) :
    memReadBytes ({ cs with slot := P.slot } : SvmState).mem ((calleeView u inv i).dataPtr + off) n =
      memReadBytes s.mem (((WViews a mkts)[i]'(by
        rw [← geom.lengthEq]
        have := rel.len
        omega)).dataPtr + off) n := by
  apply bytes_eq_of_offsets
  intro k hk
  rw [← UInt64.ofNat_toNat (x := off), UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add]
  exact rel.byte i (by
    have := rel.len
    omega) (off.toNat + k) (Nat.lt_of_lt_of_le (by omega) (Nat.le_trans f (rel.slotSz i hi)))

private theorem CalleeReloc.bFit (rel : CalleeReloc h geom marshal) (i : Nat) (hi : i < 7)
    (off : UInt64) (f : off.toNat < minSlotLen i) :
    ({ cs with slot := P.slot } : SvmState).mem ((calleeView u inv i).dataPtr + off) =
      s.mem (((WViews a mkts)[i]'(by
        rw [← geom.lengthEq]
        have := rel.len
        omega)).dataPtr + off) := by
  simpa only [UInt64.ofNat_toNat] using
    rel.byte i (by
      have := rel.len
      omega) off.toNat (Nat.lt_of_lt_of_le f (rel.slotSz i hi))

private theorem CalleeReloc.zFit (rel : CalleeReloc h geom marshal) (i : Nat) (hi : i < 7)
    (off : UInt64) (f : off.toNat + 4 ≤ minSlotLen i) :
    ({ cs with slot := P.slot } : SvmState).readU32 ((calleeView u inv i).dataPtr + off) =
      s.readU32 (((WViews a mkts)[i]'(by
        rw [← geom.lengthEq]
        have := rel.len
        omega)).dataPtr + off) := by
  have eq := rel.bytesFit i hi off 4 f
  rw [memReadBytes_4_eq_u32ToLeBytes, memReadBytes_4_eq_u32ToLeBytes] at eq
  exact u32ToLeBytes_injective eq

private theorem CalleeReloc.wFit (rel : CalleeReloc h geom marshal) (i : Nat) (hi : i < 7)
    (off : UInt64) (f : off.toNat + 8 ≤ minSlotLen i) :
    ({ cs with slot := P.slot } : SvmState).readU64 ((calleeView u inv i).dataPtr + off) =
      s.readU64 (((WViews a mkts)[i]'(by
        rw [← geom.lengthEq]
        have := rel.len
        omega)).dataPtr + off) := by
  have eq := rel.bytesFit i hi off 8 f
  rw [memReadBytes_8_eq_u64ToLeBytes, memReadBytes_8_eq_u64ToLeBytes] at eq
  exact u64ToLeBytes_injective eq

private theorem CalleeReloc.kFit (rel : CalleeReloc h geom marshal) (i : Nat) (hi : i < 7)
    (off : UInt64) (f : off.toNat + 32 ≤ minSlotLen i) :
    readPubkey { cs with slot := P.slot } ((calleeView u inv i).dataPtr + off) =
      readPubkey s (((WViews a mkts)[i]'(by
        rw [← geom.lengthEq]
        have := rel.len
        omega)).dataPtr + off) := by
  have eq := rel.bytesFit i hi off 32 f
  rw [memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes] at eq
  exact pubkeyToBytes_injective eq

private theorem CalleeReloc.windowDisjoint (rel : CalleeReloc h geom marshal)
    (i j : Nat) (hi : i < inv.infos.length) (hj : j < inv.infos.length)
    (n q : UInt64) (fi : n.toNat ≤ 88 + (inv.infos[i]'hi).dataLen.toNat)
    (fj : q.toNat ≤ 88 + (inv.infos[j]'hj).dataLen.toNat) (ne : i ≠ j) :
    spansDisjoint (calleeView u inv i) n (calleeView u inv j) q := by
  simpa only [UInt64.ofNat_toNat, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using
    rel.subDisjoint i j hi hj 0 n.toNat 0 q.toNat (by simpa using fi) (by simpa using fj) (Or.inl ne)

private theorem CalleeReloc.wD (rel : CalleeReloc h geom marshal)
    (i j : Nat) (n q : UInt64) (hi : i < 7) (hj : j < 7) (ne : i ≠ j)
    (fi : n.toNat ≤ 88 + minSlotLen i) (fj : q.toNat ≤ 88 + minSlotLen j) :
    spansDisjoint (calleeView u inv i) n (calleeView u inv j) q :=
  rel.windowDisjoint i j (by
      have := rel.len
      omega) (by
      have := rel.len
      omega) n q
    (Nat.le_trans fi (Nat.add_le_add_left (rel.slotSz i hi) 88))
    (Nat.le_trans fj (Nat.add_le_add_left (rel.slotSz j hj) 88)) ne

private theorem CalleeReloc.calleeSpan (rel : CalleeReloc h geom marshal)
    (i : Nat) (hi : i < inv.infos.length) :
    SpanValid (calleeView u inv i).dataPtr (inv.infos[i]'hi).dataLen := by
  have span := rel.bounds i hi
  have dp := dataPtr_toNat_of_lt (a := calleeView u inv i) (by
    have := span.2
    omega)
  exact ⟨by have := span.1
            omega, by have := span.2
                      omega⟩

private theorem CalleeReloc.programKey (rel : CalleeReloc h geom marshal) :
    readPubkey { cs with slot := P.slot } (calleeProgram u inv) = accKey s a.percProg :=
  (marshalCpiCalleeState_progId (innerCpi := defaultCpiHandler) marshal).trans
    (rel.hdr a.percProg (by simp)).key

private theorem CalleeReloc.dataSubDisjoint (rel : CalleeReloc h geom marshal)
    (i j : Nat) (hi : i < inv.infos.length) (hj : j < inv.infos.length)
    (o n p q : UInt64)
    (fo : o.toNat + n.toNat ≤ (inv.infos[i]'hi).dataLen.toNat)
    (fp : p.toNat + q.toNat ≤ (inv.infos[j]'hj).dataLen.toNat)
    (sep : i ≠ j ∨ o.toNat + n.toNat ≤ p.toNat ∨ p.toNat + q.toNat ≤ o.toNat) :
    spansDisjoint ((calleeView u inv i).dataPtr + o) n ((calleeView u inv j).dataPtr + p) q := by
  have hOf (k : UInt64) : (88 : UInt64) + k = UInt64.ofNat (88 + k.toNat) := by
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
    rfl
  change spansDisjoint (calleeView u inv i + 88 + o) n (calleeView u inv j + 88 + p) q
  rw [UInt64.add_assoc, UInt64.add_assoc, hOf o, hOf p,
    ← UInt64.ofNat_toNat (x := n), ← UInt64.ofNat_toNat (x := q)]
  exact rel.subDisjoint i j hi hj (88 + o.toNat) n.toNat (88 + p.toNat) q.toNat
    (by omega) (by omega) (by
      rcases sep with hne | hl | hr
      · exact Or.inl hne
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega)))

private theorem CalleeReloc.hdrAvoidData (rel : CalleeReloc h geom marshal)
    (i j : Nat) (hi : i < inv.infos.length) (hj : j < 7)
    (off : UInt64) (fit : off.toNat + 8 ≤ minSlotLen j) :
    Avoids (calleeView u inv i) 88 (inSpan ((calleeView u inv j).dataPtr + off) 8) := by
  apply Avoids.span
  have hOf : (88 : UInt64) + off = UInt64.ofNat (88 + off.toNat) := by
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
    rfl
  change spansDisjoint (calleeView u inv i) 88 (calleeView u inv j + 88 + off) 8
  rw [UInt64.add_assoc, hOf]
  have len := rel.len
  have hsz := rel.slotSz j hj
  simpa only [show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 88 = 88 from rfl,
    show UInt64.ofNat 8 = 8 from rfl, UInt64.add_zero] using
    rel.subDisjoint i j hi (by omega) 0 88 (88 + off.toNat) 8 (Nat.le_add_right 88 _) (by omega)
      (by by_cases eq : i = j
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inl eq)

end CalleeRelocHelpers

private theorem relocate_codec {α : Type} (c : TypedStructCodec α) {s t : SvmState} {p q : Ptr}
    (hp : SpanValid p c.size) (hq : SpanValid q c.size)
    (eq : ∀ k, k < c.size.toNat → t.mem (p + UInt64.ofNat k) = s.mem (q + UInt64.ofNat k)) :
    c.read t p = c.read s q := by
  have left := c.readBytes_eq hp (ba := readByteArray s q c.size.toNat) fun k hk => by
    rw [byteArrayRead_readByteArray s q c.size.toNat k hk, eq k hk]
  exact left.symm.trans (c.readBytes_eq hq (ba := readByteArray s q c.size.toNat)
    (byteArrayRead_readByteArray s q c.size.toNat))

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
  have bounded : mkts.length < 2 ^ 64 := by
    have := h.eight
    omega
  have slot : P.slot = s.slot := by
    obtain ⟨m, stk, rfl⟩ := plain
    rfl
  have atMkt (i : Nat) (hi : i < mkts.length) :
      (WViews a mkts)[7 + i]'(by
        simp only [WViews, vtViewsTrail, List.length_append, List.length_cons, List.length_nil]
        omega) = mkts[i] := by
    simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
      Nat.add_comm 7 i, Nat.add_succ, Nat.add_zero, List.getElem_cons_succ]
  have dataSpan (v : AccountView) (hv : v ∈ WViews a mkts) :
      SpanValid v.dataPtr (s.readU64 (v + ABI.accDataLenOffset)) := by
    have hd := h.serialized.headers v hv
    have bd := h.serialized.bounds v hv
    have dp := dataPtr_toNat_of_lt (a := v) (by
      have := hd.2
      omega)
    exact ⟨by have := hd.1
              omega, by omega⟩
  have pflSpan : SpanValid a.vaultPfl.dataPtr PflOff.size := by
    simpa only [h.portfolioLength] using dataSpan a.vaultPfl (by simp [WViews, vtViewsTrail])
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
    apply relocate_codec (svm_codec Leg) (by
      rw [legOff]
      exact cpSpan.subspan (legFit j hj)) (by
      rw [legOff]
      exact pflSpan.subspan (legFit j hj))
    intro k hk
    rw [legOff, legOff, UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add]
    simpa [WViews, vtViewsTrail] using rel.byte 1 (by omega) (144 + j.toNat * 104 + k) (by
      rw [rel.sizes.2.1]
      change 144 + j.toNat * 104 + k < 976
      change k < 104 at hk
      omega)
  have mktLen (i : Nat) (hi : i < mkts.length) :
      (inv.infos[7 + i]'(by omega)).dataLen = Market.size := by
    rw [rel.infoLen, atMkt i hi]
    exact h.marketLengths _ (List.getElem_mem hi)
  have marketRead (i : Nat) (hi : i < mkts.length) :
      Market.read t (calleeView u inv (7 + i)).dataPtr = Market.read s mkts[i].dataPtr := by
    apply relocate_codec (svm_codec Market)
      (by simpa only [mktLen i hi] using rel.calleeSpan (7 + i) (by omega))
      (by have hm := List.getElem_mem hi
          simpa only [h.marketLengths _ hm] using dataSpan mkts[i] (by simp [WViews, vtViewsTrail, hm]))
    intro k hk
    simpa only [atMkt i hi] using rel.byte (7 + i) (by omega) k (by rwa [mktLen i hi])
  have programSpan : inAccMem (calleeProgram u inv) 32 := by
    have valid := marshalCpiCalleeState_valid_input marshal
    have after := valid.accPtr_toNat (Nat.le_refl _)
    change (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem inv) at after
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have nw := valid.noWrap
    have add8 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem inv) + 8 := by
      rw [u64_add_toNat_noWrap (by omega), after, h8]
    have ptr : (calleeProgram u inv).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs u.mem inv) + 8 + inv.dataLen.toNat := by
      change (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) + 8 + inv.dataLen).toNat = _
      rw [u64_add_toNat_noWrap (by omega), add8]
    have lower : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact ⟨by omega, by omega⟩
  have members (m : AccountView) (hm : m ∈ calleeMarkets u inv) :
      ∃ i, ∃ hi : i < mkts.length, m = calleeView u inv (7 + i) := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    have := List.mem_range.mp hi
    exact ⟨i, by omega, rfl⟩
  have chain (n k : Nat) (fit : k + n ≤ inv.infos.length) :
      TrailCursors (calleeView u inv k) ((List.range n).map (fun i => calleeView u inv (k + i))) t := by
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
        refine ⟨rfl, ?_, ?_⟩
        · have run := (marshalCpiCalleeState_valid_input marshal).nextCursor_at (k := k) (by
            rw [cpiCalleeAccSpecs_length geom.resolve]
            omega)
          rw [nextCursor_ok_iff] at run ⊢
          exact ⟨rfl, run.2⟩
        · simpa only [List.range_succ_eq_map, List.map_cons, List.map_map,
            Function.comp_def, Nat.add_zero, Nat.add_succ, Nat.succ_add] using ih (k + 1) (by omega)
  refine ⟨?_, ?_, chain (inv.infos.length - 7) 7 (by omega), ?_, ?_, ?_, programSpan, ?_, ?_, ?_⟩
  · apply UInt64.lt_iff_toNat_lt.mpr
    change 0 < (UInt64.ofNat (inv.infos.length - 7)).toNat
    rw [len, Nat.add_sub_cancel_left, UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded]
    exact h.nonempty
  · change (UInt64.ofNat (inv.infos.length - 7)).toNat = (calleeMarkets u inv).length
    simp only [calleeMarkets, List.length_map, List.length_range, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := members m hm
    exact (rel.bounds (7 + i) (by omega)).mono (by
      have := (rel.bounds (7 + i) (by omega)).2
      omega)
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
    exact congrArg (calleeView u inv) (h.serialized.unique.eq_of_getElem_eq
      (by simp only [List.length_map]
          omega)
      (by simp only [List.length_map]
          omega)
      (by simpa only [List.getElem_map, atMkt i hi, atMkt j hj] using eq))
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

private theorem parseStrict7Trail_with_slot {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (slot : UInt64)
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (seven : 7 ≤ inv.infos.length) :
    parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts { raw with slot := slot } =
      .ok (calleeView u inv 0, calleeView u inv 1, calleeView u inv 2,
        calleeView u inv 3, calleeView u inv 4, calleeView u inv 5,
        calleeView u inv 6, calleeView u inv 7, UInt64.ofNat (inv.infos.length - 7),
        calleeIx u inv, calleeProgram u inv) { raw with slot := slot } :=
  parseStrict7Trail_of_mem_eq geom marshal seven rfl

private theorem meta_sign_of_resolved {u : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (priv : cpiPrivilegesValid u.mem inv = true)
    (i : Nat) (hi : i < inv.infos.length)
    (hm : i < (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).length)
    (signer : ((decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[i]'hm).isSigner = true)
    (key : (inv.infos[i]'hi).keyPtr =
      ((decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[i]'hm).pubkeyPtr) :
    cpiMetaAllowsSign u.mem inv (inv.infos[i]'hi) = true := by
  obtain ⟨_, _, _, nonzero, resolved, res, check⟩ := (cpiMetasResolveOk_eq_true_iff u.mem inv).mp priv
  have same : resolved = inv.infos := Option.some.inj (res.symm.trans geom.resolve)
  subst resolved
  have caller := (check i hm hi).2
  simp only [signer, Bool.not_true, Bool.false_or] at caller
  have ml : inv.metasLen ≠ 0 := fun zero => by
    simp only [zero] at hm
    change i < 0 at hm
    omega
  have mp := nonzero ml
  have any : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).any
      (fun m => m.isSigner && memEq32 u.mem (inv.infos[i]'hi).keyPtr m.pubkeyPtr) = true := by
    apply List.any_eq_true.mpr
    refine ⟨_, List.getElem_mem hm, ?_⟩
    simp only [signer, key, memEq32_self, Bool.true_and]
  unfold cpiMetaAllowsSign
  simp only [beq_false_of_ne ml, beq_false_of_ne mp, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, caller, any, Bool.and_true]

private theorem callee_slotLookup {u cs : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (slot : UInt64)
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some cs)
    (i : Nat) (hi : i < inv.infos.length) :
    let specs := cpiCalleeAccSpecs u.mem inv
    let hiS : i < specs.length := by
      rw [cpiCalleeAccSpecs_length geom.resolve]
      exact hi
    ({ cs with slot := slot } : SvmState).callerSlotPrivileges
        (calleeView u inv i + ABI.accLamportsOffset) =
      some ((specs[i]'hiS).isSigner != 0, (specs[i]'hiS).isWritable != 0) := by
  intro specs hiS
  have nd (j : Nat) (hj : j < inv.infos.length) :
      (specs[j]'(by
        rw [cpiCalleeAccSpecs_length geom.resolve]
        exact hj)).isDup = false := by
    simp only [specs, callee_specs_of_transport geom, List.getElem_map]
    rfl
  have slotTable : cs.callerSlotPrivileges = pinCpiCallerSlots (fun p =>
      ((List.range specs.length).find? fun k => p == calleeView u inv k + ABI.accLamportsOffset).bind fun k =>
        (match specs[k]? with
        | some entry => if entry.isDup then none else some (entry.isSigner != 0, entry.isWritable != 0)
        | none => none)) := by
    unfold marshalCpiCalleeState marshalCpiCalleeStateWith at marshal
    split at marshal
    · cases marshal
      rfl
    · cases marshal
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have ptr (j : Nat) (hj : j < inv.infos.length) :
      (calleeView u inv j + ABI.accLamportsOffset).toNat = (calleeView u inv j).toNat + 72 :=
    h72 ▸ u64_add_toNat_noWrap (by
      have := (calleeView_inAccMem geom marshal j hj).2
      rw [h72]
      omega)
  have nz : calleeView u inv i + ABI.accLamportsOffset ≠ 0 := fun eq => by
    have lo := (calleeView_inAccMem geom marshal i hi).1
    have pos : 0 < STACK_MEM_HI.toNat := by decide
    have eqNat := congrArg UInt64.toNat eq
    rw [ptr i hi] at eqNat
    change (calleeView u inv i).toNat + 72 = 0 at eqNat
    omega
  have neq (j : Nat) (hj : j < inv.infos.length) (ne : j ≠ i) :
      calleeView u inv i + ABI.accLamportsOffset ≠ calleeView u inv j + ABI.accLamportsOffset := fun eq => by
    have eqNat := congrArg UInt64.toNat eq
    rw [ptr i hi, ptr j hj] at eqNat
    have dj := callee_disjoint geom marshal i j hi hj (Ne.symm ne)
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have full (k : Nat) (hk : k < inv.infos.length) :
        (88 + (inv.infos[k]'hk).dataLen).toNat = 88 + (inv.infos[k]'hk).dataLen.toNat :=
      u64_add_toNat_noWrap (by
        have := (calleeView_inAccMem geom marshal k hk).2
        change (88 : UInt64).toNat + _ < 2 ^ 64
        rw [h88]
        omega)
    unfold spansDisjoint at dj
    rw [full i hi, full j hj] at dj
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
          (List.mem_cons.mp member |>.resolve_left (Ne.symm eq))
  change cs.callerSlotPrivileges (calleeView u inv i + ABI.accLamportsOffset) = _
  rw [slotTable]
  unfold pinCpiCallerSlots
  rw [beq_false_of_ne nz]
  dsimp only
  rw [find _ (fun j hj => by
    have := List.mem_range.mp hj
    rw [cpiCalleeAccSpecs_length geom.resolve] at this
    exact this) (List.mem_range.mpr hiS)]
  simp only [Option.bind_some, List.getElem?_eq_getElem hiS, nd i hi, Bool.false_eq_true, ↓reduceIte]

section GeneralCoreHelpers

variable {s P u cs : SvmState} {a : Accs} {mkts : List AccountView} {amount : UInt64}
  {inv : CpiInvocation} {h : GeneralOp7TrailHyps s a mkts amount}
  {geom : TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg)}
  {marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs}

private theorem callee_baseOk_of_general (rel : CalleeReloc h geom marshal)
    (wr0 : ((cpiCalleeAccSpecs u.mem inv)[0]'(by
      rw [cpiCalleeAccSpecs_length geom.resolve, rel.len]
      omega)).isWritable = 1)
    (wr1 : ((cpiCalleeAccSpecs u.mem inv)[1]'(by
      rw [cpiCalleeAccSpecs_length geom.resolve, rel.len]
      omega)).isWritable = 1) :
    CoreBaselineOk { cs with slot := P.slot } (calleeView u inv 0) (calleeView u inv 1) PflOff.size := by
  let t := { cs with slot := P.slot }
  let cv := calleeView u inv
  let specs := cpiCalleeAccSpecs u.mem inv
  have fields := marshalCpiCalleeState_fields marshal
  have base := marshalCpiCalleeStateWith_baseline marshal
  have slen : specs.length = inv.infos.length := cpiCalleeAccSpecs_length geom.resolve
  have nd (i : Nat) (hi : i < inv.infos.length) : (specs[i]'(by omega)).isDup = false := by
    simp only [specs, callee_specs_of_transport geom, List.getElem_map]
    rfl
  have baselineSlots (sl : UInt64 × Bool) (hs : sl ∈ t.cpiBaselineSlots) :
      ∃ i, ∃ hi : i < inv.infos.length, sl = (cv i, (specs[i]'(by omega)).isWritable != 0) := by
    change sl ∈ cs.cpiBaselineSlots at hs
    rw [base.2] at hs
    obtain ⟨⟨specEntry, i⟩, member, eq⟩ := List.mem_filterMap.mp hs
    have hi : i < specs.length := by simpa using (List.mem_zipIdx member).2.1
    have spEq : specEntry = specs[i]'hi := by simpa only [Nat.sub_zero] using (List.mem_zipIdx member).2.2
    have ii : i < inv.infos.length := by omega
    refine ⟨i, ii, ?_⟩
    simpa only [spEq, nd i ii, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] using eq.symm
  have lenRead (i : Nat) (hi : i < inv.infos.length) :
      memReadU64 t.mem (cv i + 80) = (inv.infos[i]'hi).dataLen := by
    rw [memReadU64_eq_readU64 t]
    exact (callee_header_of_transport geom marshal i hi).2.2.2
  intro _
  refine ⟨t.mem, base.1, ?_, ?_⟩
  · change cpiDirectDiffValid cs.mem cs.mem cs.callerProgramId cs.cpiBaselineSlots = true
    rw [fields.2.2.2.1]
    apply cpiDirectDiffValid_refl
    intro sl hs
    obtain ⟨i, hi, rfl⟩ := baselineSlots sl hs
    dsimp only
    rw [lenRead i hi]
    have max := UInt64.le_iff_toNat_le.mp (geom.originalLength i hi).2
    change (inv.infos[i]'hi).dataLen.toNat ≤ 10485760 at max
    change (inv.infos[i]'hi).dataLen.toNat + 10240 < 2 ^ 64
    omega
  · intro sl hs
    obtain ⟨i, hi, rfl⟩ := baselineSlots sl hs
    dsimp only
    have bd := rel.bounds i hi
    rw [lenRead i hi]
    refine ⟨bd.1, by
      have := bd.2
      dsimp only [cv]
      omega, ?_⟩
    by_cases special : i = 0 ∨ i = 1
    · left
      refine ⟨by
        rcases special with rfl | rfl
        · rw [wr0]
          rfl
        · rw [wr1]
          rfl, ?_, ?_⟩
      · rw [memReadBytes_32_eq_pubkeyToBytes]
        change (pubkeyToBytes (accOwner t (cv i)) == cs.callerProgramId) = true
        rw [fields.2.2.2.1, (rel.header i hi).2.1]
        have ownS : accOwner s ((WViews a mkts)[i]'(geom.lengthEq ▸ hi)) = accKey s a.percProg := by
          rcases special with rfl | rfl
          · exact h.dexOwner
          · exact h.portfolioOwner
        rw [ownS.trans (rel.hdr a.percProg (by simp)).key.symm]
        exact beq_self_eq_true _
      · have len := rel.len
        have sizes := rel.sizes
        have avoid (j : Nat) (hj : j = 0 ∨ j = 1) (n : Nat)
            (fit : 176 + n ≤ 88 + (inv.infos[j]'(by omega)).dataLen.toNat) :
            spansDisjoint (cv i + 80) 8 ((cv j).dataPtr + 88) (UInt64.ofNat n) := by
          change spansDisjoint (cv i + 80) 8 (cv j + 88 + 88) (UInt64.ofNat n)
          rw [UInt64.add_assoc]
          exact rel.subDisjoint i j hi (by omega) 80 8 176 n (by omega) fit (by
            by_cases eq : i = j
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inl eq)
        intro x hx writes
        rcases writes with dexWrite | pflWrite
        · exact Avoids.span (avoid 0 (Or.inl rfl) 48 (by
            rw [sizes.1]
            decide)) x hx dexWrite
        · exact Avoids.span (avoid 1 (Or.inr rfl) 320 (by
            rw [sizes.2.1]
            decide)) x hx pflWrite
    · right
      have ne0 : i ≠ 0 := fun eq => special (Or.inl eq)
      have ne1 : i ≠ 1 := fun eq => special (Or.inr eq)
      have len := rel.len
      have sizes := rel.sizes
      exact ⟨rel.windowDisjoint i 0 hi (by omega) _ _ (by
          rw [rel.fullNat]
          exact Nat.le_refl _) (by
          rw [sizes.1]
          decide) ne0,
        rel.windowDisjoint i 1 hi (by omega) _ _ (by
          rw [rel.fullNat]
          exact Nat.le_refl _) (by
          rw [sizes.2.1]
          decide) ne1⟩

private theorem callee_spl_of_general (rel : CalleeReloc h geom marshal) (plain : Plain s P)
    (allocated : inv.txDataAllocated = P.txDataAllocated)
    (caller : ∀ i, i < inv.infos.length → CallerAccount { cs with slot := P.slot } (calleeView u inv i))
    (callerWr35 : ∀ i, i = 3 ∨ i = 5 →
      SplTokenSpecs.accCallerWritable { cs with slot := P.slot } (calleeView u inv i) = true) :
    CoreSplFacts { cs with slot := P.slot } (calleeView u inv 0) (calleeView u inv 6)
      (calleeView u inv 5) (calleeView u inv 4) (calleeView u inv 3) amount := by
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
  refine {
    handler := fields.2.2.2.2.2
    budget := by
      change cs.txDataAllocated ≤ MAX_TX_DATA_ALLOC
      rw [fields.2.2.2.2.1, allocated]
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
    dexSpan := (rel.bounds 0 (by omega)).mono (by
      rw [sizes.1]
      decide)
    tokSpan := (rel.bounds 6 (by omega)).mono (by
      have := (rel.bounds 6 (by omega)).2
      omega)
    vaultSpan := by simpa [sizes.2.2.2.2] using rel.bounds 5 (by omega)
    mintSpan := by simpa [sizes.2.2.2.1] using rel.bounds 4 (by omega)
    destSpan := by simpa [sizes.2.2.1] using rel.bounds 3 (by omega)
    disjDV := rel.wD 0 5 224 253 (by decide) (by decide) (by decide) (by decide) (by decide)
    disjDM := rel.wD 0 4 224 170 (by decide) (by decide) (by decide) (by decide) (by decide)
    disjDD := rel.wD 0 3 224 253 (by decide) (by decide) (by decide) (by decide) (by decide)
    disjDT := rel.wD 0 6 224 88 (by decide) (by decide) (by decide) (by decide) (by decide)
    disjVD := rel.wD 5 3 253 253 (by decide) (by decide) (by decide) (by decide) (by decide)
    disjVM := rel.wD 5 4 253 170 (by decide) (by decide) (by decide) (by decide) (by decide)
    disjDMt := rel.wD 3 4 253 170 (by decide) (by decide) (by decide) (by decide) (by decide)
    disjBal := rel.dataSubDisjoint 5 3 (by omega) (by omega) 64 8 64 8
      (by
        rw [sizes.2.2.2.2]
        decide) (by
        rw [sizes.2.2.1]
        decide) (Or.inl (by decide))
    tokNonDup := (callee_header_of_transport geom marshal 6 (by omega)).1
    mintNonDup := (callee_header_of_transport geom marshal 4 (by omega)).1
    vaultNonDup := (callee_header_of_transport geom marshal 5 (by omega)).1
    tokKey := h6.1.trans h.spl.tokKey
    dexMint := (h4.1.trans h.spl.dexMint).trans (rel.kFit 0 (by decide) DexOff.quoteMint (by decide)).symm
    dexVault := (h5.1.trans h.spl.dexVault).trans (rel.kFit 0 (by decide) DexOff.vaultPda (by decide)).symm
    destNeVault := fun eq => h.spl.destNeVault (h3.1.symm.trans (eq.trans h5.1))
    mintNeDest := fun eq => h.spl.mintNeDest (h4.1.symm.trans (eq.trans h3.1))
    vaultNeMint := fun eq => h.spl.vaultNeMint (h5.1.symm.trans (eq.trans h4.1))
    vaultOwn := h5.2.1.trans h.spl.vaultOwn
    mintOwn := h4.2.1.trans h.spl.mintOwn
    destOwn := h3.2.1.trans h.spl.destOwn
    vaultSz := h5.2.2.trans h.spl.vaultSz
    mintSz := h4.2.2.trans h.spl.mintSz
    destSz := h3.2.2.trans h.spl.destSz
    vaultWritable := callerWr35 5 (Or.inr rfl)
    destWritable := callerWr35 3 (Or.inl rfl)
    mintInit := (rel.bFit 4 (by decide) 45 (by decide)).trans h.spl.mintInit
    mintDec := (rel.bFit 4 (by decide) 44 (by decide)).trans
      (h.spl.mintDec.trans (rel.bFit 0 (by decide) DexOff.decimals (by decide)).symm)
    vaultInit := (rel.bFit 5 (by decide) 108 (by decide)).trans h.spl.vaultInit
    destInit := (rel.bFit 3 (by decide) 108 (by decide)).trans h.spl.destInit
    vaultMint := by
      have eq := rel.kFit 5 (by decide) 0 (by decide)
      simp only [UInt64.add_zero] at eq
      rw [eq, h4.1]
      exact h.spl.vaultMint
    destMint := by
      have eq := rel.kFit 3 (by decide) 0 (by decide)
      simp only [UInt64.add_zero] at eq
      rw [eq, h4.1]
      exact h.spl.destMint
    vaultNN := (rel.zFit 5 (by decide) 109 (by decide)).trans h.spl.vaultNN
    destNN := (rel.zFit 3 (by decide) 109 (by decide)).trans h.spl.destNN
    vaultAuth := (rel.kFit 5 (by decide) 32 (by decide)).trans (h.spl.vaultAuth.trans h5.1.symm)
    noDel := by
      rw [rel.zFit 5 (by decide) 72 (by decide), rel.kFit 5 (by decide) 76 (by decide), h5.1]
      exact h.spl.noDel
    debit := by
      change amount.toNat ≤ (t.readU64 ((cv 5).dataPtr + 64)).toNat
      rw [rel.wFit 5 (by decide) 64 (by decide)]
      exact h.spl.debit
    credit := by
      change (t.readU64 ((cv 3).dataPtr + 64)).toNat + amount.toNat < 2 ^ 64
      rw [rel.wFit 3 (by decide) 64 (by decide)]
      exact h.spl.credit
    slots := fun v member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact caller 5 (by omega)
      · exact caller 4 (by omega)
      · exact caller 3 (by omega)
    pda := by
      change pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey t (cv 0))
        (t.mem ((cv 0).dataPtr + DexOff.vaultBump))) cs.callerProgramId = _
      have pk := (rel.hdr a.percProg (by simp)).key
      have hBump := rel.bFit 0 (by decide) DexOff.vaultBump (by decide)
      simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append, List.getElem_cons_zero] at hBump
      rw [h0.1, h5.1, hBump, fields.2.2.2.1, pk]
      exact h.spl.pda
    offCurve := h5.1 ▸ h.spl.offCurve }

end GeneralCoreHelpers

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
  let t := { cs with slot := P.slot }
  let cv := calleeView u inv
  let specs := cpiCalleeAccSpecs u.mem inv
  have rel : CalleeReloc h (inv := inv) geom marshal := calleeReloc_of_general h frame step wire geom marshal
  change TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg) at geom
  change marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs at marshal
  change cpiPrivilegesValid u.mem inv = true at priv
  change memReadBytes u.mem inv.dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount at bytes
  have len := rel.len
  have sizes := rel.sizes
  have slen : specs.length = inv.infos.length := cpiCalleeAccSpecs_length geom.resolve
  have valid := marshalCpiCalleeState_valid_input marshal
  have spec (i : Nat) (hi : i < inv.infos.length) :
      specs[i]'(by omega) = cpiCalleeAccSpec u.mem inv (inv.infos[i]'hi) := by
    simp only [specs, callee_specs_of_transport geom, List.getElem_map]
  have nd (i : Nat) (hi : i < inv.infos.length) : (specs[i]'(by omega)).isDup = false := by
    rw [spec i hi]
    rfl
  have metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat =
      expectedCpiMetasList (vtEntriesTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts) := wire.metas
  have signer : cpiMetaAllowsSign u.mem inv (inv.infos[2]'(by omega)) = true :=
    meta_sign_of_resolved geom priv 2 (by omega) (by
      rw [metas]
      simp [vtEntriesTrail, vtEntries, expectedCpiMetasList]) (by
      simp only [metas]
      rfl) (by
      simp only [(geom.shape 2 (by omega)).keyEq, metas]
      rfl)
  have wr (i : Nat) (sel : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5) :
      t.mem (cv i + ABI.accIsWritableOffset) ≠ 0 ∧ (specs[i]'(by omega)).isWritable = 1 := by
    have sv := valid.slotsValid i (by omega : i < specs.length)
    unfold ValidAccSlot at sv
    rw [nd i (by omega)] at sv
    have hw : cpiMetaAllowsWrite u.mem inv (inv.infos[i]'(by omega)) = true :=
      vtTrail_writable wire geom priv i (by
        change i < inv.infos.length
        omega) sel
    have sw : (specs[i]'(by omega)).isWritable = 1 := by
      rw [spec i (by omega)]
      simp only [cpiCalleeAccSpec, hw, ↓reduceIte]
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
  have caller (i : Nat) (hi : i < inv.infos.length) : CallerAccount t (cv i) := by
    have loc := valid.accPtr_toNat (k := i) (by
      change i ≤ specs.length
      omega)
    change (cv i).toNat = _ at loc
    refine ⟨by omega, by
      have := (rel.bounds i hi).2
      dsimp only [cv]
      omega, ?_⟩
    rw [callee_slotLookup P.slot geom marshal i hi]
    simp only [Option.isSome_some, Bool.or_true]
  have callerWr35 (i : Nat) (sel : i = 3 ∨ i = 5) :
      SplTokenSpecs.accCallerWritable t (cv i) = true := by
    have hi : i < inv.infos.length := by
      rcases sel with rfl | rfl
      · omega
      · omega
    unfold SplTokenSpecs.accCallerWritable
    rw [callee_slotLookup P.slot geom marshal i hi,
      (wr i (sel.elim (fun hs => hs ▸ Or.inr (Or.inr (Or.inl rfl)))
        (fun hs => hs ▸ Or.inr (Or.inr (Or.inr rfl))))).2]
    rfl
  have spl := callee_spl_of_general rel plain allocated caller callerWr35
  have baseOk := callee_baseOk_of_general rel (wr 0 (Or.inl rfl)).2 (wr 1 (Or.inr (Or.inl rfl))).2
  have room : StackRoom t 529 ∧ t.stackSp.toNat % 8 = 0 :=
    ⟨(callee_stack_room marshal).1.mono (by omega), (callee_stack_room marshal).2⟩
  have h0 := rel.header 0 (by omega)
  have h1 := rel.header 1 (by omega)
  have h2 := rel.header 2 (by omega)
  simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
    List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  refine {
    spl := spl
    parse := parseStrict7Trail_with_slot P.slot geom marshal (by
      change 7 ≤ inv.infos.length
      omega)
    pflSpan := by simpa only [sizes.2.1] using rel.bounds 1 (by omega)
    disjDP := rel.wD 0 1 224 (88 + PflOff.size) (by decide) (by decide) (by decide) (by decide) (by decide)
    disjPV := rel.wD 1 5 (88 + PflOff.size) 253 (by decide) (by decide) (by decide) (by decide) (by decide)
    disjPM := rel.wD 1 4 (88 + PflOff.size) 170 (by decide) (by decide) (by decide) (by decide) (by decide)
    disjPD := rel.wD 1 3 (88 + PflOff.size) 253 (by decide) (by decide) (by decide) (by decide) (by decide)
    disjPT := rel.wD 1 6 (88 + PflOff.size) 88 (by decide) (by decide) (by decide) (by decide) (by decide)
    ixLen := by
      change inv.dataLen ≥ 9
      rw [geom.ixLen]
      exact UInt64.le_refl _
    amtLoad := (callee_ix_read geom.ixLen bytes marshal).2
    amtPos := h.positive
    ownerSig := ownerSig
    dexWr := (wr 0 (by simp)).1
    pflWr := (wr 1 (by simp)).1
    dexOwn := h0.2.1.trans (h.dexOwner.trans rel.programKey.symm)
    dexLen := h0.2.2.trans h.dexLength
    dexMagic := (rel.zFit 0 (by decide) DexOff.magic (by decide)).trans h.dexMagic
    pflOwn := h1.2.1.trans (h.portfolioOwner.trans rel.programKey.symm)
    pflLen := h1.2.2.trans h.portfolioLength
    pflMagic := (rel.zFit 1 (by decide) PflOff.magic (by decide)).trans h.portfolioMagic
    pflDex := (h0.1.trans h.portfolioDex).trans (rel.kFit 1 (by decide) PflOff.dex (by decide)).symm
    pflOwner := (h2.1.trans h.portfolioAuthority).trans (rel.kFit 1 (by decide) PflOff.owner (by decide)).symm
    tokND := spl.tokNonDup
    mintND := spl.mintNonDup
    vaultND := spl.vaultNonDup
    tokId := spl.tokKey
    dexMint := spl.dexMint
    dexVault := spl.dexVault
    destNeVault := spl.destNeVault
    capGe := (rel.wFit 1 (by decide) PflOff.capital (by decide)).symm ▸ h.capital
    noOvTot := by
      rw [rel.wFit 1 (by decide) PflOff.capital (by decide),
        rel.wFit 1 (by decide) PflOff.totalLockedMm (by decide)]
      exact h.noOverflow
    imOk := by
      rw [rel.wFit 1 (by decide) PflOff.capital (by decide),
        rel.wFit 1 (by decide) PflOff.totalLockedMm (by decide),
        rel.wFit 1 (by decide) PflOff.totalIm (by decide)]
      simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
        List.getElem_cons_zero, List.getElem_cons_succ]
      have five := h.five
      unfold FiveImGateWords at five
      omega
    totCapGe := (rel.wFit 0 (by decide) DexOff.totalCapital (by decide)).symm ▸ h.totalCapital
    vBalGe := (rel.wFit 0 (by decide) DexOff.vaultBalance (by decide)).symm ▸ h.vaultBalance
    room := room.1
    align := room.2
    baseOk := baseOk }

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
  change TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg) at geom
  change marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs at marshal
  change OpenOp7CalleeFacts u inv amount { cs with slot := P.slot }
  have len := rel.len
  have sizes := rel.sizes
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
      rw [rel.wFit 1 (by decide) PflOff.totalIm (by decide),
        rel.wFit 1 (by decide) PflOff.capital (by decide),
        rel.wFit 1 (by decide) PflOff.totalLockedMm (by decide)]
      simpa only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
        List.getElem_cons_zero, List.getElem_cons_succ] using h.five
    headerMem := fun i hi => (rel.bounds i hi).mono (by
      have := (rel.bounds i hi).2
      omega)
    headerClear := fun i hi x hx writes => by
      rcases writes with cap | total | balance | vault | dest
      · exact rel.hdrAvoidData i 1 hi (by decide) PflOff.capital (by decide) x hx cap
      · exact rel.hdrAvoidData i 0 hi (by decide) DexOff.totalCapital (by decide) x hx total
      · exact rel.hdrAvoidData i 0 hi (by decide) DexOff.vaultBalance (by decide) x hx balance
      · exact rel.hdrAvoidData i 5 hi (by decide) 64 (by decide) x hx vault
      · exact rel.hdrAvoidData i 3 hi (by decide) 64 (by decide) x hx dest }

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
  payment_access_of_lens wire geom priv
    (by rw [h.portfolioLength]
        exact Nat.le_refl _)
    (by have hd := h.spl.destSz
        change s.readU64 (a.destTok + ABI.accDataLenOffset) = 165 at hd
        rw [hd]
        decide)
    (by have hv := h.spl.vaultSz
        change s.readU64 (a.dexVault + ABI.accDataLenOffset) = 165 at hv
        rw [hv]
        decide)

/-- General caller read facts survive the vault prefix for every nonempty trail up to eight markets. -/
theorem stable_core_op7_of_general {s : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} (h : GeneralOp7TrailHyps s a mkts amount)
    (fallback : VerifyCpiHandler)
    (handler : s.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) :
    StableCoreOp7TrailReadFacts s a mkts amount := by
  intro P frame plain step
  have hdr (v : AccountView) (hv : v ∈ a.percProg :: WViews a mkts) : HdrEq s P v :=
    HdrEq.of_avoids frame (by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.program
      · exact h.serialized.headers v hv) (h.headerClear v hv)
  have key := (hdr a.percProg (by simp)).key
  have serial := h.serialized.mem_frame frame
    (fun v hv => h.headerClear v (List.mem_cons_of_mem _ hv))
  have fields : P.cpiHandler = s.cpiHandler ∧ P.slot = s.slot ∧
      P.txDataAllocated = s.txDataAllocated := by
    obtain ⟨m, stk, rfl⟩ := plain
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨fallback, ?_, fields.2.2 ▸ budget, ?_⟩
  · rw [fields.1, fields.2.1, key]
    exact handler
  · intro u allocated wire
    dsimp only
    intro bytes priv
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
    exact ⟨geom, payment_access_of_lens wire geom priv
        (by rw [(hdr a.vaultPfl (by simp [WViews, vtViewsTrail])).dataLen, h.portfolioLength]
            exact Nat.le_refl _)
        (by have hd := h.spl.destSz
            change s.readU64 (a.destTok + ABI.accDataLenOffset) = 165 at hd
            rw [(hdr a.destTok (by simp [WViews, vtViewsTrail])).dataLen, hd]
            decide)
        (by have hv := h.spl.vaultSz
            change s.readU64 (a.dexVault + ABI.accDataLenOffset) = 165 at hv
            rw [(hdr a.dexVault (by simp [WViews, vtViewsTrail])).dataLen, hv]
            decide),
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
  have serP : SerializedTrail P (WViews a mkts) :=
    h.serialized.mem_frame frame (fun v hv => h.headerClear v (List.mem_cons_of_mem _ hv))
  have hdrDex : HdrEq s P a.dex := rel.hdr a.dex (by simp [WViews, vtViewsTrail])
  have dexLenP : P.readU64 (a.dex + ABI.accDataLenOffset) = DexOff.size := hdrDex.dataLen.trans h.dexLength
  have dexWritable : cpiMetaAllowsWrite u.mem inv (inv.infos[0]'(by omega)) = true :=
    vtTrail_writable spec.wire geom spec.ok.privileges 0 (by
      change 0 < inv.infos.length
      omega) (Or.inl rfl)
  have initDexWord (off : UInt64) (fit : off.toNat + 8 ≤ DexOff.size.toNat) :
      ({ raw with slot := P.slot } : SvmState).readU64 ((cv 0).dataPtr + off) =
        s.readU64 (a.dex.dataPtr + off) := by
    simpa only [WViews, vtViewsTrail, List.cons_append, List.nil_append, List.getElem_cons_zero] using
      rel.wFit 0 (by decide) off fit
  have bucketKept (off : UInt64) (hOff : off = DexOff.totalInsurance ∨ off = DexOff.totalBuffer) :
      t.readU64 ((cv 0).dataPtr + off) = ({ raw with slot := P.slot } : SvmState).readU64 ((cv 0).dataPtr + off) := by
    have bd0 : inAccMem (cv 0) (88 + DexOff.size.toNat) := by
      simpa only [sizes.1] using rel.bounds 0 (by omega)
    have fitOff : off.toNat + 8 ≤ DexOff.size.toNat := by
      rcases hOff with rfl | rfl
      all_goals decide
    refine CpiBufAuto.readU64_outside_writes cFrame (inAccMem_data_field bd0 fitOff) fun x hx writes => ?_
    have dj (j : Nat) (hj : j < 7) (p : UInt64) (fp : p.toNat + 8 ≤ minSlotLen j)
        (sep : 0 ≠ j ∨ off.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ off.toNat)
        (hp : inSpan ((cv j).dataPtr + p) 8 x) : False :=
      not_inSpan_of_spansDisjoint (rel.dataSubDisjoint 0 j (by omega) (by omega) off 8 p 8
        (by rw [sizes.1]
            exact fitOff)
        (Nat.le_trans fp (rel.slotSz j hj)) sep) hp hx
    rcases writes with p | c | b | d | cr
    · exact dj 1 (by decide) PflOff.capital (by decide) (Or.inl (by decide)) p
    · exact dj 0 (by decide) DexOff.totalCapital (by decide)
        (Or.inr (by
          rcases hOff with rfl | rfl
          all_goals decide)) c
    · exact dj 0 (by decide) DexOff.vaultBalance (by decide)
        (Or.inr (by
          rcases hOff with rfl | rfl
          all_goals decide)) b
    · exact dj 5 (by decide) 64 (by decide) (Or.inl (by decide)) d
    · exact dj 3 (by decide) 64 (by decide) (Or.inl (by decide)) cr
  have readback (off : UInt64) (fit : off.toNat + 8 ≤ DexOff.size.toNat) :
      v.readU64 (a.dex.dataPtr + off) = t.readU64 ((cv 0).dataPtr + off) := by
    have committed := geom.committed_word (t := t) marshal 0 (by omega) dexWritable off (by
      rw [sizes.1]
      exact fit)
    have wins : ∀ w ∈ WViews a mkts, AccWindow w := fun w hw =>
      ⟨(serP.headers w hw).1, by
        have := (serP.headers w hw).2
        omega⟩
    obtain ⟨q, found⟩ := resolve_mem (WViews a mkts)
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.infosPtr
      serP.unique (a := a.dex) (by simp [WViews, vtViewsTrail])
    have result := spec.writeback_view_owned_u64 (Nat.le_trans step.2 h.room.2)
      (wins _ (by simp [WViews, vtViewsTrail]))
      ⟨h.program.1, by
        have := h.program.2
        omega⟩ wins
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
