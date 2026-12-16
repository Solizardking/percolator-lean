import Percolator.Verify.AbstractVaultOpenPay
import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.DispatchFrameTactic
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.Hygiene
import Percolator.Verify.AbstractCoreCpiCommit
/-! # General Trailing-Account Serialization & Clock Refinement (Issues #114, #115, #120, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenTrailGeom
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.DispatchFrameTactic
open LeanSVM.Verify.StructFrameAuto Percolator Percolator.TypedAccounts Percolator.Verify.AbstractCoreCpiDischarge
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultOpenFresh Percolator.Verify.AbstractVaultOpenCore
open Percolator.Verify.AbstractVaultOpenTrailBase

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

theorem wire_stackOnly {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) : MemStackOr s u (fun _ => False) :=
  fun x hx => wire.above x (Nat.le_trans hi (Nat.not_lt.mp fun hlt => hx (Or.inl hlt)))

theorem add_ptr_nat (p off : Ptr) (j : Nat) :
    p + off + UInt64.ofNat j = p + UInt64.ofNat (off.toNat + j) := by
  rw [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]

theorem add1_u64 (p : Ptr) (i : Nat) :
    p + 1 + UInt64.ofNat i = p + UInt64.ofNat (i + 1) := by
  rw [UInt64.ofNat_add, UInt64.add_comm (UInt64.ofNat i), ← UInt64.add_assoc]
  rfl

theorem expected_get (s : SvmState) (p : Ptr) (vs : List AccountView) (i : Nat) (hi : i < vs.length) :
    ∃ q, (expectedCpiInfosList s p vs)[i]'(by
      rw [LeanSVM.Verify.CpiCommitAuto.expectedCpiInfosList_length]
      exact hi) = expectedCpiInfo s q vs[i] := by
  induction vs generalizing p i with
  | nil => simp at hi
  | cons a vs ih =>
    cases i with
    | zero => exact ⟨p, rfl⟩
    | succ i => exact ih (p + 56) i (by simpa using hi)

theorem bytes_eq_of_offsets {mem₁ mem₂ : UInt64 → UInt8} {p q : Ptr} {n : Nat}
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
    {views : List AccountView} (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : SerializedTrail s views)
    (order : entries.map (·.1) = views) (count : views.length ≤ 15) (nine : ix.len = 9)
    (programSpan : inAccMem program 88) :
    TrailCpiTransport u (call.inv u) views (accKey s program) := by
  obtain ⟨resolve, _, unique, len⟩ := trail_resolve_positional wire hi
    (fun a ha => AccWindow.of_inAccMem88 (h.headers a ha)) order h.unique
  have sub : ∀ i j (hi : i < views.length) (hj : j < views.length), i ≠ j →
      ((views[i].toNat + 88 + (s.readU64 (views[i] + ABI.accDataLenOffset)).toNat ≤ views[j].toNat ∨
        views[j].toNat + 88 + (s.readU64 (views[j] + ABI.accDataLenOffset)).toNat ≤ views[i].toNat)) := h.disjoint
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
  · obtain ⟨q, eq⟩ := get i ht
    obtain ⟨r, er⟩ := get j jt
    refine ⟨eq ▸ er ▸ sub i j (by omega) (by omega) ne, ?_⟩
    have d := expectedCpiInfosList_disjoint_ptrs (s := s) call.infosPtr views wire.infosEnd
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
    {views : List AccountView} (wire : CpiInvokeSpec s u call program ix entries views)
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
    dataPtr_toNat_of_lt (by
      have := sh.accNW
      omega)
  have field : (views[i].dataPtr + off).toNat = views[i].toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by
      have := sh.accNW
      omega), dp]
  have rb := geom.initial_word marshal i ht off fit
  rw [memReadU64_eq_readU64 u] at rb
  exact rb.trans (stackOnly_preserves_readU64 (wire_stackOnly wire hi)
    ⟨by have := sh.accLo
        omega, by
      have := sh.accNW
      omega⟩)

/-- Marshaling and exact word transport for every `0 ≤ k ≤ 8`, including the flat count. -/
theorem trail_transport_of_serialized {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} {k : Nat} (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : SerializedTrail s views)
    (order : entries.map (·.1) = views) (count : views.length = 7 + k)
    (eight : k ≤ 8) (nine : ix.len = 9) (programSpan : inAccMem program 88) :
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
    cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) :=
  geom.specs

/-- Every byte of every trailing account is transported, including typed market and leg data. -/
theorem initial_byte_of_serialized {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (i : Nat) (hi : i < inv.infos.length) (off : Nat) (fit : off < (inv.infos[i]'hi).dataLen.toNat) :
    raw.mem ((calleeView u inv i).dataPtr + UInt64.ofNat off) =
      u.mem ((views[i]'(geom.lengthEq ▸ hi)).dataPtr + UInt64.ofNat off) := by
  have nd : ((cpiCalleeAccSpecs u.mem inv)[i]'(cpiCalleeAccSpecs_length geom.resolve ▸ hi)).isDup = false := by
    simp only [callee_specs_of_transport geom, List.getElem_map]
    rfl
  simpa only [(geom.shape i hi).dataEq] using
    marshalCpiCalleeState_data_byte marshal geom.resolve hi nd fit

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

/-- Live IM, locked-MM, and ACTIVE-market facts survive a vault prefix avoiding their footprint. -/
theorem openLegFacts_mem_frame {s t : SvmState} {p progId slot : Ptr}
    {mkts : List AccountView} {W : Ptr → Prop} (facts : OpenLegFacts p progId slot mkts s)
    (frame : MemStackOr s t W) (legs : ∀ j : UInt64, j.toNat < 8 → SpanValid (Core.Kernels.legPtrAt p j) Leg.size)
    (legClear : ∀ j : UInt64, j.toNat < 8 → Avoids (Core.Kernels.legPtrAt p j) Leg.size W)
    (headers : ∀ m ∈ mkts, inAccMem m 88) (headerClear : ∀ m ∈ mkts, Avoids m 88 W)
    (markets : ∀ m ∈ mkts, SpanValid m.dataPtr Market.size) (marketClear : ∀ m ∈ mkts, Avoids m.dataPtr Market.size W)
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

/-- Open freshness has no zero-count instance. -/
theorem openPortfolioFresh_zero_false {s : SvmState} {p progId start slot : Ptr}
    {mkts : List AccountView} : ¬ OpenPortfolioFresh p progId start 0 slot mkts s := by
  intro h
  have bad := UInt64.lt_iff_toNat_lt.mp h.nonempty
  change 0 < 0 at bad
  omega

/-- Exact single-field same-transaction Clock refinement preserving all memory and instruction bytes. -/
theorem coreDispatchAtSlot_of_sameTx_clock {caller callee : SvmState} {inv : CpiInvocation}
    {program : Pubkey} (marshal : marshalCpiCalleeState program caller.mem inv = some callee) (input : Ptr) :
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
  all_goals
    try change 41 ≤ callee.stackSp.toNat
    try change callee.stackSp.toNat < ACC_MEM_LO.toNat
    try change callee.stackSp.toNat % 8 = 0
    rw [stack]
    decide

end Percolator.Verify.AbstractVaultOpenTrailGeom

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenTrailGeom."
