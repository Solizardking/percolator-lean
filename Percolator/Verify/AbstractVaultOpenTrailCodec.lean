import Percolator.Verify.AbstractVaultOpenTrailGeom
import LeanSVM.Verify.Hygiene
/-! # General Trailing-Account Callee Headers, Disjointness & Strict Parse (Issues #114, #115, #120, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenTrailCodec
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveAuto Percolator Percolator.TypedAccounts
open Percolator.Verify.AbstractCoreCpiDischarge Percolator.Verify.AbstractVaultWithdrawExists
open Percolator.Verify.AbstractVaultWithdrawCpi Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawFull Percolator.Verify.AbstractVaultOpenTrailBase
open Percolator.Verify.AbstractVaultOpenTrailGeom

/-- The marshaled account header is described by its corresponding caller CPI info. -/
theorem callee_header_of_transport {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw) (i : Nat) (hi : i < inv.infos.length) :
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
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (geom : TrailCpiTransport u (call.inv u) views (accKey s program))
    (marshal : marshalCpiCalleeState (accKey s program) u.mem (call.inv u) = some raw)
    (headers : ∀ a ∈ views, inAccMem a 88) (stack : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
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
    (marshal : marshalCpiCalleeState program u.mem inv = some raw) (i : Nat) (hi : i < inv.infos.length) :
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
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Marshaling preserves the opcode and amount for an arbitrary resolved trailing count. -/
theorem callee_ix_read {calleeId : Pubkey} {u cs : SvmState} {inv : CpiInvocation}
    {op : UInt8} {amount : UInt64} (hIx9 : inv.dataLen = 9)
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

theorem parseStrict7Trail_of_mem_eq {u raw t : SvmState} {inv : CpiInvocation}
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
  have sub : UInt64.ofNat inv.infos.length - 7 = UInt64.ofNat (inv.infos.length - 7) := UInt64.toNat_inj.mp (by
    rw [u64_sub_toNat_noWrap (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded]
      exact seven), UInt64.toNat_ofNat', Nat.mod_eq_of_lt bounded,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : inv.infos.length - 7 < 2 ^ 64)]
    rfl)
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
  open AbstractInsWithdrawExists (bind_step guard) in
  exact bind_step ((rawLoadU64_ok_iff ..).mpr ⟨valid.numAccsEq.symm, rfl⟩) (by
    rw [len]
    refine bind_step (guard ge) ?_
    rw [first]
    refine bind_step (nc (by decide)) (bind_step (nc (by decide)) (bind_step (nc (by decide))
      (bind_step (nc (by decide)) (bind_step (nc (by decide)) (bind_step (nc (by decide))
      (bind_step (nc (by decide)) ?_))))))
    rw [sub]
    exact bind_step skip (bind_step ((rawLoadU64_ok_iff ..).mpr ⟨valid.ixLenEq.symm, rfl⟩)
      (bind_step (nd 0) (bind_step (nd 1) (bind_step (nd 2) (bind_step (nd 3)
      (bind_step (nd 4) (bind_step (nd 5) (bind_step (nd 6) rfl)))))))))

/-- The strict Core parser accepts every nonduplicate marshaled `7 + k` layout. -/
theorem parseStrict7Trail_marshalCpiCalleeState {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey}
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw) (seven : 7 ≤ inv.infos.length) :
    parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts raw =
      .ok (calleeView u inv 0, calleeView u inv 1, calleeView u inv 2,
        calleeView u inv 3, calleeView u inv 4, calleeView u inv 5,
        calleeView u inv 6, calleeView u inv 7, UInt64.ofNat (inv.infos.length - 7),
        calleeIx u inv, calleeProgram u inv) raw :=
  parseStrict7Trail_of_mem_eq geom marshal seven rfl

end Percolator.Verify.AbstractVaultOpenTrailCodec

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenTrailCodec."
