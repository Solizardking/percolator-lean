import Percolator.Verify.AbstractRewardDbLocal
import LeanSVM.Verify.SlotFrameAuto
/-! Shared `serializeTx` slot-projection, `getSlot`, `pubkeyCopy`, `mulDiv64` framing, and range-readback helpers. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbSlots
open LeanSVM LeanSVM.Input LeanSVM.Verify MathSpecs CPI DoStep SlotFrameAuto Percolator RewardModule
open AbstractRewardAccountDb AbstractRewardAccountReadback AbstractRewardAccountTrace AbstractRewardAccountComplete
open TypedRewardCompiledTrace AbstractRewardFullTrace AbstractRewardDbWorld AbstractRewardDbLocal
private theorem ser_eq (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn) :
    t.serialize L c = serializeTx c t.metas t.signers t.ix L.progId :=
  serializeTxWithCpi_default c t.metas t.signers t.ix L.progId
theorem inSp {p n x : UInt64} (h : inSpan p n x) : p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + n.toNat := h
theorem outSp {p w : UInt64} {x : Ptr} {lo hi nw w2 : Nat} (hp : p.toNat = lo)
    (hw : w.toNat = nw) (h : hi + w2 ≤ lo ∨ lo + nw ≤ hi) (h1 : hi ≤ x.toNat) (h2 : x.toNat < hi + w2)
    (hin : inSpan p w x) : False := by
  have := inSp hin
  omega
theorem addConst {p c : UInt64} {n : Nat} (hc : c.toNat = n) (hnw : p.toNat + n < 2 ^ 64) :
    (p + c).toNat = p.toNat + n := (u64_add_toNat_noWrap (by omega)).trans (by rw [hc])
theorem spDisj {a b : Ptr} {wa wb : UInt64} {na nb : Nat} (ha : wa.toNat = na) (hb : wb.toNat = nb)
    (h : a.toNat + na ≤ b.toNat ∨ b.toNat + nb ≤ a.toNat) : spansDisjoint a wa b wb := by
  unfold spansDisjoint
  rw [ha, hb]
  exact h
theorem u64_eq_of_range {u v : SvmState} {p : Ptr} (hnw : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → u.mem x = v.mem x) : u.readU64 p = v.readU64 p :=
  readU64_eq_of_mem_agree hnw fun x hx => h x hx.1 hx.2
theorem u32_eq_of_range {u v : SvmState} {p : Ptr} (hnw : p.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 4 → u.mem x = v.mem x) : u.readU32 p = v.readU32 p :=
  readU32_eq_of_mem_agree hnw fun x hx => h x hx.1 hx.2
theorem pk_eq_of_range {u v : SvmState} {p : Ptr} (hnw : p.toNat + 32 ≤ 2 ^ 64)
    (h : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → u.mem x = v.mem x) : readPubkey u p = readPubkey v p :=
  readPubkey_eq_of_mem_agree hnw fun x hx => h x hx.1 hx.2
theorem inAcc_of (a : AccountView) (h1 : ACC_MEM_LO.toNat ≤ a.toNat) (h2 : a.toNat + 88 < 2 ^ 64) :
    WireAuto.CpiBufAuto.inAccMem a 88 := ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) h1, h2⟩
theorem spVal {p n : UInt64} {m : Nat} (hn : n.toNat = m) (h1 : ACC_MEM_LO.toNat ≤ p.toNat)
    (h2 : p.toNat + m < 2 ^ 64) : SpanValid p n :=
  ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) h1, hn ▸ h2⟩
theorem stackRoom_ser {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {n : Nat}
    (hn : n ≤ STACK_MEM_HI.toNat) : StackRoom (t.serialize L c) n := ⟨hn, Nat.le_refl _⟩
theorem slot_nextCursor {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} (hb : t.Bound L c)
    (hj : j < t.metas.length) :
    AccountView.nextCursor (V t c j) (t.serialize L c) = .ok (V t c (j + 1)) (t.serialize L c) :=
  (serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId defaultCpiHandler hb.bounds).nextCursor_at
    (txAccSpecs_length c t.metas t.signers ▸ hj)
theorem slot_len_ge {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {k : Nat}
    {m : UInt64} {cfg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr} (hb : t.Bound L c)
    (hp : parseIxOnly ACC_MEM_LO (t.serialize L c) = .ok (m, cfg, ix, pid) (t.serialize L c))
    (hklt : k < 2 ^ 64) (hge : UInt64.ofNat k ≤ m) : k ≤ t.metas.length := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId defaultCpiHandler hb.bounds
  have hm : m = UInt64.ofNat (txAccSpecs c t.metas t.signers).length :=
    (congrArg Prod.fst (SvmStep.ok.inj (hv.parseIxOnly_valid.symm.trans hp)).1).symm
  have hle := UInt64.le_iff_toNat_le.mp hge
  rw [hm, txAccSpecs_length] at hle
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hklt, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb.bounds.1 (by decide))] at hle
theorem slot_progId {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn}
    {m : UInt64} {cfg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr} (hb : t.Bound L c)
    (hp : parseIxOnly ACC_MEM_LO (t.serialize L c) = .ok (m, cfg, ix, pid) (t.serialize L c)) :
    readPubkey (t.serialize L c) pid = L.progId :=
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId defaultCpiHandler hb.bounds
  have hpid : _ = pid := congrArg (fun x => x.2.2.2) (SvmStep.ok.inj (hv.parseIxOnly_valid.symm.trans hp)).1
  hpid ▸ ser_eq L c t ▸ serializeTx_progId_eq c t.metas t.signers t.ix L.progId hb.bounds
theorem slot_key {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} (hb : t.Bound L c)
    (hj : j < t.metas.length) (nd : Nd c t j hj) :
    readPubkey (t.serialize L c) (V t c j).keyPtr = (t.metas[j]'hj).key :=
  ser_eq L c t ▸ (serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj nd).2.2.2.1
theorem slot_owner {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} (hb : t.Bound L c)
    (hj : j < t.metas.length) (nd : Nd c t j hj) :
    readPubkey (t.serialize L c) (V t c j).ownerPtr = dbOwner c (t.metas[j]'hj).key :=
  ser_eq L c t ▸ (serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj nd).2.2.2.2.1
theorem slot_size_eq {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} {n : UInt64}
    (hb : t.Bound L c) (hj : j < t.metas.length) (nd : Nd c t j hj)
    (heq : (t.serialize L c).readU64 (V t c j + 80) = n) : (dbData c (t.metas[j]'hj).key).size = n.toNat :=
  have info := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj nd
  have hNat := congrArg UInt64.toNat ((ser_eq L c t ▸ info.2.2.2.2.2.2.1).symm.trans heq)
  have h1 : _ + 88 + (dbData c (t.metas[j]'hj).key).size + _ < 2 ^ 64 := info.2.1
  by rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hNat
theorem slot_isSigner {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} (hb : t.Bound L c)
    (hj : j < t.metas.length) (nd : Nd c t j hj)
    (hs : (t.serialize L c).mem (V t c j + ABI.accIsSignerOffset) ≠ 0) : (t.metas[j]'hj).key ∈ t.signers :=
  (serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj nd).2.2.2.2.2.2.2.1.mp (ser_eq L c t ▸ hs)
theorem slot_readU64 {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} {off : UInt64}
    (hb : t.Bound L c) (hj : j < t.metas.length) (nd : Nd c t j hj)
    (hfit : off.toNat + 8 ≤ (dbData c (t.metas[j]'hj).key).size) :
    (t.serialize L c).readU64 ((V t c j).dataPtr + off) = dbWord c (t.metas[j]'hj).key off := by
  simpa only [V, dbWord, dbData, ser_eq, UInt64.ofNat_toNat] using
    serializeTx_slot_readU64 c t.metas t.signers t.ix L.progId hb.bounds hj nd off.toNat hfit
theorem slot_readU32 {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} {off : UInt64}
    (hb : t.Bound L c) (hj : j < t.metas.length) (nd : Nd c t j hj)
    (hfit : off.toNat + 4 ≤ (dbData c (t.metas[j]'hj).key).size) :
    (t.serialize L c).readU32 ((V t c j).dataPtr + off) =
    byteArrayReadU32 (dbData c (t.metas[j]'hj).key) off.toNat := by
  simpa only [V, dbData, ser_eq, UInt64.ofNat_toNat] using
    serializeTx_slot_readU32 c t.metas t.signers t.ix L.progId hb.bounds hj nd off.toNat hfit
theorem slot_readPubkey {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} {off : UInt64}
    (hb : t.Bound L c) (hj : j < t.metas.length) (nd : Nd c t j hj)
    (hfit : off.toNat + 32 ≤ (dbData c (t.metas[j]'hj).key).size) (hnw : off.toNat + 32 < 2 ^ 64) :
    readPubkey (t.serialize L c) ((V t c j).dataPtr + off) = dbPubkey c (t.metas[j]'hj).key off :=
  let hW (d0 : UInt64) (k0 : Nat) (hd0 : d0.toNat = k0) (hlim : k0 + 8 ≤ 32) :=
    have := addConst hd0 (show off.toNat + k0 < 2 ^ 64 from by omega)
    slot_readU64 (off := off + d0) hb hj nd (by omega)
  by show Pubkey.mk _ _ _ _ = Pubkey.mk _ _ _ _
     rw [slot_readU64 hb hj nd (by omega), u64_add_assoc, hW 8 8 rfl (by decide),
       u64_add_assoc, hW 16 16 rfl (by decide), u64_add_assoc, hW 24 24 rfl (by decide)]
theorem slot_magic_eq {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} (hb : t.Bound L c)
    (hj : j < t.metas.length) (nd : Nd c t j hj) (hfit : 4 ≤ (dbData c (t.metas[j]'hj).key).size) :
    (t.serialize L c).readU32 (V t c j).dataPtr = magic c (t.metas[j]'hj).key := by
  have hrd := slot_readU32 (off := 0) hb hj nd hfit
  rw [UInt64.add_zero] at hrd
  unfold magic dbWord byteArrayReadU64
  have sh (v : UInt64) : (v <<< 32).toUInt32 = 0 := UInt32.toBitVec_inj.mp (by simp [UInt64.toBitVec_toUInt32])
  rwa [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64, sh, UInt32.or_zero]
theorem getSlot_props {s z : SvmState} {v : UInt64} (room : StackRoom s 41) (run : getSlot s = .ok v z) :
    (z.cpiHandler = s.cpiHandler ∧ z.callerProgramId = s.callerProgramId ∧
    z.callerSlotPrivileges = s.callerSlotPrivileges) ∧
    StackStep s z 40 ∧ (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → z.mem x = s.mem x) := by
  obtain ⟨hfr, hst⟩ := getSlot_frame room run
  have hHiAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have _ := room.2
  refine ⟨?_, hst, fun x hx => hfr.mem x (Or.rec (fun _ => by omega) False.elim)⟩
  unfold getSlot at run
  obtain ⟨_, _, h1, run⟩ := SymExec.step_bind run
  obtain ⟨_, _, h2, run⟩ := SymExec.step_bind run
  obtain ⟨_, _, h3, h4⟩ := SymExec.step_bind run
  cases h1
  cases h4
  unfold SolanaM.require at h3
  split at h3
  · cases h3
    unfold sysGetClock at h2
    split at h2
    · cases h2
      exact ⟨rfl, rfl, rfl⟩
    · split at h2
      all_goals cases h2
      all_goals exact ⟨rfl, rfl, rfl⟩
  · cases h3
theorem getSlot_room {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState} {v : UInt64}
    {n : Nat} (hn : n + 40 ≤ STACK_MEM_HI.toNat) (run : getSlot (t.serialize L c) = .ok v z) :
    StackRoom z n ∧ z.cpiHandler = defaultCpiHandler ∧
    z.callerSlotPrivileges = (t.serialize L c).callerSlotPrivileges ∧ SerOk L c t z :=
  let ⟨⟨h1, _, h3⟩, hs, hm⟩ := getSlot_props (stackRoom_ser (by decide)) run
  have hsp : (t.serialize L c).stackSp = STACK_MEM_HI := rfl
  ⟨⟨Nat.le_trans (by omega) (hsp ▸ hs.1), hsp ▸ hs.2⟩, h1, h3, hm⟩
theorem slot_bounds {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} (hb : t.Bound L c)
    (hj : j < t.metas.length) (nd : Nd c t j hj) :
    ACC_MEM_LO.toNat ≤ (V t c j).toNat ∧ (V t c j).toNat + 88 + (dbData c (t.metas[j]'hj).key).size + 10240 < 2 ^ 64 :=
  let info := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj nd
  ⟨info.1, info.2.1⟩
theorem slot_bounds_k {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} {k : Pubkey} {n : Nat}
    (hb : t.Bound L c) (hj : j < t.metas.length) (hk : (t.metas[j]'hj).key = k)
    (hsz : (dbData c k).size = n) (nd : Nd c t j hj) :
    ACC_MEM_LO.toNat ≤ (V t c j).toNat ∧ (V t c j).toNat + 88 + n + 10240 < 2 ^ 64 :=
  hsz ▸ hk ▸ slot_bounds hb hj nd
theorem slot_dPtr {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} (hb : t.Bound L c)
    (hj : j < t.metas.length) (nd : Nd c t j hj) : ((V t c j).dataPtr).toNat = (V t c j).toNat + 88 :=
  have := (slot_bounds hb hj nd).2
  addConst rfl (by omega)
theorem slot_kPtr {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} (hb : t.Bound L c)
    (hj : j < t.metas.length) (nd : Nd c t j hj) : ((V t c j).keyPtr).toNat = (V t c j).toNat + 8 :=
  have := (slot_bounds hb hj nd).2
  addConst rfl (by omega)
theorem slot_dOff {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} {off : UInt64}
    (hb : t.Bound L c) (hj : j < t.metas.length) (nd : Nd c t j hj)
    (hfit : off.toNat ≤ (dbData c (t.metas[j]'hj).key).size) :
    ((V t c j).dataPtr + off).toNat = (V t c j).toNat + 88 + off.toNat :=
  let h := (slot_bounds hb hj nd).2
  let hd := slot_dPtr hb hj nd
  (u64_add_toNat_noWrap (by omega)).trans (by rw [hd])
theorem slot_dOff_k {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} {k : Pubkey} {off : UInt64}
    {n : Nat} (hb : t.Bound L c) (hj : j < t.metas.length) (hk : (t.metas[j]'hj).key = k)
    (hsz : (dbData c k).size = n) (nd : Nd c t j hj) (hf : off.toNat ≤ n) :
    ((V t c j).dataPtr + off).toNat = (V t c j).toNat + 88 + off.toNat := slot_dOff hb hj nd (hk ▸ hsz ▸ hf)
theorem z_slot_key {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState} {j : Nat}
    (hb : t.Bound L c) (hj : j < t.metas.length) (nd : Nd c t j hj) (hZ : SerOk L c t z) :
    readPubkey z (V t c j).keyPtr = (t.metas[j]'hj).key :=
  let ⟨_, _⟩ := slot_bounds hb hj nd
  have h2 := slot_kPtr hb hj nd
  (pk_eq_of_range (by omega) fun x _ _ => hZ x (by omega)).trans (slot_key hb hj nd)
theorem z_slot_pk {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState} {j : Nat} {off : UInt64}
    (hb : t.Bound L c) (hj : j < t.metas.length) (nd : Nd c t j hj)
    (hfit : off.toNat + 32 ≤ (dbData c (t.metas[j]'hj).key).size)
    (hnw : off.toNat + 32 < 2 ^ 64) (hZ : SerOk L c t z) :
    readPubkey z ((V t c j).dataPtr + off) = dbPubkey c (t.metas[j]'hj).key off :=
  let ⟨_, _⟩ := slot_bounds hb hj nd
  have h2 := slot_dOff (off := off) hb hj nd (by omega)
  (pk_eq_of_range (by omega) fun x _ _ => hZ x (by omega)).trans (slot_readPubkey hb hj nd hfit hnw)
theorem z_slot_u64 {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState} {j : Nat} {off : UInt64}
    (hb : t.Bound L c) (hj : j < t.metas.length) (nd : Nd c t j hj)
    (hfit : off.toNat + 8 ≤ (dbData c (t.metas[j]'hj).key).size)
    (hZ : SerOk L c t z) : z.readU64 ((V t c j).dataPtr + off) = dbWord c (t.metas[j]'hj).key off :=
  let ⟨_, _⟩ := slot_bounds hb hj nd
  have h2 := slot_dOff (off := off) hb hj nd (by omega)
  (u64_eq_of_range (by omega) fun x _ _ => hZ x (by omega)).trans (slot_readU64 hb hj nd hfit)
theorem z_slot_len {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState} {j : Nat}
    (hb : t.Bound L c) (hj : j < t.metas.length) (nd : Nd c t j hj) (hZ : SerOk L c t z) :
    (z.readU64 (V t c j + ABI.accDataLenOffset)).toNat = (dbData c (t.metas[j]'hj).key).size := by
  obtain ⟨hLo, hHi⟩ := slot_bounds hb hj nd
  have h80 := addConst (p := V t c j) (c := ABI.accDataLenOffset) (n := 80) rfl (by omega)
  have h1 := u64_eq_of_range (p := V t c j + ABI.accDataLenOffset) (by omega) fun x _ _ => hZ x (by omega)
  have h2 := ser_eq L c t ▸ (serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj nd).2.2.2.2.2.2.1
  change _ = UInt64.ofNat (dbData c (t.metas[j]'hj).key).size at h2
  rw [h1, h2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
theorem z_slot_own_pid {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState} {j : Nat}
    {m : UInt64} {cfg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr} (hb : t.Bound L c)
    (hj : j < t.metas.length) (nd : Nd c t j hj)
    (hp : parseIxOnly ACC_MEM_LO (t.serialize L c) = .ok (m, cfg, ix, pid) (t.serialize L c))
    (hZ : SerOk L c t z) (heq : readPubkey z (V t c j).ownerPtr = readPubkey z pid) :
    dbOwner c (t.metas[j]'hj).key = L.progId := by
  have ⟨hLo, hHi⟩ := slot_bounds hb hj nd
  have h40 : (V t c j).ownerPtr.toNat = (V t c j).toNat + 40 :=
    addConst (p := V t c j) (c := ABI.accOwnerOffset) (n := 40) rfl (by omega)
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId defaultCpiHandler hb.bounds
  have hpid : afterAccsPtr ACC_MEM_LO (txAccSpecs c t.metas t.signers) + 8 + UInt64.ofNat t.ix.size = pid :=
    congrArg (fun x => x.2.2.2) (SvmStep.ok.inj (hv.parseIxOnly_valid.symm.trans hp)).1
  have hno := hb.bounds.2.2
  have hA : (afterAccsPtr ACC_MEM_LO (txAccSpecs c t.metas t.signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c t.metas t.signers) := hv.accPtr_toNat (Nat.le_refl _)
  have h1 := addConst (p := afterAccsPtr ACC_MEM_LO (txAccSpecs c t.metas t.signers)) (c := 8) (n := 8) rfl (by omega)
  have hIx : (UInt64.ofNat t.ix.size).toNat = t.ix.size := (UInt64.toNat_ofNat').trans (Nat.mod_eq_of_lt (by omega))
  have hPidNat : pid.toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c t.metas t.signers) + 8 + t.ix.size := by
    rw [← hpid, u64_add_toNat_noWrap (by omega), h1, hIx, hA]
  exact (slot_owner hb hj nd).symm.trans ((pk_eq_of_range (p := (V t c j).ownerPtr) (by omega)
    fun x _ _ => hZ x (by omega)).symm.trans (heq.trans ((pk_eq_of_range (by omega)
    fun x _ _ => hZ x (by omega)).trans (slot_progId hb hp))))
theorem slot_AtKey {t : RewardDbTxn} {j : Nat} {k : Pubkey} (hj : j < t.metas.length) (hk : AtKey t j k) :
    (t.metas[j]'hj).key = k :=
  let ⟨_, hm, eq⟩ := Option.map_eq_some_iff.mp hk
  (List.getElem?_eq_some_iff.mp hm).2 ▸ eq
theorem disj_nd {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {i j : Nat}
    (hb : t.Bound L c) (hi : i < t.metas.length) (hj : j < t.metas.length) (hne : i ≠ j)
    (ni : Nd c t i hi) (nj : Nd c t j hj) :
    (V t c i).toNat + 88 + (dbData c (t.metas[i]'hi).key).size + 10240 ≤ (V t c j).toNat ∨
    (V t c j).toNat + 88 + (dbData c (t.metas[j]'hj).key).size + 10240 ≤ (V t c i).toNat :=
  serializeTx_nonDup_disj_slots c t.metas t.signers t.ix L.progId hb.bounds hi hj hne ni nj
theorem disj_k {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {i j : Nat} {ki kj : Pubkey} {ni nj : Nat}
    (hb : t.Bound L c) (hi : i < t.metas.length) (hj : j < t.metas.length) (hne : i ≠ j)
    (ndi : Nd c t i hi) (ndj : Nd c t j hj) (hki : (t.metas[i]'hi).key = ki) (hkj : (t.metas[j]'hj).key = kj)
    (hsi : (dbData c ki).size = ni) (hsj : (dbData c kj).size = nj) :
    (V t c i).toNat + 88 + ni + 10240 ≤ (V t c j).toNat ∨ (V t c j).toNat + 88 + nj + 10240 ≤ (V t c i).toNat :=
  hsi ▸ hsj ▸ hki ▸ hkj ▸ disj_nd hb hi hj hne ndi ndj
theorem pubkeyCopy_read {dst src : Ptr} {s t : SvmState} (hDisj : spansDisjoint dst 32 src 32)
    (hd : dst.toNat + 32 ≤ 2 ^ 64) (hs : src.toNat + 32 ≤ 2 ^ 64) (run : pubkeyCopy dst src s = .ok () t) :
    readPubkey t dst = readPubkey s src :=
  (pubkeyCopy_ok_iff dst src s t hDisj hd hs).mp run ▸ readPubkey_writePubkey_same s dst (readPubkey s src) hd
theorem mulDiv64_acc_ok {a b div q : UInt64} {s z : SvmState} {m : Ptr → UInt8}
    {priv : UInt64 → Option (Bool × Bool)} {need : Nat} (room : StackRoom s (need + 8))
    (hHand : s.cpiHandler = defaultCpiHandler) (hPriv : s.callerSlotPrivileges = priv)
    (hMem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = m x) (hMd : Math.mulDiv64 a b div s = .ok q z) :
    0 < div.toNat ∧ q.toNat = a.toNat * b.toNat / div.toNat ∧ StackRoom z need ∧ z.cpiHandler = defaultCpiHandler ∧
    z.callerSlotPrivileges = priv ∧ ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → z.mem x = m x := by
  obtain ⟨hPos, hQ, _, hMdMem⟩ := Math.mulDiv64_ok_spec _ _ _ q s z (Nat.le_trans (by omega) room.1) hMd
  have hHiAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine ⟨hPos, hQ, ?_⟩
  rcases mulDiv64_state_eq _ _ _ q s z hMd with rfl | rfl
  · exact ⟨room.mono (by omega), hHand, hPriv, hMem⟩
  · have ⟨_, _⟩ := room
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := (u64_sub_toNat_noWrap (by omega)).trans (by rw [h8])
    have hSpZ : ({ s with stackSp := s.stackSp - 8 }.writeU64 (s.stackSp - 8) q).stackSp = s.stackSp - 8 := rfl
    refine ⟨⟨by
        rw [hSpZ]
        omega,
      by
        rw [hSpZ]
        exact Nat.le_trans (by omega) room.2⟩, hHand, hPriv,
      fun x hx => (hMdMem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))).trans (hMem x hx)⟩
end Percolator.Verify.AbstractRewardDbSlots
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbSlots."
