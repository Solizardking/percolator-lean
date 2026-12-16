import Percolator.Verify.AbstractRewardDbWorld
/-! Entry dispatch recovery, non-duplicate bounds, `op0` impossibility, `local_of_allowed`, and `commitTx` readback. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbLocal
open LeanSVM Input Verify MathSpecs CPI DoStep TxForward SvmPeel CpiInvokeAuto Percolator RewardModule
open AbstractRewardAccountDb AbstractRewardAccountReadback AbstractRewardAccountTrace AbstractRewardAccountComplete
open AbstractRewardTraceInv TypedRewardCompiledTrace AbstractRewardFullTrace AbstractRewardDbWorld
theorem fitSz {c : AccountDb} {k : Pubkey} {n m : Nat} (h : (dbData c k).size = n) (hm : m ≤ n) :
    m ≤ (dbData c k).size := h ▸ hm
private theorem addK {p c : UInt64} {k : Nat} (hc : c.toNat = k) (h : p.toNat + k < 2 ^ 64) :
    (p + c).toNat = p.toNat + k := (u64_add_toNat_noWrap (by omega)).trans (by rw [hc])
theorem readU64_toUInt32 (u : SvmState) (p : Ptr) : (u.readU64 p).toUInt32 = u.readU32 p := by
  unfold SvmState.readU64
  have sh (v : UInt64) : (v <<< 32).toUInt32 = 0 := UInt32.toBitVec_inj.mp (by simp [UInt64.toBitVec_toUInt32])
  rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64, sh, UInt32.or_zero]
theorem entry {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {u : SvmState} {op : UInt8}
    (hb : t.Bound L c) (ho : byteArrayRead t.ix 0 = op)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u) :
    Nonempty (DispatchAt ACC_MEM_LO (t.serialize L c) (V t c 0) op) := by
  have hp := (serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds).parseIxOnly_valid
  have len : 1 ≤ UInt64.ofNat t.ix.size := by
    unfold RewardModule.dispatch at ok
    svm_symexec ok 2
    cases hp.symm.trans hparse
    exact hreq
  have fit : 0 < t.ix.size := Nat.pos_of_ne_zero fun hz => (by decide : ¬ 1 ≤ UInt64.ofNat 0) (hz ▸ len)
  have rd := ChainLiveness.serializeTx_ix_readU8 c t.metas t.signers t.ix L.progId hb.bounds 0 fit
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, ho] at rd
  exact ⟨⟨_, _, _, hp, decide_eq_true len, by simpa only [RewardDbTxn.serialize, serializeTxWithCpi_default] using rd⟩⟩
theorem marker {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} (hb : t.Bound L c)
    (hj : j < t.metas.length)
    (nd : RewardModule.requireNonDup (V t c j) (t.serialize L c) = .ok () (t.serialize L c)) :
    WireAuto.CpiBufAuto.inAccMem (V t c j) 88 :=
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId defaultCpiHandler hb.bounds
  have hn := nonDup_of_marker_on_validInput hv (k := j) (txAccSpecs_length c t.metas t.signers ▸ hj)
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp nd).1
  let ⟨lo, hi, _⟩ := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj hn
  ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) lo, by
    change (V t c j).toNat + 88 + (Chain.acctOrEmpty c t.metas[j].key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hi
    omega⟩
theorem op0 {a : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn} (h : Run a L c d t 0) : False := by
  obtain ⟨hi, _, ho, hb, _, u, ok, _⟩ := h
  obtain ⟨j⟩ := entry hb ho ok
  have g := (compiled_init_iff j).mp ok
  unfold handleInitReward at g
  svm_symexec g 31
  cases j.parse.symm.trans hparse
  clear g
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId defaultCpiHandler hb.bounds
  obtain ⟨_, hk, hm⟩ := Option.map_eq_some_iff.mp hb.cfg
  obtain ⟨hj, eq⟩ := List.getElem?_eq_some_iff.mp hk
  have nd := nonDup_of_marker_on_validInput hv (k := 0) (txAccSpecs_length c t.metas t.signers ▸ hj)
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp hrequireNonDup).1
  have len := ChainLiveness.serializeTx_slot_accDataLen c t.metas t.signers t.ix L.progId hb.bounds hj nd
  have sz : 4 ≤ (c.acctOrEmpty t.metas[0].key).data.size := by
    have mm := congrArg UInt64.toNat (len.symm.trans hreq_4)
    rw [UInt64.toNat_ofNat'] at mm
    exact Nat.le_trans (by
      change 4 ≤ (c.acctOrEmpty t.metas[0].key).data.size % 2 ^ 64
      rw [mm]
      decide) (Nat.mod_le _ _)
  have rd := serializeTx_slot_readU32 c t.metas t.signers t.ix L.progId hb.bounds hj nd 0 sz
  rw [eq, hm] at rd
  have mg : byteArrayReadU32 (dbData c L.cfgKey) 0 = MAGIC_REWARD := by
    have h := hi.epochs.cfgMagic
    have sh (v : UInt64) : (v <<< 32).toUInt32 = 0 := UInt32.toBitVec_inj.mp (by simp [UInt64.toBitVec_toUInt32])
    change ((byteArrayReadU32 (dbData c L.cfgKey) 0).toUInt64 ||| _).toUInt32 = _ at h
    rwa [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64, sh, UInt32.or_zero] at h
  exact (by decide : (0 : UInt32) ≠ MAGIC_REWARD) (hreq_5.symm.trans (rd.trans mg))
def AllowedByte (t : RewardDbTxn) (c : AccountDb) (W : Mask) (x : Ptr) : Prop :=
  x.toNat < ACC_MEM_LO.toNat ∨ ∃ (j : Nat) (hj : j < t.metas.length), Nd c t j hj ∧
    let p := V t c j
    let k := (t.metas[j]'hj).key
    (p.toNat + 72 ≤ x.toNat ∧ x.toNat < p.toNat + 80) ∨
    (∃ i : Nat, i < (dbData c k).size ∧ W k i ∧ x.toNat = p.toNat + 88 + i)
theorem local_of_allowed {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {u : SvmState} {W : Mask}
    (hb : t.Bound L c) (hMem : ∀ x : Ptr, ¬ AllowedByte t c W x → u.mem x = (t.serialize L c).mem x) :
    Local t c u W := by
  intro k p ⟨j, hj, hkj, hnd, hp⟩ _
  subst hp
  have info := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj hnd
  have hSer : t.serialize L c = serializeTx c t.metas t.signers t.ix L.progId :=
    serializeTxWithCpi_default c t.metas t.signers t.ix L.progId
  have hLo : ACC_MEM_LO.toNat ≤ (V t c j).toNat := info.1
  have hHi : (V t c j).toNat + 88 + (dbData c k).size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hkj ▸ info.2.1
  have hNotAllowed {off w : Nat} (hr : off + w ≤ 72 ∨ (80 ≤ off ∧ off + w ≤ 88) ∨
      (∃ i, i < (dbData c k).size ∧ ¬ W k i ∧ off = 88 + i ∧ w = 1)) {x : Ptr}
      (hx1 : (V t c j).toNat + off ≤ x.toNat) (hx2 : x.toNat < (V t c j).toNat + off + w) :
      u.mem x = (t.serialize L c).mem x := by
    apply hMem x
    rintro (hlt | ⟨j', hj', hnd', hcase⟩)
    · omega
    · by_cases hEq : j' = j
      · subst hEq
        rcases hcase with ⟨_, _⟩ | ⟨i', _, hWi', _⟩
        · rcases hr with _ | ⟨_, _⟩ | ⟨_, _, _, rfl, rfl⟩
          all_goals omega
        · rcases hr with _ | ⟨_, _⟩ | ⟨i, _, hNi, rfl, rfl⟩
          · omega
          · omega
          · exact hNi (hkj ▸ (show i' = i by omega) ▸ hWi')
      · have disj := hkj ▸ serializeTx_nonDup_disj_slots c t.metas t.signers t.ix L.progId
          hb.bounds hj hj' (Ne.symm hEq) hnd hnd'
        unfold V at hx1 hx2 hcase hLo hHi
        unfold dbData at hcase hHi hr
        rcases hcase with ⟨_, _⟩ | ⟨_, _, _, _⟩
        all_goals rcases hr with _ | ⟨_, _⟩ | ⟨_, _, _, rfl, rfl⟩
        all_goals omega
  have h40 := addK (p := V t c j) (c := 40) (k := 40) rfl (by omega)
  have h80 := addK (p := V t c j) (c := 80) (k := 80) rfl (by omega)
  have h88 : (V t c j).dataPtr.toNat = (V t c j).toNat + 88 := addK (p := V t c j) (c := 88) (k := 88) rfl (by omega)
  have hOwner : accOwner u (V t c j) = dbOwner c k :=
    (readPubkey_eq_of_mem_agree (p := V t c j + 40) (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hNotAllowed (off := 40) (w := 32) (Or.inl (by decide)) (by omega) (by omega)).trans
      (hkj ▸ hSer ▸ info.2.2.2.2.1)
  have hLen : (u.readU64 (V t c j + 80)).toNat = (dbData c k).size := by
    have hEq := readU64_eq_of_mem_agree (p := V t c j + 80) (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hNotAllowed (off := 80) (w := 8) (Or.inr (Or.inl ⟨by decide, by decide⟩)) (by omega) (by omega)
    have hPre : (t.serialize L c).readU64 (V t c j + 80) = UInt64.ofNat (dbData c k).size :=
      hkj ▸ hSer ▸ info.2.2.2.2.2.2.1
    rw [hEq, hPre, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine ⟨hOwner, hLen, fun i hi hNotW => ?_⟩
  have hI : (UInt64.ofNat i).toNat = i := (UInt64.toNat_ofNat').trans (Nat.mod_eq_of_lt (by omega))
  have hXNat : ((V t c j).dataPtr + UInt64.ofNat i).toNat = (V t c j).toNat + 88 + i :=
    (u64_add_toNat_noWrap (by omega)).trans (by rw [h88, hI])
  exact (hNotAllowed (Or.inr (Or.inr ⟨i, hi, hNotW, rfl, rfl⟩)) (by omega) (by omega)).trans
    (hkj ▸ hSer ▸ info.2.2.2.2.2.2.2.2.2 i (hkj ▸ hi))
theorem slot_nonDup {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} (hb : t.Bound L c)
    (hj : j < t.metas.length)
    (nd : RewardModule.requireNonDup (V t c j) (t.serialize L c) = .ok () (t.serialize L c)) : Nd c t j hj :=
  nonDup_of_marker_on_validInput
    (serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId defaultCpiHandler hb.bounds)
    (txAccSpecs_length c t.metas t.signers ▸ hj)
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp nd).1
theorem slot_writable {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {j : Nat} (hb : t.Bound L c)
    (hj : j < t.metas.length) (hnd : Nd c t j hj)
    (hw : (t.serialize L c).mem (V t c j + ABI.accIsWritableOffset) ≠ 0) :
    metaIsWritable t.metas (t.metas[j]'hj).key = true :=
  metaIsWritable_of_slot_writable c t.metas t.signers t.ix L.progId hb.bounds hj hnd hw
private theorem commit_data {c : AccountDb} {t : RewardDbTxn} {u : SvmState} {k : Pubkey} {j : Nat}
    (hj : j < t.metas.length) (hkj : (t.metas[j]'hj).key = k) (hnd : Nd c t j hj)
    (hw : metaIsWritable t.metas k = true) (hsz : (u.readU64 (V t c j + 80)).toNat = (dbData c k).size) :
    dbData (commitTx c t.metas t.signers u) k = readByteArray u (V t c j).dataPtr (dbData c k).size := by
  unfold dbData Chain.acctOrEmpty
  rw [commitTx_writable_at_slot c t.metas t.signers u hw hj hkj hnd]
  change readByteArray u (V t c j).dataPtr (u.readU64 (V t c j + 80)).toNat = _
  rw [hsz]
  rfl
theorem commit_dbWord {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {u : SvmState} {k : Pubkey} {j : Nat}
    {off : UInt64} (hb : t.Bound L c) (hj : j < t.metas.length) (hkj : (t.metas[j]'hj).key = k)
    (hnd : Nd c t j hj) (hw : metaIsWritable t.metas k = true)
    (hsz : (u.readU64 (V t c j + 80)).toNat = (dbData c k).size) (hfit : off.toNat + 8 ≤ (dbData c k).size) :
    dbWord (commitTx c t.metas t.signers u) k off = u.readU64 ((V t c j).dataPtr + off) := by
  have hHi : (V t c j).toNat + 88 + (dbData c k).size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hkj ▸ (serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj hnd).2.1
  have h88 : (V t c j).dataPtr.toNat = (V t c j).toNat + 88 := addK (p := V t c j) (c := 88) (k := 88) rfl (by omega)
  unfold dbWord
  rw [commit_data hj hkj hnd hw hsz, byteArrayReadU64_readByteArray _ _ _ _ hfit (by omega), UInt64.ofNat_toNat]
theorem commit_dbByte {c : AccountDb} {t : RewardDbTxn} {u : SvmState} {k : Pubkey} {j : Nat} {off : UInt64}
    (hj : j < t.metas.length) (hkj : (t.metas[j]'hj).key = k) (hnd : Nd c t j hj)
    (hw : metaIsWritable t.metas k = true) (hsz : (u.readU64 (V t c j + 80)).toNat = (dbData c k).size)
    (hfit : off.toNat < (dbData c k).size) :
    dbByte (commitTx c t.metas t.signers u) k off = u.mem ((V t c j).dataPtr + off) := by
  unfold dbByte
  rw [commit_data hj hkj hnd hw hsz, byteArrayRead_readByteArray _ _ _ _ hfit]
  simp only [UInt64.ofNat_toNat]
theorem commit_dbPubkey {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {u : SvmState} {k : Pubkey} {j : Nat}
    {off : UInt64} (hb : t.Bound L c) (hj : j < t.metas.length) (hkj : (t.metas[j]'hj).key = k)
    (hnd : Nd c t j hj) (hw : metaIsWritable t.metas k = true)
    (hsz : (u.readU64 (V t c j + 80)).toNat = (dbData c k).size)
    (hfit : off.toNat + 32 ≤ (dbData c k).size) (hnw : off.toNat + 32 < 2 ^ 64) :
    dbPubkey (commitTx c t.metas t.signers u) k off = readPubkey u ((V t c j).dataPtr + off) := by
  have hW (d0 : UInt64) (k0 : Nat) (hd0 : d0.toNat = k0) (hlim : k0 + 8 ≤ 32) :
      dbWord (commitTx c t.metas t.signers u) k (off + d0) = u.readU64 (((V t c j).dataPtr + off) + d0) := by
    have hadd : (off + d0).toNat = off.toNat + k0 := (u64_add_toNat_noWrap (by omega)).trans (by rw [hd0])
    rw [commit_dbWord hb hj hkj hnd hw hsz (by omega), u64_add_assoc]
  unfold dbPubkey readPubkey
  rw [commit_dbWord hb hj hkj hnd hw hsz (by omega),
    hW 8 8 rfl (by decide), hW 16 16 rfl (by decide), hW 24 24 rfl (by decide)]
theorem allow_lo {t : RewardDbTxn} {c : AccountDb} {W : Mask} {x : Ptr} (hx : ¬ AllowedByte t c W x) :
    ACC_MEM_LO.toNat ≤ x.toNat := Classical.byContradiction fun hlt => hx (Or.inl (Nat.lt_of_not_le hlt))
theorem allow_lam {t : RewardDbTxn} {c : AccountDb} {W : Mask} {j : Nat} (hj : j < t.metas.length)
    (nd : Nd c t j hj) {x : Ptr} (hx : ¬ AllowedByte t c W x) (h1 : (V t c j).toNat + 72 ≤ x.toNat)
    (h2 : x.toNat < (V t c j).toNat + 80) : False := hx (Or.inr ⟨j, hj, nd, Or.inl ⟨h1, h2⟩⟩)
theorem allow_data {t : RewardDbTxn} {c : AccountDb} {W : Mask} {j : Nat} (hj : j < t.metas.length)
    (nd : Nd c t j hj) {k : Pubkey} (hk : (t.metas[j]'hj).key = k) {x : Ptr} (hx : ¬ AllowedByte t c W x)
    (hi : x.toNat - ((V t c j).toNat + 88) < (dbData c k).size)
    (hw : W k (x.toNat - ((V t c j).toNat + 88))) (hxlo : (V t c j).toNat + 88 ≤ x.toNat) : False :=
  hx (Or.inr ⟨j, hj, nd, Or.inr ⟨x.toNat - ((V t c j).toNat + 88), hk ▸ hi, hk ▸ hw, by omega⟩⟩)
theorem allow_u {t : RewardDbTxn} {c : AccountDb} {W : Mask} {j : Nat} (hj : j < t.metas.length)
    (nd : Nd c t j hj) {k : Pubkey} (hk : (t.metas[j]'hj).key = k) {n : Nat} (hsz : (dbData c k).size = n)
    {x : Ptr} (hx : ¬ AllowedByte t c W x) (hlo : (V t c j).toNat + 88 ≤ x.toNat)
    (hhi : x.toNat - ((V t c j).toNat + 88) < n) (hw : W k (x.toNat - ((V t c j).toNat + 88))) : False :=
  allow_data hj nd hk hx (hsz ▸ hhi) hw hlo
end Percolator.Verify.AbstractRewardDbLocal
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbLocal."
