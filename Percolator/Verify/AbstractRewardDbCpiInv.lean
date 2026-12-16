import Percolator.Verify.AbstractRewardDbSlots
/-! Token-2022 impossibility lemmas for checked SPL transfers under `defaultCpiHandler`, plus `SlotMem` helpers. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbCpiInv
open LeanSVM Input Verify MathSpecs CPI DoStep TxForward SvmPeel CpiInvokeAuto Percolator RewardModule
open AbstractRewardFullTrace AbstractRewardAccountDb AbstractRewardAccountReadback AbstractRewardDbWorld
open AbstractRewardDbLocal AbstractRewardDbSlots
theorem no2022 {s : SvmState} {i : CpiInvocation} {v : UInt64 → UInt8}
    (id : readPubkey s i.progKeyPtr = splToken2022ProgId) (ok : defaultCpiHandler s.mem i = (0, v)) : False := by
  unfold readPubkey splToken2022ProgId at id
  obtain ⟨hw0, hw1, hw2, hw3⟩ := (Pubkey.mk.injEq ..).mp id
  simp only [← memReadU64_eq_readU64] at hw0 hw1 hw2 hw3
  unfold defaultCpiHandler at ok
  cases hRes : resolveDefaultCpiInfos s.mem i with
  | none =>
    rw [hRes] at ok
    cases ok
  | some _ => simp [hRes, hw0, hw1, hw2, hw3, CPI.TOKEN_2022_W0, CPI.TOKEN_2022_W1,
      CPI.TOKEN_2022_W2, CPI.TOKEN_2022_W3] at ok
private theorem tcBody_eq (tok : AccountView) (accs4 signers : Ptr) (amt : UInt64) (dec : UInt8) (s : SvmState) :
    SplTokenSpecs.mirrorExecTransferChecked tok accs4 amt dec signers s = (do
      let buf ← stackAlloc 344
      bidTransferMarshal buf tok (s.readU64 (accs4 + 0)) (s.readU64 (accs4 + 8))
        (s.readU64 (accs4 + 16)) (s.readU64 (accs4 + 24)) amt dec
      let rc ← sysInvokeSignedC buf (buf + 104) 4 signers (if signers == 0 then 0 else 1)
      SolanaM.require (rc == 0) rc) s := by
  unfold SplTokenSpecs.mirrorExecTransferChecked
  rw [bind_load64, bind_load64, bind_load64, bind_load64]
  simp only [bidTransferMarshal, bidTransferEntries, writeMetasList, writeInfosList,
    bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]
private theorem mirrorExecTransferChecked_not_2022 {tok : AccountView} {accs4 signers : Ptr}
    {amt : UInt64} {dec : UInt8} {s t : SvmState}
    (room : StackRoom s 345) (hTokLo : ACC_MEM_LO.toNat ≤ tok.toNat) (hTokNW : tok.toNat + 88 < 2 ^ 64)
    (hMems : ∀ a ∈ [s.readU64 (accs4 + 0), s.readU64 (accs4 + 8),
    s.readU64 (accs4 + 16), s.readU64 (accs4 + 24)], WireAuto.CpiBufAuto.inAccMem a 88)
    (hHand : s.cpiHandler = defaultCpiHandler) (h22 : accKey s tok = splToken2022ProgId)
    (run : SplTokenSpecs.mirrorExecTransferChecked tok accs4 amt dec signers s = .ok () t) : False := by
  rw [tcBody_eq] at run
  let a0 := s.readU64 (accs4 + 0)
  let a1 := s.readU64 (accs4 + 8)
  let a2 := s.readU64 (accs4 + 16)
  let a3 := s.readU64 (accs4 + 24)
  let buf := s.stackSp - 344
  let L := metasFirstLayout buf (bidTransferEntries a0 a1 a2 a3) [a0, a1, a2, a3]
    signers (if signers == 0 then 0 else 1)
  have bg : CpiScratchBudget s 344 buf := ⟨room.mono (by decide), UInt64.lt_iff_toNat_lt.mpr room.1, rfl⟩
  have fits : L.Fits buf s.stackSp := bg.fits_metasFirst (by decide : 40 + 16 * 4 + 56 * 4 ≤ 344)
    (by decide : (4 : Nat) ≤ 255) (by decide : (4 : Nat) ≤ 255)
  obtain ⟨b, _, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hb, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [show (((344 : UInt64) + 7) &&& 0xfffffffffffffff8) = 344 by decide] at hb
  subst b
  obtain ⟨⟨⟩, u, marshal, run⟩ := (bind_ok_iff ..).mp run
  unfold bidTransferMarshal at marshal
  obtain ⟨⟨⟩, s1, op, marshal⟩ := (bind_ok_iff ..).mp marshal
  obtain ⟨⟨⟩, s2, ha, marshal⟩ := (bind_ok_iff ..).mp marshal
  obtain ⟨⟨⟩, s3, hd, marshal⟩ := (bind_ok_iff ..).mp marshal
  have sc0 : CpiScratchFrame buf s.stackSp s { s with stackSp := buf } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have bounds := bg.fit0 (by decide : 344 ≤ 344)
  have hB0 : buf.toNat + 344 = s.stackSp.toNat := by
    have := bg.bNat
    have := room.1
    have : (344 : UInt64).toNat = 344 := rfl
    omega
  have hN : (328 : UInt64).toNat = 328 ∧ (329 : UInt64).toNat = 329 ∧ (337 : UInt64).toNat = 337 := by decide
  have b328 := bg.off_toNat (k := 328) (by decide)
  have b329 := bg.off_toNat (k := 329) (by decide)
  have b337 := bg.off_toNat (k := 337) (by decide)
  dsimp only [buf] at b328 b329 b337
  have hBufN : (s.stackSp - 344).toNat = buf.toNat := rfl
  have sc1 := sc0.step_storeU8 (by
    rw [UInt64.add_zero, b328]
    omega) op
  have sc2 := sc1.step_storeU64 (by
    simp only [u64_add_assoc, UInt64.reduceAdd, b329]
    omega) ha
  have sc3 := sc2.step_storeU8 (by
    simp only [u64_add_assoc, UInt64.reduceAdd, b337]
    omega) hd
  have hMar : marshalLayout .metasFirst L tok ⟨buf + 328, 10⟩ s3 = .ok () u := by
    unfold marshalLayout
    dsimp only [L, buf, a0, a1, a2, a3, metasFirstLayout, bidTransferEntries]
    exact marshal
  obtain ⟨wire, _⟩ := marshalLayout_spec fits sc3 (by omega) (fun a ha => AccWindow.of_inAccMem88 (hMems a ha)) hMar
  have hHiAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSpHi := room.2
  have := addConst (p := tok) (c := 8) (n := 8) rfl (by omega)
  have hOk := (signedCall_of_checked run).success
  rw [wire.handler, hHand] at hOk
  exact no2022 (wire.programPtr ▸ (pk_eq_of_range (p := tok + 8) (by omega)
    fun x _ _ => wire.above x (by omega)).trans h22) hOk
theorem tokenTransferChecked_not_2022 {tok src mint dst auth : AccountView} {amt : UInt64} {dec : UInt8}
    {s t : SvmState} (room : StackRoom s 377) (hTokLo : ACC_MEM_LO.toNat ≤ tok.toNat)
    (hTokNW : tok.toNat + 88 < 2 ^ 64) (hMems : ∀ a ∈ [src, mint, dst, auth], WireAuto.CpiBufAuto.inAccMem a 88)
    (hHand : s.cpiHandler = defaultCpiHandler) (h22 : accKey s tok = splToken2022ProgId)
    (run : CPI.tokenTransferChecked tok src mint dst auth amt dec s = .ok () t) : False := by
  change (stackAlloc 32 >>= fun a => storeU64 a 0 src >>= fun _ => storeU64 a 8 mint >>= fun _ =>
    storeU64 a 16 dst >>= fun _ => storeU64 a 24 auth >>= fun _ =>
    SplTokenSpecs.mirrorExecTransferChecked tok a amt dec 0) s = .ok () t at run
  svm_symexec run 5
  have hSp : StackStep s s₅ 32 := by svm_pres_close
  refine mirrorExecTransferChecked_not_2022 (hSp.room_after room) hTokLo hTokNW ?_
    ((by svm_pres_close : s₅.cpiHandler = s.cpiHandler).trans hHand)
    ((by svm_pres_close : readPubkey s₅ tok.keyPtr = readPubkey s tok.keyPtr).trans h22) run
  rw [(by svm_pres_close : s₅.readU64 (a + 0) = src), (by svm_pres_close : s₅.readU64 (a + 8) = mint),
    (by svm_pres_close : s₅.readU64 (a + 16) = dst), (by svm_pres_close : s₅.readU64 (a + 24) = auth)]
  exact hMems
theorem tokenTransferCheckedSigned_not_2022 {tok src mint dst auth : AccountView}
    {amt : UInt64} {dec : UInt8} {tag : UInt32} {seed : Ptr} {bump : UInt8} {s t : SvmState}
    (room : StackRoom s 449) (hTokLo : ACC_MEM_LO.toNat ≤ tok.toNat) (hTokNW : tok.toNat + 88 < 2 ^ 64)
    (hMems : ∀ a ∈ [src, mint, dst, auth], WireAuto.CpiBufAuto.inAccMem a 88)
    (hHand : s.cpiHandler = defaultCpiHandler) (h22 : accKey s tok = splToken2022ProgId)
    (run : CPI.tokenTransferCheckedSigned tok src mint dst auth amt dec tag seed bump s = .ok () t) : False := by
  change (stackAlloc 104 >>= fun sbuf => storeU64 sbuf 0 src >>= fun _ => storeU64 sbuf 8 mint >>= fun _ =>
    storeU64 sbuf 16 dst >>= fun _ => storeU64 sbuf 24 auth >>= fun _ => storeU32 (sbuf + 32) 0 tag >>= fun _ =>
    storeU8 (sbuf + 32) 4 bump >>= fun _ => storeU64 (sbuf + 40) 0 (sbuf + 32) >>= fun _ =>
    storeU64 (sbuf + 40) 8 4 >>= fun _ => storeU64 (sbuf + 40) 16 seed >>= fun _ =>
    storeU64 (sbuf + 40) 24 32 >>= fun _ => storeU64 (sbuf + 40) 32 (sbuf + 32 + 4) >>= fun _ =>
    storeU64 (sbuf + 40) 40 1 >>= fun _ => storeU64 (sbuf + 88) 0 (sbuf + 40) >>= fun _ =>
    storeU64 (sbuf + 88) 8 3 >>= fun _ =>
    SplTokenSpecs.mirrorExecTransferChecked tok sbuf amt dec (sbuf + 88)) s = .ok () t at run
  svm_symexec run 15
  have hSp : StackStep s s₁₅ 104 := by svm_pres_close
  refine mirrorExecTransferChecked_not_2022 (hSp.room_after room) hTokLo hTokNW ?_
    ((by svm_pres_close : s₁₅.cpiHandler = s.cpiHandler).trans hHand)
    ((by svm_pres_close : readPubkey s₁₅ tok.keyPtr = readPubkey s tok.keyPtr).trans h22) run
  rw [(by svm_pres_close : s₁₅.readU64 (sbuf + 0) = src), (by svm_pres_close : s₁₅.readU64 (sbuf + 8) = mint),
    (by svm_pres_close : s₁₅.readU64 (sbuf + 16) = dst), (by svm_pres_close : s₁₅.readU64 (sbuf + 24) = auth)]
  exact hMems
private theorem zeroWords_meta (k : Nat) :
    ∀ (n p o : UInt64) (x y : SvmState), n.toNat = k → CPI.zeroWords p o n x = .ok () y →
    y.cpiHandler = x.cpiHandler ∧ y.callerSlotPrivileges = x.callerSlotPrivileges := by
  induction k with
  | zero =>
    intro n p o x y hn h
    unfold CPI.zeroWords at h
    rw [UInt64.toNat_inj.mp (hn.trans (rfl : (0 : UInt64).toNat = 0).symm)] at h
    cases h
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro n p o x y hn h
    have hne : (n == 0) = false := beq_false_of_ne fun h0 => Nat.noConfusion (h0 ▸ hn)
    unfold CPI.zeroWords at h
    simp only [hne, Bool.false_eq_true, ↓reduceDIte] at h
    obtain ⟨_, _, hs, hrest⟩ := (bind_ok_iff ..).mp h
    cases hs
    have : (1 : UInt64).toNat = 1 := rfl
    exact ih (n - 1) p (o + 8) (x.writeU64 (p + o) 0) y
      ((UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))).trans (by omega)) hrest
theorem zeroWords_inv (k : Nat) :
    ∀ (n p o : UInt64) (x y : SvmState), n.toNat = k → CPI.zeroWords p o n x = .ok () y →
    y.stackSp = x.stackSp ∧ y.cpiHandler = x.cpiHandler ∧ y.callerSlotPrivileges = x.callerSlotPrivileges ∧
    (p.toNat + o.toNat + 8 * k < 2 ^ 64 →
    ∀ a : Ptr, ¬ inSpan (p + o) (UInt64.ofNat (8 * k)) a → y.mem a = x.mem a) := by
  intro n p o x y hn h
  obtain ⟨hHd, hPr⟩ := zeroWords_meta k n p o x y hn h
  refine ⟨PeelFrameAuto.zeroWords_stackSp h, hHd, hPr, fun hnw a ha => ?_⟩
  have h1 : (p + o).toNat + n.toNat * 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega), hn]
    omega
  exact PeelFrameAuto.zeroWords_preserves_outside h1 (by omega) h fun hin => ha (by
    unfold inSpanNat inSpan at *
    rw [hn, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at *
    omega)
abbrev SlotMem (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn) (z : SvmState)
    (j : Nat) (hj : j < t.metas.length) : Prop :=
  ∀ x : Ptr, (V t c j).toNat ≤ x.toNat →
    x.toNat < (V t c j).toNat + 88 + (dbData c (t.metas[j]'hj).key).size → z.mem x = (t.serialize L c).mem x
private theorem m_ag {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState}
    {j w : Nat} (hb : t.Bound L c) (hj : j < t.metas.length) (nd : Nd c t j hj) (hZ : SlotMem L c t z j hj)
    {p : Ptr} (h1 : (V t c j).toNat ≤ p.toNat)
    (h2 : p.toNat + w ≤ (V t c j).toNat + 88 + (dbData c (t.metas[j]'hj).key).size) :
    p.toNat + w ≤ 2 ^ 64 ∧ ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + w → z.mem x = (t.serialize L c).mem x :=
  have := (slot_bounds hb hj nd).2
  ⟨by omega, fun x hx1 hx2 => hZ x (by omega) (by omega)⟩
theorem m_slot_key {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState}
    {j : Nat} (hb : t.Bound L c) (hj : j < t.metas.length) (nd : Nd c t j hj) (hZ : SlotMem L c t z j hj) :
    readPubkey z (V t c j).keyPtr = (t.metas[j]'hj).key :=
  have := (slot_bounds hb hj nd).2
  have := slot_kPtr hb hj nd
  let g := m_ag hb hj nd hZ (p := (V t c j).keyPtr) (w := 32) (by omega) (by omega)
  (pk_eq_of_range g.1 g.2).trans (slot_key hb hj nd)
theorem m_slot_own {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState}
    {j : Nat} (hb : t.Bound L c) (hj : j < t.metas.length) (nd : Nd c t j hj) (hZ : SlotMem L c t z j hj) :
    accOwner z (V t c j) = dbOwner c (t.metas[j]'hj).key :=
  have := (slot_bounds hb hj nd).2
  have := addConst (p := V t c j) (c := ABI.accOwnerOffset) (n := 40) rfl (by omega)
  let g := m_ag hb hj nd hZ (p := V t c j + ABI.accOwnerOffset) (w := 32) (by omega) (by omega)
  (pk_eq_of_range g.1 g.2).trans (slot_owner hb hj nd)
theorem m_slot_len {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState}
    {j : Nat} (hb : t.Bound L c) (hj : j < t.metas.length) (nd : Nd c t j hj) (hZ : SlotMem L c t z j hj) :
    (z.readU64 (V t c j + ABI.accDataLenOffset)).toNat = (dbData c (t.metas[j]'hj).key).size := by
  have := (slot_bounds hb hj nd).2
  have := addConst (p := V t c j) (c := ABI.accDataLenOffset) (n := 80) rfl (by omega)
  let g := m_ag hb hj nd hZ (p := V t c j + ABI.accDataLenOffset) (w := 8) (by omega) (by omega)
  have h2 := serializeTxWithCpi_default c t.metas t.signers t.ix L.progId ▸
    (serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hj nd).2.2.2.2.2.2.1
  change (t.serialize L c).readU64 (V t c j + ABI.accDataLenOffset) =
    UInt64.ofNat (dbData c (t.metas[j]'hj).key).size at h2
  rw [u64_eq_of_range g.1 g.2, h2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
theorem m_slot_u64 {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState}
    {j : Nat} {off : UInt64} (hb : t.Bound L c) (hj : j < t.metas.length) (nd : Nd c t j hj)
    (hfit : off.toNat + 8 ≤ (dbData c (t.metas[j]'hj).key).size) (hZ : SlotMem L c t z j hj) :
    z.readU64 ((V t c j).dataPtr + off) = dbWord c (t.metas[j]'hj).key off :=
  have := slot_dOff (off := off) hb hj nd (by omega)
  let g := m_ag hb hj nd hZ (p := (V t c j).dataPtr + off) (w := 8) (by omega) (by omega)
  (u64_eq_of_range g.1 g.2).trans (slot_readU64 hb hj nd hfit)
theorem m_slot_u32 {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState}
    {j : Nat} {off : UInt64} (hb : t.Bound L c) (hj : j < t.metas.length) (nd : Nd c t j hj)
    (hfit : off.toNat + 4 ≤ (dbData c (t.metas[j]'hj).key).size) (hZ : SlotMem L c t z j hj) :
    z.readU32 ((V t c j).dataPtr + off) = byteArrayReadU32 (dbData c (t.metas[j]'hj).key) off.toNat :=
  have := slot_dOff (off := off) hb hj nd (by omega)
  let g := m_ag hb hj nd hZ (p := (V t c j).dataPtr + off) (w := 4) (by omega) (by omega)
  (u32_eq_of_range g.1 g.2).trans (slot_readU32 hb hj nd hfit)
theorem m_slot_pk {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState}
    {j : Nat} {off : UInt64} (hb : t.Bound L c) (hj : j < t.metas.length) (nd : Nd c t j hj)
    (hfit : off.toNat + 32 ≤ (dbData c (t.metas[j]'hj).key).size) (hnw : off.toNat + 32 < 2 ^ 64)
    (hZ : SlotMem L c t z j hj) : readPubkey z ((V t c j).dataPtr + off) = dbPubkey c (t.metas[j]'hj).key off :=
  have := slot_dOff (off := off) hb hj nd (by omega)
  let g := m_ag hb hj nd hZ (p := (V t c j).dataPtr + off) (w := 32) (by omega) (by omega)
  (pk_eq_of_range g.1 g.2).trans (slot_readPubkey hb hj nd hfit hnw)
theorem writable_of_priv {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {z : SvmState}
    {j : Nat} {k : Pubkey} (hb : t.Bound L c) (hj : j < t.metas.length) (hk : (t.metas[j]'hj).key = k)
    (nd : Nd c t j hj) (hPriv : z.callerSlotPrivileges = (t.serialize L c).callerSlotPrivileges)
    (hW : SplTokenSpecs.accCallerWritable z (V t c j) = true) : metaIsWritable t.metas k = true := by
  rw [RewardDbTxn.serialize, serializeTxWithCpi_default c t.metas t.signers t.ix L.progId] at hPriv
  exact hk ▸ (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c t.metas t.signers
    t.ix L.progId hb.bounds hPriv hj nd).mp hW
theorem commit_bal {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {u : SvmState}
    {W : Mask} {j : Nat} {k : Pubkey} (hb : t.Bound L c) (hLoc : Local t c u W)
    (hj : j < t.metas.length) (hk : (t.metas[j]'hj).key = k) (nd : Nd c t j hj)
    (hw : metaIsWritable t.metas k = true) (hSz : (dbData c k).size = 165) :
    bal (commitTx c t.metas t.signers u) k = (u.readU64 ((V t c j).dataPtr + 64)).toNat := by
  unfold bal N
  rw [AbstractRewardDbLocal.commit_dbWord hb hj hk nd hw
    (hLoc k (V t c j) ⟨j, hj, hk, nd, rfl⟩ hw).2.1 (hSz ▸ by decide)]
end Percolator.Verify.AbstractRewardDbCpiInv
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbCpiInv."
