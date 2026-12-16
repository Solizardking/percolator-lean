import Percolator.Verify.PromiseVaultDelayedExitFwdPfl

/-!
# PercolatorVault exit queue, forward (#200 G3): `WithdrawVault` guard facts

What a zero-payout `WithdrawVault` of the queued request checks, as facts of the serialized transaction
(`WdEntry`: parse, markers, key pins) and of the chain (`WdReads`: field reads, arithmetic guards, `ix_past`).
-/

namespace Percolator.Verify.PromiseVaultDelayedExitFwd

open LeanSVM LeanSVM.Verify MathSpecs
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator.PercolatorVault

variable {pid vault receipt owner destTok dex pfl auth mint dexVault tokProg perc : Pubkey} {c : Chain} {ix : ByteArray}
  (S : LocalTxSetup c (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc) [owner] ix pid)

local notation "Mk" S:max k:max => (SvmState.readU8 (TxSlotBundle.sPre (LocalTxSetup.slots S))
  (TxSlotBundle.slotPtr (LocalTxSetup.slots S) k) == ABI.nonDupMarker) = true

/-- Account bytes a partial burn has written when it reaches the exit queue: vault data, receipt `shares` and
    receipt `[128, 152)`. The pending request at offset 88 is outside. -/
def burnW (rData vData x : Ptr) : Prop :=
  inSpan (vData + 0) 304 x ∨ inSpan (rData + 72) 8 x ∨ inSpan (rData + 128) 24 x

/-- With no initial margin the live-spot alignment check is a no-op. -/
theorem fwd_spot {vData mCtx : Ptr} {pflp perc : AccountView} {wd : Bool} {s : SvmState}
    (h : s.readU64 (AccountView.dataPtr pflp + PflOff.totalIm) = 0) :
    TxForward.TxExecState (fun _ => False) (pvCheckDepositSpotAligned vData pflp perc mCtx wd) s () s := by
  apply TxForward.fwd_of_eq
  unfold pvCheckDepositSpotAligned
  simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, h]
  rfl

/-- Serialized-prefix facts of a `WithdrawVault`: parse and cursors, markers, owner writability, key pins. -/
structure WdEntry : Prop where
  hp : TxForward.TxExecState (fun _ => False) (Input.parseIxOnly ACC_MEM_LO) S.slots.sPre
    (UInt64.ofNat (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc).length, S.slots.slotPtr 0,
      TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) S.slots.sPre
  c1 : Cur S S.slots.sPre 0 1
  c2 : Cur S S.slots.sPre 1 2
  c3 : Cur S S.slots.sPre 2 3
  c4 : Cur S S.slots.sPre 3 4
  c5 : Cur S S.slots.sPre 4 5
  c6 : Cur S S.slots.sPre 5 6
  c7 : Cur S S.slots.sPre 6 7
  c8 : Cur S S.slots.sPre 7 8
  c9 : Cur S S.slots.sPre 8 9
  c10 : Cur S S.slots.sPre 9 10
  g0 : (decide (UInt64.ofNat (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc).length ≥ 11) &&
    decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 9)) = true
  m0 : Mk S 0
  m1 : Mk S 1
  m2 : Mk S 2
  m3 : Mk S 3
  m4 : Mk S 4
  m5 : Mk S 5
  m6 : Mk S 6
  m7 : Mk S 7
  m8 : Mk S 8
  m9 : Mk S 9
  m10 : Mk S 10
  oW : (S.slots.sPre.readU8 (S.slots.slotPtr 2 + ABI.accIsWritableOffset) != 0) = true
  al : (!decide (readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1)) =
    readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 2)))) = true
  percK : decide (readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 10)) =
    readPubkey S.slots.sPre ((vd S) + PvOff.percProg)) = true
  dexK : decide (readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 4)) =
    readPubkey S.slots.sPre ((vd S) + PvOff.dex)) = true
  tokOk : TxForward.TxExecState (fun _ => False) (checkSplTokenProg (S.slots.slotPtr 9)) S.slots.sPre ()
    S.slots.sPre

theorem wdEntry (R : Receipt pid vault receipt owner c)
    (N : FlatNav vault pfl perc c) (dexKey : pk (c.acctOrEmpty vault) 40 = dex)
    (tok : tokProg = splTokenProgId ∨ tokProg = splToken2022ProgId) (len : 9 ≤ ix.size) : WdEntry S := by
  have fv := S.facts 0 slot!
  have fr := S.facts 1 slot!
  have fo := S.facts 2 slot!
  have vfit := fun (n : Nat) (h : n ≤ 304) => (show (S.slots.acct ⟨0, slot!⟩).data.size = 304 from R.vSize) ▸ h
  have hp := TxForward.fwd_parseIxOnly S.slots
  have c1 : Cur S S.slots.sPre 0 1 := TxForward.fwd_nextCursor S.slots (i := 0) slot!
  have c2 : Cur S S.slots.sPre 1 2 := TxForward.fwd_nextCursor S.slots (i := 1) slot!
  have c3 : Cur S S.slots.sPre 2 3 := TxForward.fwd_nextCursor S.slots (i := 2) slot!
  have c4 : Cur S S.slots.sPre 3 4 := TxForward.fwd_nextCursor S.slots (i := 3) slot!
  have c5 : Cur S S.slots.sPre 4 5 := TxForward.fwd_nextCursor S.slots (i := 4) slot!
  have c6 : Cur S S.slots.sPre 5 6 := TxForward.fwd_nextCursor S.slots (i := 5) slot!
  have c7 : Cur S S.slots.sPre 6 7 := TxForward.fwd_nextCursor S.slots (i := 6) slot!
  have c8 : Cur S S.slots.sPre 7 8 := TxForward.fwd_nextCursor S.slots (i := 7) slot!
  have c9 : Cur S S.slots.sPre 8 9 := TxForward.fwd_nextCursor S.slots (i := 8) slot!
  have c10 : Cur S S.slots.sPre 9 10 := TxForward.fwd_nextCursor S.slots (i := 9) slot!
  have g0 : (decide (UInt64.ofNat (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc).length ≥
      11) && decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 9)) = true :=
    Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ len))⟩
  have mk := fun (k : Nat) (h : k < (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc).length) =>
    (beq_iff_eq.mpr (S.facts k h).marker : (S.slots.sPre.readU8 (S.slots.slotPtr k) == ABI.nonDupMarker) = true)
  have oW := bne_iff_ne.mpr (fo.writable_ne (S.metaWritable ⟨2, slot!⟩ rfl))
  have ne : receipt ≠ owner := S.key_ne (i := ⟨1, slot!⟩) (j := ⟨2, slot!⟩) (Fin.ne_of_val_ne (show 1 ≠ 2 by decide))
  have al : (!decide (readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1)) =
      readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 2)))) = true := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    exact fun h => ne ((fr.key.symm.trans h).trans fo.key)
  have percK : decide (readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 10)) =
      readPubkey S.slots.sPre ((vd S) + PvOff.percProg)) = true :=
    decide_eq_true ((S.facts 10 slot!).key.trans ((fv.readPubkey 8 (vfit _ (by decide))).trans N.percKey).symm)
  have dexK : decide (readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 4)) =
      readPubkey S.slots.sPre ((vd S) + PvOff.dex)) = true :=
    decide_eq_true ((S.facts 4 slot!).key.trans ((fv.readPubkey 40 (vfit _ (by decide))).trans dexKey).symm)
  have tokOk : TxForward.TxExecState (fun _ => False) (checkSplTokenProg (S.slots.slotPtr 9)) S.slots.sPre ()
      S.slots.sPre := TxForward.fwd_of_eq ((Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mpr
    ⟨rfl, tok.imp (S.facts 9 slot!).key.trans (S.facts 9 slot!).key.trans⟩)
  exact ⟨hp, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, g0, mk 0 slot!, mk 1 slot!, mk 2 slot!, mk 3 slot!, mk 4 slot!,
    mk 5 slot!, mk 6 slot!, mk 7 slot!, mk 8 slot!, mk 9 slot!, mk 10 slot!, oW, al, percK, dexK, tokOk⟩

/-- The instruction buffer is a valid span, and it lies past the vault's data. -/
theorem ix_past {ow : Bool} {tail : List TxAccMeta}
    (S : LocalTxSetup c (exitMetas vault receipt owner ow tail) [owner] ix pid)
    (R : Receipt pid vault receipt owner c) :
    SpanValid (TxBuilderAuto.ixSlice S.slots).ptr (UInt64.ofNat ix.size) ∧
    ∀ off w p n x : UInt64, off.toNat + w.toNat ≤ ix.size → p.toNat + n.toNat ≤ 304 →
      inSpan ((TxBuilderAuto.ixSlice S.slots).ptr + off) w x → ¬ inSpan ((vd S) + p) n x := by
  have hj : 0 < (exitMetas vault receipt owner ow tail).length := slot!
  have hs : 0 < S.slots.specs.length := (txAccSpecs_length c (exitMetas vault receipt owner ow tail) [owner]).symm ▸ hj
  have bound : ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 + ix.size + 32 < 2 ^ 64 := S.slots.hB.2.2
  have after : (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs :=
    S.slots.validInput.accPtr_toNat (Nat.le_refl _)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have ptr : (TxBuilderAuto.ixSlice S.slots).ptr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 := by
    change (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat = _
    rw [u64_add_toNat_noWrap (by omega), after, h8]
  have p0 : (S.slots.slotPtr 0).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat S.slots.specs 0 :=
    S.slots.validInput.accPtr_toNat (Nat.zero_le _)
  have nd := S.slots.hNonDup ⟨0, hj⟩ (S.nonDup _)
  have dl := (txAccSpecs_nonDup_fields c (exitMetas vault receipt owner ow tail) [owner] hj nd).2.2.2.2.2.2
  have st := accOffsetNat_add_stride_le_total hs
  have lo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have dlN : (S.slots.specs[0]'hs).dataLen.toNat = 304 := by
    rw [show (S.slots.specs[0]'hs).dataLen = UInt64.ofNat 304 from dl.trans (congrArg UInt64.ofNat R.vSize)]
    rfl
  have ge := LinkedCpiAuto.spec_stride_ge_data (spec := S.slots.specs[0]'hs) nd (by
    rw [dlN]
    decide)
  have vdN : (vd S).toNat = (S.slots.slotPtr 0).toNat + 88 := u64_add_toNat_noWrap (b := ABI.accDataOffset) (by
    change _ + 88 < _
    omega)
  have ixN : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  intro off w p n x ho hp hx hv
  have a := u64_add_toNat_noWrap (a := (TxBuilderAuto.ixSlice S.slots).ptr) (b := off) (by omega)
  have b := u64_add_toNat_noWrap (a := vd S) (b := p) (by omega)
  unfold inSpan at hx hv
  omega

/-- Chain-level facts of a zero-payout `WithdrawVault` of the queued request `burn = ix[1..9]`: the fields it reads
    (`r*`: receipt, `v*`: vault) and its arithmetic guards. -/
structure WdReads : Prop where
  hslot : S.slots.sPre.slot = c.slot
  ixSpan : SpanValid (TxBuilderAuto.ixSlice S.slots).ptr (TxBuilderAuto.ixSlice S.slots).len
  ixFit : (1 : UInt64).toNat + 8 ≤ (TxBuilderAuto.ixSlice S.slots).len.toNat
  xw : S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = byteArrayReadU64 ix 1
  r80 : S.slots.sPre.readU64 ((rd S) + PvRecOff.lastDepositSlot) = u64 (c.acctOrEmpty receipt) 80
  r88 : S.slots.sPre.readU64 ((rd S) + PvRecOff.pendingWithdrawShares) = byteArrayReadU64 ix 1
  v136 : S.slots.sPre.readU64 ((vd S) + PvOff.lockupSlots) = u64 (c.acctOrEmpty vault) 136
  v296 : S.slots.sPre.readU64 ((vd S) + PvOff.totalPendingShares) = u64 (c.acctOrEmpty vault) 296
  pflF : ∀ (t : SvmState) (W : Ptr → Prop), MemStackOr S.slots.sPre t W → (∀ x, W x → dataW (rd S) (vd S) x) →
    PflAt S 5 10 pfl t
  addL : (u64 (c.acctOrEmpty receipt) 80).toNat + (u64 (c.acctOrEmpty vault) 136).toNat < 2 ^ 64
  subP : (byteArrayReadU64 ix 1).toNat ≤ (u64 (c.acctOrEmpty vault) 296).toNat
  v72 : readPubkey S.slots.sPre ((vd S) + PvOff.vaultPortfolio) = pfl
  r72 : S.slots.sPre.readU64 ((rd S) + PvRecOff.shares) = u64 (c.acctOrEmpty receipt) 72
  v152 : S.slots.sPre.readU64 ((vd S) + PvOff.totalShares) = u64 (c.acctOrEmpty vault) 152
  n11 : ¬ (UInt64.ofNat (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc).length > 11)
  roomB : StackRoom S.slots.sPre 128
  v264 : S.slots.sPre.readU64 ((vd S) + PvOff.withdrawDelaySlots) = u64 (c.acctOrEmpty vault) 264
  r96 : S.slots.sPre.readU64 ((rd S) + PvRecOff.withdrawUnlockSlot) = u64 (c.acctOrEmpty receipt) 96
  r120 : S.slots.sPre.readU64 ((rd S) + PvRecOff.exitCapPayout) = u64 (c.acctOrEmpty receipt) 120
  dpos : u64 (c.acctOrEmpty vault) 264 > 0
  nf : (u64 (c.acctOrEmpty pfl) 88).toNat + (u64 (c.acctOrEmpty pfl) 16).toNat < 2 ^ 64
  remNe : ¬ (u64 (c.acctOrEmpty receipt) 72 - byteArrayReadU64 ix 1 == 0) = true
  posD : decide (byteArrayReadU64 ix 1 > 0) = true
  leD : decide (byteArrayReadU64 ix 1 ≤ byteArrayReadU64 ix 1) = true
  bz : byteArrayReadU64 ix 1 ≠ 0
  capQ : floorMulDiv (byteArrayReadU64 ix 1).toNat (u64 (c.acctOrEmpty receipt) 120).toNat
    (byteArrayReadU64 ix 1).toNat < 2 ^ 64
  nGe : decide (UInt64.ofNat (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc).length ≥
    11 + (UInt64.ofNat (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc).length - 11)) = true
  hd : u64 (c.acctOrEmpty vault) 152 ≠ 0
  hq : floorMulDiv (byteArrayReadU64 ix 1).toNat (u64 (c.acctOrEmpty pfl) 88 + u64 (c.acctOrEmpty pfl) 16).toNat
    (u64 (c.acctOrEmpty vault) 152).toNat < 2 ^ 64
  ixOut : ∀ off w p n x : UInt64, off.toNat + w.toNat ≤ ix.size → p.toNat + n.toNat ≤ 304 →
    inSpan ((TxBuilderAuto.ixSlice S.slots).ptr + off) w x → ¬ inSpan ((vd S) + p) n x
  guard : (decide (byteArrayReadU64 ix 1 > 0) && decide (byteArrayReadU64 ix 1 ≤ u64 (c.acctOrEmpty receipt) 72) &&
    decide (u64 (c.acctOrEmpty receipt) 72 ≤ u64 (c.acctOrEmpty vault) 152) &&
    decide (u64 (c.acctOrEmpty vault) 152 - byteArrayReadU64 ix 1 ≥ DEAD_PV_SHARES)) = true

theorem wdReads (R : Receipt pid vault receipt owner c)
    (N : FlatNav vault pfl perc c) (len : 9 ≤ ix.size) (pos : 0 < byteArrayReadU64 ix 1)
    (part : byteArrayReadU64 ix 1 < u64 (c.acctOrEmpty receipt) 72)
    (tot : u64 (c.acctOrEmpty receipt) 72 ≤ u64 (c.acctOrEmpty vault) 152)
    (dead : DEAD_PV_SHARES ≤ u64 (c.acctOrEmpty vault) 152 - byteArrayReadU64 ix 1)
    (queued : u64 (c.acctOrEmpty receipt) 88 = byteArrayReadU64 ix 1)
    (pend : u64 (c.acctOrEmpty receipt) 88 ≤ u64 (c.acctOrEmpty vault) 296)
    (lock : (u64 (c.acctOrEmpty receipt) 80).toNat + (u64 (c.acctOrEmpty vault) 136).toNat ≤ c.slot.toNat)
    (delay : 0 < u64 (c.acctOrEmpty vault) 264)
    (dust : (byteArrayReadU64 ix 1).toNat * (u64 (c.acctOrEmpty pfl) 88 + u64 (c.acctOrEmpty pfl) 16).toNat /
      (u64 (c.acctOrEmpty vault) 152).toNat = 0) : WdReads S := by
  have fv := S.facts 0 slot!
  have fr := S.facts 1 slot!
  have vfit := fun (n : Nat) (h : n ≤ 304) => (show (S.slots.acct ⟨0, slot!⟩).data.size = 304 from R.vSize) ▸ h
  have rfit := fun (n : Nat) (h : n ≤ 152) => (show (S.slots.acct ⟨1, slot!⟩).data.size = 152 from R.rSize) ▸ h
  have hslot : S.slots.sPre.slot = c.slot := rfl
  have ixSpan : SpanValid (TxBuilderAuto.ixSlice S.slots).ptr (TxBuilderAuto.ixSlice S.slots).len := (ix_past S R).1
  have ixFit : (1 : UInt64).toNat + 8 ≤ (TxBuilderAuto.ixSlice S.slots).len.toNat := by
    rw [S.ixLen]
    exact len
  have xw : S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = byteArrayReadU64 ix 1 := S.ixWord 1 len
  have r80 : S.slots.sPre.readU64 ((rd S) + PvRecOff.lastDepositSlot) = u64 (c.acctOrEmpty receipt) 80 :=
    fr.readU64 PvRecOff.lastDepositSlot (rfit _ (by decide))
  have r88 : S.slots.sPre.readU64 ((rd S) + PvRecOff.pendingWithdrawShares) = byteArrayReadU64 ix 1 :=
    (fr.readU64 PvRecOff.pendingWithdrawShares (rfit _ (by decide))).trans queued
  have v136 : S.slots.sPre.readU64 ((vd S) + PvOff.lockupSlots) = u64 (c.acctOrEmpty vault) 136 :=
    fv.readU64 PvOff.lockupSlots (vfit _ (by decide))
  have v296 : S.slots.sPre.readU64 ((vd S) + PvOff.totalPendingShares) = u64 (c.acctOrEmpty vault) 296 :=
    fv.readU64 PvOff.totalPendingShares (vfit _ (by decide))
  have pflF := fun (t : SvmState) (W : Ptr → Prop) (acc : MemStackOr S.slots.sPre t W)
      (hW : ∀ x, W x → dataW (rd S) (vd S) x) =>
    pflAt S R N (ip := 5) (iq := 10) slot! slot! rfl rfl (by decide) (by decide) (by decide) (by decide) acc hW
  have addL : (u64 (c.acctOrEmpty receipt) 80).toNat + (u64 (c.acctOrEmpty vault) 136).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt lock (UInt64.toNat_lt _)
  have subP : (byteArrayReadU64 ix 1).toNat ≤ (u64 (c.acctOrEmpty vault) 296).toNat :=
    UInt64.le_iff_toNat_le.mp (queued ▸ pend)
  have v72 : readPubkey S.slots.sPre ((vd S) + PvOff.vaultPortfolio) = pfl :=
    (fv.readPubkey 72 (vfit _ (by decide))).trans N.pflKey
  have r72 : S.slots.sPre.readU64 ((rd S) + PvRecOff.shares) = u64 (c.acctOrEmpty receipt) 72 :=
    fr.readU64 PvRecOff.shares (rfit _ (by decide))
  have v152 : S.slots.sPre.readU64 ((vd S) + PvOff.totalShares) = u64 (c.acctOrEmpty vault) 152 :=
    fv.readU64 PvOff.totalShares (vfit _ (by decide))
  have n11 : ¬ (UInt64.ofNat (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc).length >
      11) := by
    change ¬ (UInt64.ofNat 11 > 11)
    decide
  have roomB : StackRoom S.slots.sPre 128 := S.room (by decide)
  have v264 : S.slots.sPre.readU64 ((vd S) + PvOff.withdrawDelaySlots) = u64 (c.acctOrEmpty vault) 264 :=
    fv.readU64 PvOff.withdrawDelaySlots (vfit _ (by decide))
  have r96 : S.slots.sPre.readU64 ((rd S) + PvRecOff.withdrawUnlockSlot) = u64 (c.acctOrEmpty receipt) 96 :=
    fr.readU64 PvRecOff.withdrawUnlockSlot (rfit _ (by decide))
  have r120 : S.slots.sPre.readU64 ((rd S) + PvRecOff.exitCapPayout) = u64 (c.acctOrEmpty receipt) 120 :=
    fr.readU64 PvRecOff.exitCapPayout (rfit _ (by decide))
  have dpos : u64 (c.acctOrEmpty vault) 264 > 0 := delay
  have nf := N.fits
  have remNe : ¬ (u64 (c.acctOrEmpty receipt) 72 - byteArrayReadU64 ix 1 == 0) = true := fun h => by
    have e := congrArg UInt64.toNat (beq_iff_eq.mp h)
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt part)] at e
    have l := UInt64.lt_iff_toNat_lt.mp part
    change _ = 0 at e
    omega
  have posD : decide (byteArrayReadU64 ix 1 > 0) = true := decide_eq_true pos
  have leD : decide (byteArrayReadU64 ix 1 ≤ byteArrayReadU64 ix 1) = true := decide_eq_true (UInt64.le_refl _)
  have bz : byteArrayReadU64 ix 1 ≠ 0 := fun h => UInt64.lt_irrefl 0 (h ▸ pos)
  have capQ : floorMulDiv (byteArrayReadU64 ix 1).toNat (u64 (c.acctOrEmpty receipt) 120).toNat
      (byteArrayReadU64 ix 1).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.le_refl _)) (UInt64.toNat_lt _)
  have nGe : decide (UInt64.ofNat (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc).length ≥
      11 + (UInt64.ofNat (M11 vault receipt owner destTok dex pfl auth mint dexVault tokProg perc).length - 11)) =
      true := by
    change decide (UInt64.ofNat 11 ≥ 11 + (UInt64.ofNat 11 - 11)) = true
    decide
  have hd : u64 (c.acctOrEmpty vault) 152 ≠ 0 := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
    (UInt64.lt_iff_toNat_lt.mp pos) (h ▸ UInt64.le_iff_toNat_le.mp (UInt64.le_trans (UInt64.le_of_lt part) tot)))
  have hq : floorMulDiv (byteArrayReadU64 ix 1).toNat (u64 (c.acctOrEmpty pfl) 88 + u64 (c.acctOrEmpty pfl) 16).toNat
      (u64 (c.acctOrEmpty vault) 152).toNat < 2 ^ 64 := (show floorMulDiv _ _ _ = 0 from dust) ▸ (by decide)
  have ixOut := (ix_past S R).2
  have guard : (decide (byteArrayReadU64 ix 1 > 0) && decide (byteArrayReadU64 ix 1 ≤ u64 (c.acctOrEmpty receipt) 72) &&
      decide (u64 (c.acctOrEmpty receipt) 72 ≤ u64 (c.acctOrEmpty vault) 152) &&
      decide (u64 (c.acctOrEmpty vault) 152 - byteArrayReadU64 ix 1 ≥ DEAD_PV_SHARES)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨pos, UInt64.le_of_lt part⟩, tot⟩, dead⟩
  exact ⟨hslot, ixSpan, ixFit, xw, r80, r88, v136, v296, pflF, addL, subP, v72, r72, v152, n11, roomB, v264, r96,
    r120, dpos, nf, remNe, posD, leD, bz, capQ, nGe, hd, hq, ixOut, guard⟩

end Percolator.Verify.PromiseVaultDelayedExitFwd

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseVaultDelayedExitFwd."
