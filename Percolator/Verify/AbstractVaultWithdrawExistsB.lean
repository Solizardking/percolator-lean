import Percolator.Verify.AbstractVaultWithdrawExistsA
namespace Percolator.Verify.AbstractVaultWithdrawExists
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI
open Percolator.Verify.AbstractReduceOnlySeq
theorem fresh_flat (vData mCtx curSlot : Ptr) (vaultPfl percProg : AccountView) (mode : UInt8) (s : SvmState)
    (k1 : readPubkey s (AccountView.keyPtr vaultPfl) = readPubkey s (vData + PvOff.vaultPortfolio))
    (k2 : readPubkey s (AccountView.ownerPtr vaultPfl) = readPubkey s (AccountView.keyPtr percProg))
    (k3 : s.readU64 (vaultPfl + ABI.accDataLenOffset) = PflOff.size)
    (k4 : s.readU32 (AccountView.dataPtr vaultPfl + PflOff.magic) = MAGIC_PORTFOLIO)
    (inact : ∀ j : UInt64, j.toNat < 8 →
      s.readU8 (AccountView.dataPtr vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.active) = 0)
    (fit : (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital)).toNat +
      (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64) :
    loadFreshPvNav vData vaultPfl percProg mCtx curSlot mode s = .ok
      (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital) +
        s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm),
       s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital) +
        s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm) + 0) s := by
  unfold loadFreshPvNav
  have sc := scan_flat (AccountView.dataPtr vaultPfl) mCtx curSlot mode s 0 0 (fun j _ hj => inact j hj)
  have k3' : (s.readU64 (vaultPfl + ABI.accDataLenOffset) == PflOff.size) = true := beq_iff_eq.mpr k3
  have k4' : (s.readU32 (AccountView.dataPtr vaultPfl + PflOff.magic) == MAGIC_PORTFOLIO) = true := beq_iff_eq.mpr k4
  svm_fwd using [fwd_of_eq sc]
theorem gate_zero (a : Accs) (w : SvmState)
    (fit : (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital)).toNat +
      (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64) :
    hwGate a 0 w = .ok () w := by
  unfold hwGate pvRequireExitGate
  have p : (((0 : UInt64) == 0 || w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) == 0) ||
      decide (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) ≤
        (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital) +
          w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)) / 5)) = true := by simp
  svm_fwd
theorem cpi_zero (a : Accs) (mk nm : UInt64) (w : SvmState)
    (fit : (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital)).toNat +
      (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64) :
    hwCpi a 0 mk nm w = .ok () w := by
  unfold hwCpi
  svm_fwd using [fwd_of_eq (gate_zero a w fit)]
theorem zw_ok (base : UInt64) : ∀ (k : Nat) (off n : UInt64) (s : SvmState), n.toNat = k →
    ∃ t, zeroWords base off n s = .ok () t := by
  intro k
  induction k with
  | zero =>
    intro off n s hn
    obtain rfl : n = 0 := UInt64.toNat_inj.mp hn
    refine ⟨s, ?_⟩
    rw [zeroWords]
    rfl
  | succ k ih =>
    intro off n s hn
    obtain ⟨hne, hsub⟩ := u64_pred_toNat hn
    rw [zeroWords]
    simp only [hne, Bool.false_eq_true, ↓reduceDIte, storeU64, rawStoreU64, Bind.bind, SolanaM.bind]
    exact ih _ _ _ hsub
theorem fr32 {w t : SvmState} {W : Ptr → Prop} (hF : MemStackOr w t W) {a : Ptr} (v : UInt32)
    (hnw : a.toNat + 4 ≤ 2 ^ 64) (hsub : ∀ x, inSpan a 4 x → W x) : MemStackOr w (t.writeU32 a v) W :=
  (hF.trans (CpiBufAuto.memStackOr_writeU32 v hnw)).weaken fun x hx => hx.elim id (hsub x)
theorem fr64 {w t : SvmState} {W : Ptr → Prop} (hF : MemStackOr w t W) {a : Ptr} (v : UInt64)
    (hnw : a.toNat + 8 ≤ 2 ^ 64) (hsub : ∀ x, inSpan a 8 x → W x) : MemStackOr w (t.writeU64 a v) W :=
  (hF.trans (CpiBufAuto.memStackOr_writeU64 v hnw)).weaken fun x hx => hx.elim id (hsub x)
theorem apply_full_ext (receipt owner : AccountView) (burn : UInt64) (w : SvmState)
    (mR : CpiBufAuto.inAccMem (AccountView.dataPtr receipt) PvRecOff.size.toNat)
    (mHr : CpiBufAuto.inAccMem receipt 88) (mHo : CpiBufAuto.inAccMem owner 88)
    (d1 : spansDisjoint receipt 240 owner 88)
    (fit : (w.readU64 (owner + ABI.accLamportsOffset)).toNat +
      (w.readU64 (receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64) :
    ∃ u, pvApplyWithdrawReceipt receipt owner 0 burn w = .ok () u ∧
      MemStackOr w u (fun x => inSpan receipt 240 x ∨ inSpan owner 88 x) ∧
      u.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) = MAGIC_CLOSED ∧
      u.readU64 (owner + ABI.accLamportsOffset) =
        w.readU64 (owner + ABI.accLamportsOffset) + w.readU64 (receipt + ABI.accLamportsOffset) ∧
      u.readU64 (receipt + ABI.accLamportsOffset) = 0 ∧
      ∀ off : UInt64, 88 ≤ off.toNat → off.toNat + 8 ≤ 128 →
        u.readU64 (AccountView.dataPtr receipt + off) = 0 := by
  have ⟨hr1, hr2⟩ := mHr
  have ⟨ho1, ho2⟩ := mHo
  have ⟨mr1, mr2⟩ := mR
  unfold pvApplyWithdrawReceipt
  simp only [beq_self_eq_true, ↓reduceIte]
  have eS : PvRecOff.size.toNat = 152 := rfl
  obtain ⟨t1, h1⟩ := zw_ok (AccountView.dataPtr receipt) (PvRecOff.size >>> 3).toNat 0 (PvRecOff.size >>> 3) w rfl
  have zSpec := zeroWords_span (sz := PvRecOff.size) mR (by decide) h1
  have f1 : MemStackOr w t1 (fun x => inSpan (AccountView.dataPtr receipt) PvRecOff.size x) :=
    fun x hx => zSpec.2.1 x fun h => hx (Or.inr h)
  have mMag := CpiBufAuto.inAccMem_sub mR (off := PvRecOff.magic) (w := 4) (by decide)
  have hl := CpiBufAuto.inAccMem_hdr_lamports mHr
  have ho := CpiBufAuto.inAccMem_hdr_lamports mHo
  let t2 := t1.writeU32 (AccountView.dataPtr receipt + PvRecOff.magic) MAGIC_CLOSED
  have c2 := (fwd_storeU32 (AccountView.dataPtr receipt) PvRecOff.magic MAGIC_CLOSED t1 mMag.noWrap).run
  have f12 := CpiBufAuto.memStackOr_writeU32 (s := t1) MAGIC_CLOSED mMag.noWrap
  have f2 : MemStackOr w t2 (fun x => inSpan (AccountView.dataPtr receipt) PvRecOff.size x) :=
    fr32 f1 _ mMag.noWrap fun x hx => by
      simp only [inSpan, UInt64.toNat_add, PvRecOff.magic, PvRecOff.size, UInt64.reduceToNat] at hx ⊢
      omega
  have hL1 : t2.readU64 (receipt + ABI.accLamportsOffset) = w.readU64 (receipt + ABI.accLamportsOffset) :=
    CpiBufAuto.readU64_outside_writes f2 hl fun x hx hw => by
      simp only [inSpan, AccountView.dataPtr, UInt64.toNat_add, ABI.accLamportsOffset, ABI.accDataOffset,
        PvRecOff.size, UInt64.reduceToNat] at hx hw
      omega
  have hL2 : t2.readU64 (owner + ABI.accLamportsOffset) = w.readU64 (owner + ABI.accLamportsOffset) :=
    CpiBufAuto.readU64_outside_writes f2 ho fun x hx hw => by
      simp only [spansDisjoint, inSpan, AccountView.dataPtr, UInt64.toNat_add, ABI.accLamportsOffset,
        ABI.accDataOffset, PvRecOff.size, UInt64.reduceToNat] at d1 hx hw
      omega
  let sumL := w.readU64 (owner + ABI.accLamportsOffset) + w.readU64 (receipt + ABI.accLamportsOffset)
  let t3 := t2.writeU64 (owner + ABI.accLamportsOffset) sumL
  let t4 := t3.writeU64 (receipt + ABI.accLamportsOffset) 0
  have c3 := (fwd_rawStoreU64 (owner + ABI.accLamportsOffset) sumL t2 ho.noWrap).run
  have c4 := (fwd_rawStoreU64 (receipt + ABI.accLamportsOffset) 0 t3 hl.noWrap).run
  have f23 := CpiBufAuto.memStackOr_writeU64 (s := t2) sumL ho.noWrap
  have f34 := CpiBufAuto.memStackOr_writeU64 (s := t3) 0 hl.noWrap
  have hRun : (zeroWords (AccountView.dataPtr receipt) 0 (PvRecOff.size >>> 3) >>= fun _ =>
      storeU32 (AccountView.dataPtr receipt) PvRecOff.magic MAGIC_CLOSED >>= fun _ =>
      AccountView.lamports receipt >>= fun recLam => AccountView.lamports owner >>= fun ownLam =>
      checkedAdd64 ownLam recLam >>= fun newOwnLam =>
      AccountView.setLamports owner newOwnLam >>= fun _ => AccountView.setLamports receipt 0) w = .ok () t4 := by
    have hAdd : checkedAdd64 (t2.readU64 (owner + ABI.accLamportsOffset))
        (t2.readU64 (receipt + ABI.accLamportsOffset)) t2 = .ok sumL t2 := by
      rw [hL2, hL1]
      exact checkedAdd64_succeeds _ _ t2 fit
    exact (bind_ok_iff ..).mpr ⟨(), t1, h1, (bind_ok_iff ..).mpr ⟨(), t2, c2,
      (bind_ok_iff ..).mpr ⟨_, t2, rfl, (bind_ok_iff ..).mpr ⟨_, t2, rfl,
        (bind_ok_iff ..).mpr ⟨sumL, t2, hAdd, (bind_ok_iff ..).mpr ⟨(), t3, c3, c4⟩⟩⟩⟩⟩⟩
  refine ⟨t4, hRun, ((f2.trans f23).trans f34).weaken fun x hx => by
      simp only [inSpan, AccountView.dataPtr, UInt64.toNat_add, ABI.accLamportsOffset, ABI.accDataOffset,
        PvRecOff.size, UInt64.reduceToNat] at hx ⊢
      omega,
    (CpiBufAuto.readU32_outside_writes (f23.trans f34) mMag fun x hx hw => by
      simp only [spansDisjoint, inSpan, AccountView.dataPtr, UInt64.toNat_add, ABI.accLamportsOffset,
        ABI.accDataOffset, PvRecOff.magic, UInt64.reduceToNat] at d1 hx hw
      omega).trans (readU32_writeU32_same _ _ _),
    (CpiBufAuto.readU64_outside_writes f34 ho fun x hx hw => by
      simp only [spansDisjoint, inSpan, UInt64.toNat_add, ABI.accLamportsOffset, UInt64.reduceToNat] at d1 hx hw
      omega).trans (SvmState.readU64_writeU64_same _ _ _),
    SvmState.readU64_writeU64_same _ _ _, fun off hlo hhi => ?_⟩
  have mOff := CpiBufAuto.inAccMem_sub mR (off := off) (w := 8) (by omega)
  have aOff := CpiBufAuto.inAccMem.add_toNat mR (off := off) (by omega)
  have aDat := CpiBufAuto.inAccMem.add_toNat mHr (off := ABI.accDataOffset) (by decide)
  have eOff : (AccountView.dataPtr receipt + off).toNat = receipt.toNat + 88 + off.toNat := by
    rw [aOff]
    change (receipt + ABI.accDataOffset).toNat + off.toNat = _
    rw [aDat]
    rfl
  rw [CpiBufAuto.readU64_outside_writes (f12.trans (f23.trans f34)) mOff fun x hx hw => by
    unfold inSpan at hx
    rw [eOff] at hx
    simp only [spansDisjoint, inSpan, AccountView.dataPtr, UInt64.toNat_add, ABI.accLamportsOffset,
      ABI.accDataOffset, PvRecOff.magic, UInt64.reduceToNat] at d1 hx hw
    omega]
  exact readU64_zero_of_span mR (by omega) zSpec.1
/-- Offsets of the receipt fields (all `u64`) inside its 152-byte data. -/
theorem rec_offs : PvRecOff.shares.toNat = 72 ∧ PvRecOff.pendingWithdrawShares.toNat = 88 ∧
    PvRecOff.withdrawUnlockSlot.toNat = 96 ∧ PvRecOff.withdrawRequestSlot.toNat = 112 ∧
    PvRecOff.exitCapPayout.toNat = 120 ∧ PvRecOff.minShares.toNat = 128 ∧ PvRecOff.size.toNat = 152 := by
  decide
theorem sub8 {r : Ptr} (mR : CpiBufAuto.inAccMem r 152) {off : UInt64} (h : off.toNat + 8 ≤ 152) :
    ∀ x, inSpan (r + off) 8 x → inSpan r 152 x := by
  intro x hx
  have a := CpiBufAuto.inAccMem.add_toNat mR (off := off) (by omega)
  simp only [inSpan, UInt64.reduceToNat] at hx ⊢
  omega
theorem shares_avoid {r : Ptr} (mR : CpiBufAuto.inAccMem r 152) {off len : UInt64} (hlo : 80 ≤ off.toNat)
    (hhi : off.toNat + len.toNat ≤ 152) :
    CpiBufAuto.Avoids (r + PvRecOff.shares) 8 (fun x => inSpan (r + off) len x) := by
  intro x hx hw
  obtain ⟨o1, -⟩ := rec_offs
  have a := CpiBufAuto.inAccMem.add_toNat mR (off := off) (by omega)
  have b := CpiBufAuto.inAccMem.add_toNat mR (off := PvRecOff.shares) (by omega)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSpan at hx hw
  omega
/-- Footprint of the receipt bookkeeping: the receipt (header and data) and the owner header. -/
def Wb2 (a : Accs) : Ptr → Prop := fun x => inSpan a.receipt 240 x ∨ inSpan a.owner 88 x
/-- Receipt and owner post-state of the bookkeeping: remaining shares, or the closed-receipt rent refund. -/
def RecFactsV (a : Accs) (burn curSh : UInt64) (w u : SvmState) : Prop :=
  (curSh - burn ≠ 0 → u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) = curSh - burn) ∧
  (curSh - burn = 0 → u.readU32 (AccountView.dataPtr a.receipt + PvRecOff.magic) = MAGIC_CLOSED ∧
    u.readU64 (a.owner + ABI.accLamportsOffset) =
      w.readU64 (a.owner + ABI.accLamportsOffset) + w.readU64 (a.receipt + ABI.accLamportsOffset) ∧
    u.readU64 (a.receipt + ABI.accLamportsOffset) = 0)
theorem accrue_ex (rData : Ptr) (cur : UInt64) (w : SvmState) (mR : CpiBufAuto.inAccMem rData 152) :
    ∃ u, accruePvReceipt rData cur w = .ok () u ∧ MemStackOr w u (fun x => inSpan rData 152 x) ∧
      u.stackSp = w.stackSp := by
  unfold accruePvReceipt
  refine seq_ld rfl (seq_ld rfl (seq_ld rfl (seq_ld rfl ?_)))
  have h1 := CpiBufAuto.inAccMem_sub mR (off := PvRecOff.cumShareSlots) (w := 8) (by decide)
  have h2 := CpiBufAuto.inAccMem_sub mR (off := PvRecOff.lastAccrualSlot) (w := 8) (by decide)
  refine seq_u (Q := fun u => MemStackOr w u (fun x => inSpan rData 152 x) ∧ u.stackSp = w.stackSp)
    ⟨_, (fwd_storeU64 rData PvRecOff.cumShareSlots _ w h1.noWrap).run,
      fr64 (MemStackOr.refl w _) _ h1.noWrap (sub8 mR (by decide)), rfl⟩ fun t1 f1 => ?_
  exact ⟨_, (fwd_storeU64 rData PvRecOff.lastAccrualSlot cur t1 h2.noWrap).run,
    fr64 f1.1 _ h2.noWrap (sub8 mR (by decide)), f1.2⟩
/-- Footprint of the share burn: the receipt bookkeeping plus the vault `totalShares` word. -/
def Wb1 (a : Accs) : Ptr → Prop := fun x => Wb2 a x ∨ inSpan (AccountView.dataPtr a.vault + PvOff.totalShares) 8 x
/-- Footprint of the whole prefix before the Core CPI: share burn plus the pending-share word. -/
def Wall (a : Accs) : Ptr → Prop := fun x =>
  Wb1 a x ∨ inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x
/-- What the Core-payment stage may use about the state `u` reached just before `hwCpi`, relative to `w`. -/
structure PreCpi (a : Accs) (burn curSh tot : UInt64) (W : Ptr → Prop) (k : Nat) (w u : SvmState) : Prop where
  frame : MemStackOr w u W
  plain : Plain w u
  step : StackStep w u k
  tot : u.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) = tot - burn
  rcf : RecFactsV a burn curSh w u
/-- Arithmetic closer for span avoidance goals over the vault account layout. -/
macro "avoid_tac" : tactic => `(tactic| (
  intro x hx hw
  simp only [inSpan, Wall, Wb1, Wb2, AccountView.dataPtr, UInt64.toNat_add, ABI.accLamportsOffset, ABI.accDataOffset,
    PflOff.capital, PflOff.totalLockedMm, PflOff.size, PortfolioHeader.capitalOff, PortfolioHeader.totalLockedMmOff,
    PvOff.size, PvOff.totalShares, PvOff.totalPendingShares, PvRecOff.size, UInt64.reduceToNat,
    CpiBufAuto.inAccMem, spansDisjoint, or_imp, forall_and] at *
  omega))
theorem dsub {r : AccountView} (mHr : CpiBufAuto.inAccMem r 88) :
    ∀ x, inSpan (AccountView.dataPtr r) 152 x → inSpan r 240 x := by
  intro x hx
  have ad := CpiBufAuto.inAccMem.add_toNat mHr (off := ABI.accDataOffset) (by decide)
  simp only [inSpan, AccountView.dataPtr, ABI.accDataOffset, UInt64.reduceToNat] at ad hx ⊢
  omega
theorem pvq_zero (r : Ptr) (b l c : UInt64) : pvQueuedPayout r 0 b l c = pure l := by
  unfold pvQueuedPayout
  simp
/-- Address-space facts about the accounts of the flat withdrawal. -/
structure Lay (a : Accs) (ix : LeanSVM.ByteSlice) : Prop where
  mI : CpiBufAuto.inAccMem ix.ptr 9
  mV : CpiBufAuto.inAccMem (AccountView.dataPtr a.vault) PvOff.size.toNat
  mR : CpiBufAuto.inAccMem (AccountView.dataPtr a.receipt) 152
  mHr : CpiBufAuto.inAccMem a.receipt 88
  mHo : CpiBufAuto.inAccMem a.owner 88
  mP : CpiBufAuto.inAccMem (AccountView.dataPtr a.vaultPfl) PflOff.size.toNat
  mHp : CpiBufAuto.inAccMem a.vaultPfl 88
  mHg : CpiBufAuto.inAccMem a.percProg 88
  d1 : spansDisjoint a.receipt 240 a.owner 88
  dRP : spansDisjoint a.receipt 240 (AccountView.dataPtr a.vaultPfl) PflOff.size
  dOP : spansDisjoint a.owner 88 (AccountView.dataPtr a.vaultPfl) PflOff.size
  dVR : spansDisjoint (AccountView.dataPtr a.vault) PvOff.size a.receipt 240
  dVO : spansDisjoint (AccountView.dataPtr a.vault) PvOff.size a.owner 88
  dVP : spansDisjoint (AccountView.dataPtr a.vault) PvOff.size (AccountView.dataPtr a.vaultPfl) PflOff.size
  dIV : spansDisjoint ix.ptr 9 (AccountView.dataPtr a.vault) PvOff.size
  dVHp : spansDisjoint (AccountView.dataPtr a.vault) PvOff.size a.vaultPfl 88
  dVHg : spansDisjoint (AccountView.dataPtr a.vault) PvOff.size a.percProg 88
/-- The read-level hypotheses of the share-burn stage. -/
structure B1Hyp (a : Accs) (ix : LeanSVM.ByteSlice) (cap : UInt64) (w : SvmState) : Prop where
  hb : (decide (w.readU64 (ix.ptr + 1) > 0) &&
      decide (w.readU64 (ix.ptr + 1) ≤ w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares)) &&
      decide (w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) ≤
        w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) &&
      decide (w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) - w.readU64 (ix.ptr + 1) ≥
        DEAD_PV_SHARES)) = true
  hdel : w.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) = 0
  fitL : w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) - w.readU64 (ix.ptr + 1) = 0 →
      (w.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (w.readU64 (a.receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64
  fit : (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital)).toNat +
      (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64
theorem seq_mulP {a b d : UInt64} {s : SvmState} {K : UInt64 → SolanaM Unit} {P : SvmState → Prop}
    (nz : d ≠ 0) (bound : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8)
    (h : ∀ r t, Fr s t 8 → Plain s t → r.toNat = floorMulDiv a.toNat b.toNat d.toNat →
      ∃ u, K r t = .ok () u ∧ P u) :
    ∃ u, (LeanSVM.Math.mulDiv64 a b d >>= K) s = .ok () u ∧ P u := by
  obtain ⟨r, t, run, val, _, step, frame, _⟩ := mulDiv64_succeeds_full a b d s nz bound room
  exact seq (Q := fun r t' => r.toNat = floorMulDiv a.toNat b.toNat d.toNat ∧ Fr s t' 8 ∧ Plain s t')
    ⟨r, t, run, val, ⟨step, fun x hx => frame x fun h => hx (Or.inl h)⟩,
      (PlainM.mulDiv a b d s r t room.1 run).1⟩ fun r t' q => h r t' q.2.1 q.2.2 q.1
theorem rd64_stk {s t : SvmState} (f : MemStackOr s t (fun _ => False)) {p : Ptr}
    (m : CpiBufAuto.inAccMem p 8) : t.readU64 p = s.readU64 p :=
  CpiBufAuto.readU64_outside_writes f m fun _ _ h => h
theorem leg_toNat {P : Ptr} (mP : CpiBufAuto.inAccMem P PflOff.size.toNat) {j : UInt64} (hj : j.toNat < 8) :
    (P + PflOff.headerSize + j * PflOff.legStride + LegOff.active).toNat = P.toNat + 144 + j.toNat * 104 := by
  obtain ⟨c1, c2⟩ := mP
  have eP : PflOff.size.toNat = 976 := rfl
  simp only [UInt64.toNat_add, UInt64.toNat_mul, show PflOff.legStride.toNat = 104 from rfl,
    show PflOff.headerSize.toNat = 144 from rfl, show LegOff.active.toNat = 0 from rfl]
  omega
end Percolator.Verify.AbstractVaultWithdrawExists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawExists."
