import Percolator.Verify.AbstractVaultWithdrawExistsB
namespace Percolator.Verify.AbstractVaultWithdrawExists
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI
open Percolator.Verify.AbstractReduceOnlySeq
theorem leg_mem {P : Ptr} (mP : CpiBufAuto.inAccMem P PflOff.size.toNat) {j : UInt64} (hj : j.toNat < 8) :
    CpiBufAuto.inAccMem (P + PflOff.headerSize + j * PflOff.legStride + LegOff.active) 1 := by
  obtain ⟨c1, c2⟩ := mP
  have eP : PflOff.size.toNat = 976 := rfl
  unfold CpiBufAuto.inAccMem
  rw [leg_toNat ⟨c1, c2⟩ hj]
  omega
/-- The read-level hypotheses of the fresh-NAV scan on the flat vault portfolio. -/
structure FreshHyp (a : Accs) (s : SvmState) : Prop where
  k1 : readPubkey s (AccountView.keyPtr a.vaultPfl) =
    readPubkey s (AccountView.dataPtr a.vault + PvOff.vaultPortfolio)
  k2 : readPubkey s (AccountView.ownerPtr a.vaultPfl) = readPubkey s (AccountView.keyPtr a.percProg)
  k3 : s.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size
  k4 : s.readU32 (AccountView.dataPtr a.vaultPfl + PflOff.magic) = MAGIC_PORTFOLIO
  flat : s.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) = 0
  inact : ∀ j : UInt64, j.toNat < 8 →
    s.readU8 (AccountView.dataPtr a.vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.active) = 0
private theorem FreshHyp.of_frame {a : Accs} {ix : LeanSVM.ByteSlice} {s t : SvmState} {W : Ptr → Prop}
    (lay : Lay a ix) (f : MemStackOr s t W) (h : FreshHyp a s)
    (a1 : CpiBufAuto.Avoids (AccountView.keyPtr a.vaultPfl) 32 W)
    (a2 : CpiBufAuto.Avoids (AccountView.ownerPtr a.vaultPfl) 32 W)
    (a3 : CpiBufAuto.Avoids (AccountView.keyPtr a.percProg) 32 W)
    (a4 : CpiBufAuto.Avoids (AccountView.dataPtr a.vault + PvOff.vaultPortfolio) 32 W)
    (a5 : CpiBufAuto.Avoids (a.vaultPfl + ABI.accDataLenOffset) 8 W)
    (a6 : CpiBufAuto.Avoids (AccountView.dataPtr a.vaultPfl + PflOff.magic) 4 W)
    (a7 : CpiBufAuto.Avoids (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) 8 W)
    (a8 : ∀ j : UInt64, j.toNat < 8 →
      CpiBufAuto.Avoids (AccountView.dataPtr a.vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.active)
        1 W) : FreshHyp a t := by
  exact ⟨((CpiBufAuto.readPubkey_outside_writes f (CpiBufAuto.inAccMem_hdr_key lay.mHp) a1).trans h.k1).trans
      (CpiBufAuto.readPubkey_outside_writes f
        (CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.vaultPortfolio) (w := 32) (by decide)) a4).symm,
    ((CpiBufAuto.readPubkey_outside_writes f (CpiBufAuto.inAccMem_hdr_owner lay.mHp) a2).trans h.k2).trans
      (CpiBufAuto.readPubkey_outside_writes f (CpiBufAuto.inAccMem_hdr_key lay.mHg) a3).symm,
    (CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_dataLen lay.mHp) a5).trans h.k3,
    (CpiBufAuto.readU32_outside_writes f
      (CpiBufAuto.inAccMem_sub lay.mP (off := PflOff.magic) (w := 4) (by decide)) a6).trans h.k4,
    (CpiBufAuto.readU64_outside_writes f
      (CpiBufAuto.inAccMem_sub lay.mP (off := PflOff.totalIm) (w := 8) (by decide)) a7).trans h.flat,
    fun j hj => (CpiBufAuto.readU8_outside_writes f (leg_mem lay.mP hj) (a8 j hj)).trans (h.inact j hj)⟩
theorem FreshHyp.stk {a : Accs} {ix : LeanSVM.ByteSlice} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun _ => False)) (h : FreshHyp a s) : FreshHyp a t :=
  h.of_frame lay f (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h)
/-- A `u64` store to the stack keeps everything outside the stack. -/
theorem stk_store (t : SvmState) (p off v : UInt64) (h : (p + off).toNat + 8 ≤ STACK_MEM_HI.toNat) :
    ∃ u, storeU64 p off v t = .ok () u ∧ MemStackOr t u (fun _ => False) ∧ u.stackSp = t.stackSp ∧ Plain t u :=
  have hh := UInt64.toNat_lt STACK_MEM_HI
  ⟨_, (fwd_storeU64 p off v t (by omega)).run, CpiBufAuto.stackOnly_writeU64 v h, rfl, ⟨_, _, rfl⟩⟩
/-- The free-plus-locked capital of the vault portfolio. -/
def capOf (a : Accs) (s : SvmState) : UInt64 :=
  s.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital) +
    s.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)
theorem capOf_stk {a : Accs} {ix : LeanSVM.ByteSlice} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun _ => False)) : capOf a t = capOf a s := by
  unfold capOf
  rw [rd64_stk f (CpiBufAuto.inAccMem_sub lay.mP (off := PflOff.capital) (w := 8) (by decide)),
    rd64_stk f (CpiBufAuto.inAccMem_sub lay.mP (off := PflOff.totalLockedMm) (w := 8) (by decide))]
theorem flat_count (a : Accs) (n : UInt64) (w : SvmState) (fh : FreshHyp a w) :
    pvDepositMktCount (AccountView.dataPtr a.vault) a.vaultPfl (n - 1) w = .ok (n - 11) w := by
  unfold pvDepositMktCount
  have hk : pubkeyEq (AccountView.keyPtr a.vaultPfl)
      (AccountView.dataPtr a.vault + PvOff.vaultPortfolio) w = .ok true w :=
    (pubkeyEq_ok_iff _ _ true w w).mpr ⟨by simp only [fh.k1, decide_true], rfl⟩
  have sub : n - 1 - 10 = n - 11 := UInt64.toBitVec_inj.mp (by
    simp [UInt64.toBitVec_sub, BitVec.sub_eq_add_neg, BitVec.add_assoc])
  simp [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, AccountView.dataLen,
    SolanaM.pure, Pure.pure, hk, fh.k3, fh.flat, SolanaM.require, sub]
theorem vnums : PvOff.size.toNat = 304 ∧ PvOff.totalPendingShares.toNat = 296 ∧ PvOff.totalShares.toNat = 152 ∧
    PvOff.withdrawDelaySlots.toNat = 264 ∧ PvOff.vaultPortfolio.toNat = 72 ∧ PflOff.size.toNat = 976 ∧
    PflOff.capital.toNat = 88 ∧ PflOff.totalLockedMm.toNat = 16 ∧ PflOff.magic.toNat = 0 ∧
    PvRecOff.shares.toNat = 72 ∧ PvRecOff.lastDepositSlot.toNat = 80 ∧
    PvRecOff.pendingWithdrawShares.toNat = 88 := by
  decide
/-- Arithmetic closer for reads that avoid the pending-share store. -/
macro "avo" : tactic => `(tactic| (
  intro x hx hw
  simp only [inSpan, AccountView.dataPtr, AccountView.keyPtr, AccountView.ownerPtr, UInt64.toNat_add,
    ABI.accLamportsOffset, ABI.accDataOffset,
    ABI.accKeyOffset, ABI.accOwnerOffset, ABI.accDataLenOffset, UInt64.reduceToNat, CpiBufAuto.inAccMem,
    spansDisjoint] at *
  omega))
theorem FreshHyp.heap {a : Accs} {ix : LeanSVM.ByteSlice} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x))
    (h : FreshHyp a s) : FreshHyp a t := by
  have ⟨_, mV, _, _, _, mP, mHp, mHg, _, _, _, _, _, dVP, _, dVHp, dVHg⟩ := lay
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := vnums
  refine h.of_frame lay f (by avo) (by avo) (by avo) (by avo) (by avo) (by avo) ?_ fun j hj => ?_
  · intro x hx hw
    have hp := mP.add_toNat (off := PflOff.totalIm) (by decide)
    have hv := mV.add_toNat (off := PvOff.totalPendingShares) (by decide)
    simp only [spansDisjoint, inSpan, hp, hv, PflOff.totalIm, PortfolioHeader.totalImOff,
      UInt64.reduceToNat] at dVP hx hw
    omega
  · intro x hx hw
    have lt := leg_toNat mP hj
    have hV := mV.2
    have e1 : (1 : UInt64).toNat = 1 := rfl
    unfold inSpan at hx hw
    rw [lt] at hx
    simp only [UInt64.toNat_add, UInt64.reduceToNat, spansDisjoint] at hw dVP
    omega
theorem seq_sub {a b err : UInt64} {f : UInt64 → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (h : b.toNat ≤ a.toNat) (k : ∃ u, f (a - b) s = .ok () u ∧ P u) :
    ∃ u, (checkedSub64 a b err >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun r t => r = a - b ∧ t = s) ⟨_, s, checkedSub64_succeeds a b err s h, rfl, rfl⟩
    fun _ _ ht => ht.1 ▸ ht.2 ▸ k
/-- The read-level hypotheses of the lockup and pending-share bookkeeping stage. -/
structure NavHyp (a : Accs) (ix : LeanSVM.ByteSlice) (curSlot : UInt64) (w : SvmState) : Prop where
  fitU : (w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.lastDepositSlot)).toNat +
    (w.readU64 (AccountView.dataPtr a.vault + PvOff.lockupSlots)).toNat < 2 ^ 64
  lock : decide (curSlot ≥ w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.lastDepositSlot) +
    w.readU64 (AccountView.dataPtr a.vault + PvOff.lockupSlots)) = true
  pre : (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) == 0 ||
    decide (curSlot > w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.lastDepositSlot))) = true
  pend : (if w.readU64 (ix.ptr + 1) ≥ w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
    then w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
    else w.readU64 (ix.ptr + 1)).toNat ≤ (w.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares)).toNat
/-- The header facts of the eleven accounts, in the exact forms the forward executor consumes. -/
structure Header (n : UInt64) (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) (s : SvmState) : Prop where
  hp : Input.parseIxOnly input s = .ok (n, a.vault, ix, progId) s
  c1 : AccountView.nextCursor a.vault s = .ok a.receipt s
  c2 : AccountView.nextCursor a.receipt s = .ok a.owner s
  c3 : AccountView.nextCursor a.owner s = .ok a.destTok s
  c4 : AccountView.nextCursor a.destTok s = .ok a.dex s
  c5 : AccountView.nextCursor a.dex s = .ok a.vaultPfl s
  c6 : AccountView.nextCursor a.vaultPfl s = .ok a.vaultAuthPda s
  c7 : AccountView.nextCursor a.vaultAuthPda s = .ok a.mint s
  c8 : AccountView.nextCursor a.mint s = .ok a.dexVault s
  c9 : AccountView.nextCursor a.dexVault s = .ok a.tokProg s
  c10 : AccountView.nextCursor a.tokProg s = .ok a.percProg s
  g0 : (decide (n ≥ 11) && decide (ix.len ≥ 9)) = true
  g1 : (s.readU8 a.vault == ABI.nonDupMarker) = true
  g2 : (s.readU8 a.receipt == ABI.nonDupMarker) = true
  g3 : (s.readU8 a.owner == ABI.nonDupMarker) = true
  g4 : (s.readU8 a.destTok == ABI.nonDupMarker) = true
  g5 : (s.readU8 a.dex == ABI.nonDupMarker) = true
  g6 : (s.readU8 a.vaultPfl == ABI.nonDupMarker) = true
  g7 : (s.readU8 a.vaultAuthPda == ABI.nonDupMarker) = true
  g8 : (s.readU8 a.mint == ABI.nonDupMarker) = true
  g9 : (s.readU8 a.dexVault == ABI.nonDupMarker) = true
  g10 : (s.readU8 a.tokProg == ABI.nonDupMarker) = true
  g11 : (s.readU8 a.percProg == ABI.nonDupMarker) = true
  g12 : (s.readU8 (a.owner + ABI.accIsSignerOffset) != 0) = true
  g13 : (s.readU8 (a.vault + ABI.accIsWritableOffset) != 0) = true
  g14 : (s.readU8 (a.receipt + ABI.accIsWritableOffset) != 0) = true
  g15 : (s.readU8 (a.owner + ABI.accIsWritableOffset) != 0) = true
  g16 : (!decide (readPubkey s a.receipt.keyPtr = readPubkey s a.owner.keyPtr)) = true
  g17 : decide (readPubkey s a.vault.ownerPtr = readPubkey s progId) = true
  g18 : (s.readU64 (a.vault + ABI.accDataLenOffset) == PvOff.size) = true
  g19 : (s.readU32 (a.vault.dataPtr + PvOff.magic) == MAGIC_PVAULT) = true
  g20 : decide (readPubkey s a.percProg.keyPtr = readPubkey s (a.vault.dataPtr + PvOff.percProg)) = true
  g21 : decide (readPubkey s a.dex.keyPtr = readPubkey s (a.vault.dataPtr + PvOff.dex)) = true
  g22 : (s.readU64 (a.tokProg.keyPtr + 0) == SPL_TOK_W0 && s.readU64 (a.tokProg.keyPtr + 8) == SPL_TOK_W1 &&
    s.readU64 (a.tokProg.keyPtr + 16) == SPL_TOK_W2 && s.readU64 (a.tokProg.keyPtr + 24) == SPL_TOK_W3) = true
  g23 : decide (readPubkey s a.receipt.ownerPtr = readPubkey s progId) = true
  g24 : (s.readU64 (a.receipt + ABI.accDataLenOffset) == PvRecOff.size) = true
  g25 : (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC) = true
  g26 : decide (readPubkey s (a.receipt.dataPtr + PvRecOff.vault) = readPubkey s a.vault.keyPtr) = true
  g27 : decide (readPubkey s (a.receipt.dataPtr + PvRecOff.owner) = readPubkey s a.owner.keyPtr) = true
abbrev Hdr := Header 11
theorem NavHyp.stk {a : Accs} {ix : LeanSVM.ByteSlice} {cs : UInt64} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun _ => False)) (h : NavHyp a ix cs s) : NavHyp a ix cs t := by
  have e1 := rd64_stk f (CpiBufAuto.inAccMem_sub lay.mR (off := PvRecOff.lastDepositSlot) (w := 8) (by decide))
  have e2 := rd64_stk f (CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.lockupSlots) (w := 8) (by decide))
  have e3 := rd64_stk f (CpiBufAuto.inAccMem_sub lay.mP (off := PflOff.totalIm) (w := 8) (by decide))
  have e4 := rd64_stk f (CpiBufAuto.inAccMem_sub lay.mI (off := 1) (w := 8) (by decide))
  have e5 := rd64_stk f (CpiBufAuto.inAccMem_sub lay.mR (off := PvRecOff.pendingWithdrawShares) (w := 8) (by decide))
  have e6 := rd64_stk f (CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.totalPendingShares) (w := 8) (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp only [e1, e2, e3, e4, e5, e6, h.fitU, h.lock, h.pre, h.pend]
/-- The exit-gate capital words of the vault portfolio survive the prefix footprint. -/
theorem fit_wall (a : Accs) (ix : LeanSVM.ByteSlice) (lay : Lay a ix) (s u : SvmState)
    (fr : MemStackOr s u (Wall a))
    (fit : (s.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital)).toNat +
      (s.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64) :
    (u.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital)).toNat +
      (u.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64 := by
  obtain ⟨-, mV, mR, mHr, mHo, mP, -, -, d1, dRP, dOP, dVR, dVO, dVP, -⟩ := lay
  rw [CpiBufAuto.readU64_outside_writes fr (CpiBufAuto.inAccMem_sub mP (off := PflOff.capital) (w := 8) (by decide))
      (by avoid_tac),
    CpiBufAuto.readU64_outside_writes fr (CpiBufAuto.inAccMem_sub mP (off := PflOff.totalLockedMm) (w := 8) (by decide))
      (by avoid_tac)]
  exact fit
end Percolator.Verify.AbstractVaultWithdrawExists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawExists."
