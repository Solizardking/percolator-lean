import Percolator.Verify.AbstractVaultWithdrawFullH
namespace Percolator.Verify.AbstractVaultWithdrawFull
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawMarket
theorem QueueHyp.heap {a : Accs} {ix : LeanSVM.ByteSlice} {cs : UInt64} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x))
    (h : QueueHyp a ix cs s) : QueueHyp a ix cs t :=
  QueueHyp.of_eq
    (CpiBufAuto.readU64_outside_writes f (inAccMem_sub lay.mV (by decide))
      (av_same_sub lay.mV (by decide) (by decide) (by decide)))
    (CpiBufAuto.readU64_outside_writes f (inAccMem_sub lay.mR (by decide)) (avRecPend_of_lay lay (by decide)))
    (CpiBufAuto.readU64_outside_writes f (inAccMem_sub lay.mI (by decide))
      (av_disj_sub (s1 := 9) lay.mI lay.mV lay.dIV (by decide) (by decide)))
    (CpiBufAuto.readU64_outside_writes f (inAccMem_sub lay.mR (by decide)) (avRecPend_of_lay lay (by decide))) h
private theorem mulDiv_cap {a b d : UInt64} {s : SvmState} (hd : d > 0) (hle : a ≤ d) (room : StackRoom s 8) :
    ∃ t, LeanSVM.Math.mulDiv64 a b d s = .ok (UInt64.ofNat (floorMulDiv a.toNat b.toNat d.toNat)) t ∧
      LocalStackRun 8 s t := by
  have bnd : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ (UInt64.le_iff_toNat_le.mp hle)) b.toNat_lt
  obtain ⟨r, t, hr, vr, ls⟩ := mulDiv64_local (b := b) (UInt64.pos_iff_ne_zero.mp hd) bnd room
  exact ⟨t, UInt64.toNat_inj.mp (vr.trans (u64_ofNat_toNat_lt bnd).symm) ▸ hr, ls⟩
theorem pvQueuedPayout_full {a : Accs} {ix : LeanSVM.ByteSlice} {live curSlot : UInt64}
    {s0 w : SvmState} (lay : Lay a ix) (hF : MemStackOr s0 w (fun _ => False))
    (qh : QueueHyp a ix curSlot s0) (room : StackRoom w 8) :
    ∃ t, pvQueuedPayout (AccountView.dataPtr a.receipt)
        (w.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots))
        (s0.readU64 (ix.ptr + 1)) live curSlot w =
        .ok (expectedPayoutOf a ix live s0) t ∧
      LocalStackRun 8 w t := by
  have eDel := rd64_sub (off := PvOff.withdrawDelaySlots) hF lay.mV av_false (by decide)
  have ePend := rd64_sub (sz := 152) (off := PvRecOff.pendingWithdrawShares) hF lay.mR av_false (by decide)
  have eUnl := rd64_sub (sz := 152) (off := PvRecOff.withdrawUnlockSlot) hF lay.mR av_false (by decide)
  have eCap := rd64_sub (sz := 152) (off := PvRecOff.exitCapPayout) hF lay.mR av_false (by decide)
  unfold expectedPayoutOf
  rw [eDel]
  by_cases hd0 : (s0.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) == 0) = true
  · simp only [beq_iff_eq.mp hd0, pvq_zero]
    exact ⟨w, rfl, LocalStackRun.refl w 8⟩
  · have hdPos := UInt64.pos_iff_ne_zero.mpr fun e => hd0 (beq_iff_eq.mpr e)
    have hp := ePend.symm ▸ qh.pendPos hdPos
    have hb := ePend.symm ▸ qh.burnLe hdPos
    obtain ⟨t, hmul, ls⟩ := mulDiv_cap (b := w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout))
      hp hb room
    rw [← eCap, ← ePend]
    unfold pvQueuedPayout pvExitCapLimit
    simp only [hd0, hdPos, Bool.false_eq_true, ↓reduceIte]
    refine ⟨t, ?_, ls⟩
    rw [bind_okV (rfl : loadU64 _ PvRecOff.pendingWithdrawShares w = .ok _ w),
      bind_okV (rfl : loadU64 _ PvRecOff.withdrawUnlockSlot w = .ok _ w),
      bind_okV (require_succeeds _ _ w (by simpa using hp)),
      bind_okV (require_succeeds _ _ w (by simpa using hb)),
      bind_okV (require_succeeds _ _ w (decide_eq_true (eUnl.symm ▸ qh.matured hdPos))),
      bind_okV (rfl : loadU64 _ PvRecOff.exitCapPayout w = .ok _ w), bind_okV hmul]
    rfl
/-- Full receipt + queue post-state for `pvApplyWithdrawReceipt` and `handleWithdrawVault`: extends
    `RecFactsV` with queue-clearing (when emptied or drained) and exact partial-queue updates. -/
def RecQueueFacts (a : Accs) (burn curSh : UInt64) (w u : SvmState) : Prop :=
  RecFactsV a burn curSh w u ∧
  (curSh - burn = 0 →
    u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
    u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
    u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
    u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) ∧
  (curSh - burn ≠ 0 →
    let oldPend := w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
    let oldCap := w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)
    (oldPend > 0 → burn ≥ oldPend →
      u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
      u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
      u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
      u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) ∧
    (oldPend > 0 → burn < oldPend →
      u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = oldPend - burn ∧
      u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) =
        oldCap - UInt64.ofNat (floorMulDiv burn.toNat oldCap.toNat oldPend.toNat)))
theorem RecQueueFacts.frame {a : Accs} {burn curSh : UInt64} {s u v : SvmState} {F : Ptr → Prop}
    (rqf : RecQueueFacts a burn curSh s u) (f : MemStackOr u v F)
    (mR : inAccMem (AccountView.dataPtr a.receipt) 152) (mHr : inAccMem a.receipt 88) (mHo : inAccMem a.owner 88)
    (avR : CpiBufAuto.Avoids a.receipt 240 F) (avO : CpiBufAuto.Avoids a.owner 88 F) :
    RecQueueFacts a burn curSh s v := by
  have rd : ∀ {off : Ptr}, off.toNat + 8 ≤ 152 →
      v.readU64 (AccountView.dataPtr a.receipt + off) = u.readU64 (AccountView.dataPtr a.receipt + off) :=
    fun ho => CpiBufAuto.readU64_outside_writes f (inAccMem_sub mR ho) (av_data mHr mR avR ho)
  have eP := rd (off := PvRecOff.pendingWithdrawShares) (by decide)
  have eRq := rd (off := PvRecOff.withdrawRequestSlot) (by decide)
  have eUn := rd (off := PvRecOff.withdrawUnlockSlot) (by decide)
  have eEc := rd (off := PvRecOff.exitCapPayout) (by decide)
  refine ⟨RecFactsV.frame rqf.1 f mR mHr mHo avR avO, fun hz => ?_, fun hnz => ?_⟩
  · exact (rqf.2.1 hz).imp eP.trans (.imp eRq.trans (.imp eUn.trans eEc.trans))
  · exact ⟨fun hp hge => ((rqf.2.2 hnz).1 hp hge).imp eP.trans (.imp eRq.trans (.imp eUn.trans eEc.trans)),
      fun hp hlt => ((rqf.2.2 hnz).2 hp hlt).imp eP.trans eEc.trans⟩
theorem RecQueueFacts.pre_eq {a : Accs} {burn curSh : UInt64} {s t u : SvmState}
    (h : RecQueueFacts a burn curSh t u)
    (ho : t.readU64 (a.owner + ABI.accLamportsOffset) = s.readU64 (a.owner + ABI.accLamportsOffset))
    (hr : t.readU64 (a.receipt + ABI.accLamportsOffset) = s.readU64 (a.receipt + ABI.accLamportsOffset))
    (hp : t.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) =
      s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (hc : t.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) =
      s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)) :
    RecQueueFacts a burn curSh s u := by
  unfold RecQueueFacts RecFactsV at h ⊢
  rw [ho, hr, hp, hc] at h
  exact h
theorem if_t {α : Type} {a b : α} {c : Prop} [Decidable c] (h : c) :
    (if c then a else b) = a := by simp [h]
private theorem commit_ex_full (rData : Ptr) (burn : UInt64) (w : SvmState) (mR : inAccMem rData 152)
    (room : StackRoom w 8) :
    ∃ u, pvCommitExitQueue rData burn w = .ok () u ∧ MemStackOr w u (fun x => inSpan (rData + 88) 40 x) ∧
      (w.readU64 (rData + PvRecOff.pendingWithdrawShares) > 0 →
        burn ≥ w.readU64 (rData + PvRecOff.pendingWithdrawShares) →
        u.readU64 (rData + PvRecOff.pendingWithdrawShares) = 0 ∧
        u.readU64 (rData + PvRecOff.withdrawRequestSlot) = 0 ∧
        u.readU64 (rData + PvRecOff.withdrawUnlockSlot) = 0 ∧
        u.readU64 (rData + PvRecOff.exitCapPayout) = 0) ∧
      (w.readU64 (rData + PvRecOff.pendingWithdrawShares) > 0 →
        burn < w.readU64 (rData + PvRecOff.pendingWithdrawShares) →
        u.readU64 (rData + PvRecOff.pendingWithdrawShares) =
          w.readU64 (rData + PvRecOff.pendingWithdrawShares) - burn ∧
        u.readU64 (rData + PvRecOff.exitCapPayout) =
          w.readU64 (rData + PvRecOff.exitCapPayout) - UInt64.ofNat (floorMulDiv burn.toNat
            (w.readU64 (rData + PvRecOff.exitCapPayout)).toNat
            (w.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat)) := by
  unfold pvCommitExitQueue
  rw [bind_okV (rfl : loadU64 rData PvRecOff.pendingWithdrawShares w = .ok _ w)]
  have st {t : SvmState} (f : MemStackOr w t (fun x => inSpan (rData + 88) 40 x)) (off v : UInt64) h1 h2 :=
    st64_sub (sz := 152) mR f (off := off) (v := v) h1 h2 (by decide)
  by_cases h0 : (w.readU64 (rData + PvRecOff.pendingWithdrawShares)) > 0
  · rw [if_t h0]
    by_cases h1 : burn ≥ w.readU64 (rData + PvRecOff.pendingWithdrawShares)
    · rw [if_t h1]
      obtain ⟨t1, s1, f1, -, -, rd1, -⟩ := st (MemStackOr.refl w _) PvRecOff.pendingWithdrawShares 0
        (by decide) (by decide)
      obtain ⟨t2, s2, f2, -, -, rd2, pr2⟩ := st f1 PvRecOff.withdrawRequestSlot 0 (by decide) (by decide)
      obtain ⟨t3, s3, f3, -, -, rd3, pr3⟩ := st f2 PvRecOff.withdrawUnlockSlot 0 (by decide) (by decide)
      obtain ⟨t4, s4, f4, -, -, rd4, pr4⟩ := st f3 PvRecOff.exitCapPayout 0 (by decide) (by decide)
      exact ⟨t4, by rw [bind_okV s1, bind_okV s2, bind_okV s3]
                    exact s4, f4, fun _ _ => ⟨by rw [pr4 (by decide) (by decide), pr3 (by decide) (by decide),
          pr2 (by decide) (by decide), rd1], by rw [pr4 (by decide) (by decide), pr3 (by decide) (by decide), rd2],
        by rw [pr4 (by decide) (by decide), rd3], rd4⟩, fun _ hlt => absurd h1 (UInt64.not_le.mpr hlt)⟩
    · rw [ite_eq_right h1]
      obtain ⟨t1, hr, ls1⟩ := mulDiv_cap (b := w.readU64 (rData + PvRecOff.exitCapPayout)) h0
        (UInt64.le_of_lt (UInt64.not_le.mp h1)) room
      obtain ⟨t2, s2, f2, -, -, rd2, -⟩ := st (ls1.frame.weaken fun _ hx => hx.elim) PvRecOff.pendingWithdrawShares
        (w.readU64 (rData + PvRecOff.pendingWithdrawShares) - burn) (by decide) (by decide)
      obtain ⟨t3, s3, f3, -, -, rd3, pr3⟩ := st f2 PvRecOff.exitCapPayout _ (by decide) (by decide)
      exact ⟨t3, by rw [bind_okV (rfl : loadU64 rData PvRecOff.exitCapPayout w = .ok _ w), bind_okV hr, bind_okV s2]
                    exact s3, f3, fun _ hge => absurd hge h1, fun _ _ =>
        ⟨by rw [pr3 (by decide) (by decide), rd2], rd3⟩⟩
  · rw [ite_eq_right h0]
    exact ⟨w, rfl, MemStackOr.refl _ _, fun h _ => absurd h h0, fun h _ => absurd h h0⟩
theorem apply_partial_queue (receipt owner : AccountView) (rem burn : UInt64) (w : SvmState)
    (hr : rem ≠ 0) (mR : inAccMem (AccountView.dataPtr receipt) 152) (room : StackRoom w 8) :
    ∃ u, pvApplyWithdrawReceipt receipt owner rem burn w = .ok () u ∧
      MemStackOr w u (fun x => inSpan (AccountView.dataPtr receipt) 152 x) ∧
      u.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) = rem ∧
      (w.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) > 0 →
        burn ≥ w.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) →
        u.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        u.readU64 (AccountView.dataPtr receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        u.readU64 (AccountView.dataPtr receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        u.readU64 (AccountView.dataPtr receipt + PvRecOff.exitCapPayout) = 0) ∧
      (w.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) > 0 →
        burn < w.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) →
        u.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) =
          w.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) - burn ∧
        u.readU64 (AccountView.dataPtr receipt + PvRecOff.exitCapPayout) =
          w.readU64 (AccountView.dataPtr receipt + PvRecOff.exitCapPayout) - UInt64.ofNat (floorMulDiv burn.toNat
            (w.readU64 (AccountView.dataPtr receipt + PvRecOff.exitCapPayout)).toNat
            (w.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat)) := by
  unfold pvApplyWithdrawReceipt
  simp only [beq_eq_false_iff_ne.mpr hr, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨t1, s1, f1, -, sp1, rd1, pr1⟩ := st64_sub (sz := 152) (lo := 0) (len := 152) mR (MemStackOr.refl w _)
    (off := PvRecOff.shares) (v := rem) (by decide) (by decide) (by decide)
  obtain ⟨t2, s2, f2, -, sp2, -, pr2⟩ := st64_sub (sz := 152) (lo := 0) (len := 152) mR f1
    (off := PvRecOff.minShares) (v := if w.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) ≤ rem then
      w.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) else rem) (by decide) (by decide) (by decide)
  have ePend2 := (pr2 (o2 := PvRecOff.pendingWithdrawShares) (by decide) (by decide)).trans
    (pr1 (o2 := PvRecOff.pendingWithdrawShares) (by decide) (by decide))
  have eCap2 := (pr2 (o2 := PvRecOff.exitCapPayout) (by decide) (by decide)).trans
    (pr1 (o2 := PvRecOff.exitCapPayout) (by decide) (by decide))
  obtain ⟨u, hu, fu, hDr, hPart⟩ := commit_ex_full (AccountView.dataPtr receipt) burn t2 mR
    ((StackStep.of_eq (sp2.trans sp1)).room_after room)
  rw [ePend2] at hDr
  rw [ePend2, eCap2] at hPart
  refine ⟨u, by rw [bind_okV (rfl : loadU64 (AccountView.dataPtr receipt) PvRecOff.minShares w = .ok _ w),
      bind_okV s1, bind_okV s2]
                exact hu,
    ((by simpa only [u64_add_0] using f2 : MemStackOr w t2 (fun x => inSpan (AccountView.dataPtr receipt) 152 x)).trans
      fu).weaken fun x h => h.elim id fun hx => by
        simpa only [u64_add_0] using inSpan_sub_base (sz := 152) mR (off0 := 0) (len0 := 152) (off := 88) (len := 40)
          (by decide) (by decide) (by decide) x hx,
    by rw [CpiBufAuto.readU64_outside_writes fu (inAccMem_sub mR (off := PvRecOff.shares) (w := 8) (by decide))
         (shares_avoid mR (off := 88) (len := 40) (by decide) (by decide)),
         pr2 (o2 := PvRecOff.shares) (by decide) (by decide), rd1],
    hDr, hPart⟩
/-- Read-level hypotheses of the generalized share-burn stage (`delay == 0` or matured `delay > 0`). -/
structure B1HypFull (a : Accs) (ix : LeanSVM.ByteSlice) (w : SvmState) : Prop where
  hb : (decide (w.readU64 (ix.ptr + 1) > 0) &&
      decide (w.readU64 (ix.ptr + 1) ≤ w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares)) &&
      decide (w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) ≤
        w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) &&
      decide (w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) - w.readU64 (ix.ptr + 1) ≥
        DEAD_PV_SHARES)) = true
  fitL : w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) - w.readU64 (ix.ptr + 1) = 0 →
      (w.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (w.readU64 (a.receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64
  fit : (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital)).toNat +
      (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64
theorem B1HypFull.of_eq {a : Accs} {ix : LeanSVM.ByteSlice} {s t : SvmState}
    (e1 : t.readU64 (ix.ptr + 1) = s.readU64 (ix.ptr + 1))
    (e2 : t.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) =
      s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
    (e3 : t.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) =
      s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares))
    (e5 : t.readU64 (a.owner + ABI.accLamportsOffset) = s.readU64 (a.owner + ABI.accLamportsOffset))
    (e6 : t.readU64 (a.receipt + ABI.accLamportsOffset) = s.readU64 (a.receipt + ABI.accLamportsOffset))
    (e7 : t.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital) =
      s.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital))
    (e8 : t.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm) =
      s.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm))
    (h : B1HypFull a ix s) : B1HypFull a ix t := by
  obtain ⟨hb, fitL, fit⟩ := h
  refine ⟨?_, ?_, ?_⟩
  all_goals simpa only [e1, e2, e3, e5, e6, e7, e8]
theorem B1HypFull.stk {a : Accs} {ix : LeanSVM.ByteSlice} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun _ => False)) (h : B1HypFull a ix s) : B1HypFull a ix t :=
  B1HypFull.of_eq (rd64_sub (sz := 9) f lay.mI av_false (by decide))
    (rd64_sub (sz := 152) f lay.mR av_false (by decide)) (rd64_sub f lay.mV av_false (by decide))
    (CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_lamports lay.mHo) av_false)
    (CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_lamports lay.mHr) av_false)
    (rd64_sub f lay.mP av_false (by decide)) (rd64_sub f lay.mP av_false (by decide)) h
theorem B1HypFull.heap {a : Accs} {ix : LeanSVM.ByteSlice} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x))
    (h : B1HypFull a ix s) : B1HypFull a ix t :=
  B1HypFull.of_eq
    (CpiBufAuto.readU64_outside_writes f (inAccMem_sub lay.mI (by decide))
      (av_disj_sub (s1 := 9) lay.mI lay.mV lay.dIV (by decide) (by decide)))
    (CpiBufAuto.readU64_outside_writes f (inAccMem_sub lay.mR (by decide)) (avRecPend_of_lay lay (by decide)))
    (CpiBufAuto.readU64_outside_writes f (inAccMem_sub lay.mV (by decide))
      (av_same_sub lay.mV (by decide) (by decide) (by decide)))
    (CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_lamports lay.mHo)
      (av_disj_sub_symm (s1 := 88) lay.mHo lay.mV lay.dVO (by decide) (by decide)))
    (CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_lamports lay.mHr)
      (av_disj_sub_symm (s1 := 240) (inAccMem_rec240 lay.mHr lay.mR) lay.mV lay.dVR (by decide) (by decide)))
    (CpiBufAuto.readU64_outside_writes f (inAccMem_sub lay.mP (by decide))
      (av_disj_sub_symm lay.mP lay.mV lay.dVP (by decide) (by decide)))
    (CpiBufAuto.readU64_outside_writes f (inAccMem_sub lay.mP (by decide))
      (av_disj_sub_symm lay.mP lay.mV lay.dVP (by decide) (by decide))) h
/-- Pre-CPI summary for generalized `handleWithdrawVault`: includes `RecQueueFacts`. -/
structure PreCpiFull (a : Accs) (burn curSh tot : UInt64) (W : Ptr → Prop) (k : Nat) (w u : SvmState) : Prop where
  frame : MemStackOr w u W
  plain : Plain w u
  step : StackStep w u k
  tot : u.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) = tot - burn
  rqf : RecQueueFacts a burn curSh w u
end Percolator.Verify.AbstractVaultWithdrawFull
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawFull."
