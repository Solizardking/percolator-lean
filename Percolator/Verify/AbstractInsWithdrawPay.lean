import Percolator.Verify.AbstractInsWithdrawRun
/-! Payment CPI pre-state (`payPre`), `wdPay_pos`, the effect
    state and its frame / readbacks. -/

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.DoStep Percolator.Verify.TypedInsCpiForward LeanSVM.Verify.CpiInvokeAuto TxBuilderAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
namespace Percolator.Verify.AbstractInsWithdrawExists

theorem payPre_table (s : SvmState) (dex mkt pool destTok mint vault tokProg : Ptr)
    (hb : (s.stackSp - 56).toNat + 56 ≤ 2 ^ 64) :
    (payPre s dex mkt pool destTok mint vault tokProg).readU64 (s.stackSp - 56 + 0) = dex ∧
      (payPre s dex mkt pool destTok mint vault tokProg).readU64 (s.stackSp - 56 + 8) = mkt ∧
      (payPre s dex mkt pool destTok mint vault tokProg).readU64 (s.stackSp - 56 + 16) = pool ∧
      (payPre s dex mkt pool destTok mint vault tokProg).readU64 (s.stackSp - 56 + 24) = destTok ∧
      (payPre s dex mkt pool destTok mint vault tokProg).readU64 (s.stackSp - 56 + 32) = mint ∧
      (payPre s dex mkt pool destTok mint vault tokProg).readU64 (s.stackSp - 56 + 40) = vault ∧
      (payPre s dex mkt pool destTok mint vault tokProg).readU64 (s.stackSp - 56 + 48) = tokProg := by
  unfold payPre
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals svm_raw_read

theorem payPre_frame (s : SvmState) (dex mkt pool destTok mint vault tokProg : Ptr) (room : StackRoom s 56) :
    SameCfg s (payPre s dex mkt pool destTok mint vault tokProg) ∧
      MemStackOr s (payPre s dex mkt pool destTok mint vault tokProg) (fun _ => False) := by
  have hn := sp_sub 56 56 rfl room
  have w : ∀ (off : UInt64) (t : SvmState) (v : UInt64), off.toNat + 8 ≤ 56 →
      MemStackOr t (t.writeU64 (s.stackSp - 56 + off) v) (fun _ => False) := fun off t v ho => by
    have := room.1
    have := room.2
    have := STACK_MEM_HI.toNat_lt
    have := u64_add_toNat_noWrap (a := s.stackSp - 56) (b := off) (by omega)
    exact WireAuto.CpiBufAuto.stackOnly_writeU64 v (by omega)
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    MemStackOr.trans_same (s2 := { s with stackSp := s.stackSp - 56 }) (fun x _ => rfl) ?_⟩
  exact (w 0 _ _ (by decide)).trans_same ((w 8 _ _ (by decide)).trans_same ((w 16 _ _ (by decide)).trans_same
    ((w 24 _ _ (by decide)).trans_same ((w 32 _ _ (by decide)).trans_same ((w 40 _ _ (by decide)).trans_same
    (w 48 _ _ (by decide)))))))

/-- Guarded PDA-signed Core withdraw (`payout > 0`): the exact CPI is forwarded, then the event is logged. -/
theorem wdPay_pos {kind : UInt8} {pool dex mkt destTok mint vault tokProg percProg : AccountView} {pData : Ptr}
    {s : SvmState} {burn payout newTot ins : UInt64} (pos : payout > 0)
    (wDx : (s.readU8 (dex + ABI.accIsWritableOffset) != 0) = true)
    (wMk : (s.readU8 (mkt + ABI.accIsWritableOffset) != 0) = true)
    (wDt : (s.readU8 (destTok + ABI.accIsWritableOffset) != 0) = true)
    (wVl : (s.readU8 (vault + ABI.accIsWritableOffset) != 0) = true)
    (tok : readPubkey s (AccountView.keyPtr tokProg) =
      ⟨CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3⟩)
    (room : StackRoom s (56 + 736 + 1)) (hBump : inAccMem (pData + InsPoolOff.bump) 1)
    (st : CpiStatic s dex mkt pool destTok mint vault tokProg (AccountView.keyPtr mkt)
      (pData + InsPoolOff.cooldownSlots) (pData + InsPoolOff.withdrawDelaySlots)
      (s.readU8 (pData + InsPoolOff.bump)) (poolTag kind))
    (callee : CalleeOk (payPre s dex mkt pool destTok mint vault tokProg) percProg dex mkt pool destTok mint vault
      tokProg (poolWithdrawOp kind) payout) :
    ∃ u t sP, wdPay kind pool dex mkt destTok mint vault tokProg percProg pData burn payout newTot ins s =
        .ok () sP ∧ sP.mem = t.mem ∧
      CpiForwardSpec (payPre s dex mkt pool destTok mint vault tokProg) u t
        (withdrawLayout (payPre s dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint vault
          tokProg).call percProg ⟨(payPre s dex mkt pool destTok mint vault tokProg).stackSp - 736 + 544, 9⟩
        (withdrawLayout (payPre s dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint vault
          tokProg).entries
        (withdrawLayout (payPre s dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint vault
          tokProg).views 736 ∧
      memReadBytes u.mem ((withdrawLayout (payPre s dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool
        destTok mint vault tokProg).call.inv u).dataPtr 9 = [poolWithdrawOp kind] ++ u64ToLeBytes payout ∧
      u.linkedCalleeProgs = s.linkedCalleeProgs := by
  have r56 : StackRoom s 56 := room.mono (by omega)
  obtain ⟨cfg, mem⟩ := payPre_frame s dex mkt pool destTok mint vault tokProg r56
  have hn := sp_sub 56 56 rfl r56
  have st' := st.mono cfg mem (fun a ha => clr (st.mems a ha)) (clr st.hMk) (clr st.hCd) (clr st.hDl)
  have bmp := rd8 mem (clr hBump)
  have := room.1
  have := room.2
  have := STACK_MEM_HI.toNat_lt
  have room' : StackRoom (payPre s dex mkt pool destTok mint vault tokProg) 736 := by
    change _ ≤ (s.stackSp - 56).toNat ∧ (s.stackSp - 56).toNat ≤ _
    omega
  have nz : (736 : UInt64) < s.stackSp - 56 := UInt64.lt_iff_toNat_lt.mpr (by
    change 736 < _
    omega)
  obtain ⟨u, t, run, spec, bytes, lk⟩ := cpiWithdrawInsurance_exists (percProg := percProg)
    (accs7 := s.stackSp - 56) (amount := payout) (bump := s.readU8 (pData + InsPoolOff.bump))
    (op := poolWithdrawOp kind) (tag := poolTag kind)
    (payPre_table s dex mkt pool destTok mint vault tokProg (by omega))
    room' nz st'.mems st'.callerSlots st'.nodup st'.wDex st'.wMkt st'.wDest st'.wVault st'.hMk st'.hCd st'.hDl
    st'.callerLen st'.pda st'.offCurve st'.noBase callee
  obtain ⟨sL, hL, hm, -⟩ := log_run EVT_INS_WITHDRAW burn payout newTot ins t
  refine ⟨u, t, sL, ?_, hm, spec, bytes, lk.trans cfg.linked⟩
  have alloc : stackAlloc 56 s = .ok (s.stackSp - 56) { s with stackSp := s.stackSp - 56 } :=
    (fwd_stackAlloc 56 s r56).run
  unfold payPre at bmp run
  simp only [wdPay, pos, ↓reduceIte]
  rw [bind_wr wDx, bind_wr wMk, bind_wr wDt, bind_wr wVl,
    bind_same ((LeanSVM.Verify.Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff
      tokProg PErr.invalidTokenProg s s).mpr ⟨rfl, Or.inl tok⟩), bind_run alloc]
  simp only [bind_store]
  rw [bind_same (fwd_loadU8 _ _ _).run, bmp, bind_run run]
  exact hL

/-! ### Effects stage -/

theorem addn {r : Ptr} (h : inAccMem r 136) (off : UInt64) (ho : off.toNat ≤ 136) :
    (r + off).toNat = r.toNat + off.toNat :=
  h.add_toNat ho

theorem commitState_other {s : SvmState} {rData : Ptr} {delay burn capLimit : UInt64} {p : Ptr}
    (h : inAccMem rData 136) (hp : p.toNat + 8 ≤ 2 ^ 64)
    (hd : p.toNat + 8 ≤ rData.toNat + 88 ∨ rData.toNat + 128 ≤ p.toNat) :
    (commitState s rData delay burn capLimit).readU64 p = s.readU64 p := by
  have hr := h.2
  unfold commitState
  repeat' split
  all_goals simp only [InsRecOff.pendingWithdrawShares, InsRecOff.withdrawUnlockSlot,
    InsRecOff.withdrawRequestSlot, InsRecOff.exitCapPayout] at *
  all_goals svm_raw_read

/-- The explicit state after the three field stores. -/
def effPre (tM : SvmState) (rData pData : Ptr) (burn curSh totSh : UInt64) : SvmState :=
  let t1 := tM.writeU64 (rData + InsRecOff.shares) (curSh - burn)
  let newMin := if curSh - burn == 0 then 0 else if t1.readU64 (rData + InsRecOff.minShares) ≤ curSh - burn then
    t1.readU64 (rData + InsRecOff.minShares) else curSh - burn
  (t1.writeU64 (rData + InsRecOff.minShares) newMin).writeU64 (pData + InsPoolOff.totalShares) (totSh - burn)

/-- The explicit state after the three field stores and the exit-queue commit. -/
def effState (tM : SvmState) (rData pData : Ptr) (burn curSh totSh delay capLimit : UInt64) : SvmState :=
  commitState (effPre tM rData pData burn curSh totSh) rData delay burn capLimit

/-- Write footprint of the effects: the receipt data and the pool's `totalShares`. -/
def Wfoot (rData pData : Ptr) (x : Ptr) : Prop := inSpanNat rData 136 x ∨ inSpan (pData + InsPoolOff.totalShares) 8 x

/-- Configuration kept, memory changed only on the stack and in `W`, bounded stack drop. -/
def WdKept (W : Ptr → Prop) (k : Nat) (s t : SvmState) : Prop := SameCfg s t ∧ MemStackOr s t W ∧ StackStep s t k

theorem effState_frame {tM : SvmState} {rData pData : Ptr} {burn curSh totSh delay capLimit : UInt64}
    (hr : inAccMem rData 136) (hp : inAccMem (pData + InsPoolOff.totalShares) 8) :
    SameCfg tM (effState tM rData pData burn curSh totSh delay capLimit) ∧
      MemStackOr tM (effState tM rData pData burn curSh totSh delay capLimit) (Wfoot rData pData) ∧
      (effState tM rData pData burn curSh totSh delay capLimit).stackSp = tM.stackSp := by
  exact ⟨(commitState_frame hr).1.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, MemStackOr.trans_same
    ((((wr136 hr _ _ _ (by decide)).trans_same (wr136 hr _ _ _ (by decide))).weaken fun _ => Or.inl).trans_same
      ((WireAuto.CpiBufAuto.memStackOr_writeU64 _ (Nat.le_of_lt hp.2)).weaken fun _ => Or.inr))
    ((commitState_frame hr).2.weaken fun _ => Or.inl), commitState_sp ..⟩

theorem mulDiv_bound {burn ins totSh : UInt64} (hle : burn ≤ totSh) :
    floorMulDiv burn.toNat ins.toNat totSh.toNat < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp hle)))
    ins.toNat_lt

/-- Market read, payout, the three field stores and the exit-queue commit: the stage equals the pay stage at the
    explicit effect state. -/
theorem wdPost_run {kind : UInt8} {pool receipt dex mkt destTok mint vault tokProg percProg : AccountView}
    {pData rData : Ptr} {burn curSh totSh delay capLimit ins minPayout : UInt64} {t : SvmState}
    (hIns : wdIns kind percProg mkt pData t = .ok ins t) (room : StackRoom t 8) (hr : inAccMem rData 136)
    (hp : inAccMem (pData + InsPoolOff.totalShares) 8) (hTot : totSh ≠ 0) (hle : burn ≤ totSh) :
    ∃ q tM, Math.mulDiv64 burn ins totSh t = .ok q tM ∧
      q.toNat = floorMulDiv burn.toNat ins.toNat totSh.toNat ∧
      wdPost kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData burn curSh totSh delay
        capLimit minPayout t = (if minPayout ≤ (if q ≤ capLimit then q else capLimit) then
          wdPay kind pool dex mkt destTok mint vault tokProg percProg pData burn
          (if q ≤ capLimit then q else capLimit) (totSh - burn) ins
          (effState tM rData pData burn curSh totSh delay capLimit)
          else .err IErr.minPayoutNotMet tM) ∧
      WdKept (Wfoot rData pData) 8 t (effState tM rData pData burn curSh totSh delay capLimit) ∧
      MemStackOr t tM (fun _ => False) := by
  obtain ⟨q, tM, run, cfg, mem, stk, val⟩ := Run.mulDiv (b := ins) hTot (mulDiv_bound hle) room
  refine ⟨q, tM, run, val, ?_, ⟨(effState_frame hr hp).1.trans cfg, (mem.weaken fun _ h => h.elim).trans_same
    (effState_frame hr hp).2.1, PeelFrameAuto.StackStep.trans_sp_eq stk (effState_frame hr hp).2.2⟩, mem⟩
  unfold wdPost
  rw [bind_same hIns, bind_run run]
  by_cases hmin : minPayout ≤ (if q ≤ capLimit then q else capLimit)
  · rw [ite_eq_left hmin, bind_same (guard (decide_eq_true hmin)), bind_store,
      bind_same (fwd_loadU64 _ _ _).run, bind_store, bind_store, bind_run (commit_eq _ _ _ _ _)]
    rfl
  · simp only [hmin, bind, SolanaM.bind, SolanaM.require, SolanaM.fail, decide_false, Bool.false_eq_true,
      ↓reduceIte]

theorem commitState_pc {T : SvmState} {r : Ptr} {d b c : UInt64} (h : inAccMem r 136) :
    (commitState T r d b c).readU64 (r + InsRecOff.pendingWithdrawShares) =
      (if d > 0 then T.readU64 (r + InsRecOff.pendingWithdrawShares) - b
        else T.readU64 (r + InsRecOff.pendingWithdrawShares)) ∧
    (commitState T r d b c).readU64 (r + InsRecOff.exitCapPayout) =
      (if d > 0 then (if T.readU64 (r + InsRecOff.pendingWithdrawShares) - b == 0 then 0
        else T.readU64 (r + InsRecOff.exitCapPayout) - c) else T.readU64 (r + InsRecOff.exitCapPayout)) := by
  have hr := h.2
  unfold commitState
  repeat' split
  all_goals simp only [InsRecOff.pendingWithdrawShares, InsRecOff.withdrawUnlockSlot,
    InsRecOff.withdrawRequestSlot, InsRecOff.exitCapPayout, and_self] at *
  · exact ⟨by svm_raw_read, by svm_raw_read⟩
  · exact ⟨by svm_raw_read, (SvmState.readU64_writeU64_same ..).trans (congrArg (· - c) (by svm_raw_read))⟩

theorem eff_pc {tM : SvmState} {rData pData : Ptr} {burn curSh totSh delay capLimit : UInt64}
    (hr : inAccMem rData 136) (hp : inAccMem (pData + InsPoolOff.totalShares) 8)
    (hd : (pData + InsPoolOff.totalShares).toNat + 8 ≤ rData.toNat ∨
      rData.toNat + 136 ≤ (pData + InsPoolOff.totalShares).toNat) :
    (effState tM rData pData burn curSh totSh delay capLimit).readU64 (rData + InsRecOff.pendingWithdrawShares) =
      (if delay > 0 then tM.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn
        else tM.readU64 (rData + InsRecOff.pendingWithdrawShares)) ∧
    (effState tM rData pData burn curSh totSh delay capLimit).readU64 (rData + InsRecOff.exitCapPayout) =
      (if delay > 0 then (if tM.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn == 0 then 0
        else tM.readU64 (rData + InsRecOff.exitCapPayout) - capLimit)
        else tM.readU64 (rData + InsRecOff.exitCapPayout)) := by
  have hr2 := hr.2
  have pRd : ∀ off : UInt64, off.toNat = 88 ∨ off.toNat = 120 →
      (effPre tM rData pData burn curSh totSh).readU64 (rData + off) = tM.readU64 (rData + off) := fun off ho => by
    unfold effPre
    simp only [InsRecOff.shares, InsRecOff.minShares] at *
    svm_raw_read
  simp only [effState, commitState_pc hr, pRd InsRecOff.pendingWithdrawShares (Or.inl rfl),
    pRd InsRecOff.exitCapPayout (Or.inr rfl), and_self]

end Percolator.Verify.AbstractInsWithdrawExists

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsWithdrawExists."
