import Percolator.Verify.AbstractVaultWithdrawFullI
namespace Percolator.Verify.AbstractVaultWithdrawFull
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawMarket
private theorem b1b_full {a : Accs} {ix : LeanSVM.ByteSlice} (curSlot burnSh curSh totSh live mk nm : UInt64)
    (s0 w : SvmState) {kF q : Nat} {P : SvmState → Prop} (cost : QueueBudget a s0 q)
    (hF : MemStackOr s0 w (fun _ => False)) (pF : Plain s0 w) (sF : StackStep s0 w kF)
    (room : StackRoom w 108) (lay : Lay a ix)
    (hBurn : burnSh = s0.readU64 (ix.ptr + 1)) (qh : QueueHyp a ix curSlot s0)
    (fitL : curSh - burnSh = 0 → (s0.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
      (s0.readU64 (a.receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (T : ∀ u, PreCpiFull a burnSh curSh totSh (Wb1 a) (kF + q + 8) s0 u →
      ∃ v, hwCpi a (expectedPayoutOf a ix live s0) mk nm u = .ok () v ∧ P v) :
    ∃ v, hwB1b a curSlot burnSh curSh totSh live mk nm w = .ok () v ∧ P v := by
  unfold hwB1b
  obtain ⟨t0, hq0, lsq⟩ := pvQueuedPayout_full (live := live) lay hF qh (room.mono (by omega))
  rw [← hBurn] at hq0
  have queueStep : StackStep w t0 q := by
    rcases cost with rfl | hd
    · exact lsq.step
    · rw [rd64_sub (off := PvOff.withdrawDelaySlots) hF lay.mV av_false (by decide), hd, pvq_zero] at hq0
      cases ((pure_ok_iff ..).mp hq0).2
      exact StackStep.refl _ _
  have frQ := hF.trans_same lsq.frame
  obtain ⟨t1, h1, f1t, pl1, sp1⟩ := accrue_ex_tight (AccountView.dataPtr a.receipt) curSlot t0 lay.mR
  have f1 : MemStackOr t0 t1 (fun x => inSpan (AccountView.dataPtr a.receipt) 152 x) :=
    f1t.weaken fun x hx => by
      simpa only [u64_add_0] using inSpan_sub_base (sz := 152) lay.mR (off0 := 0) (len0 := 152) (off := 136) (len := 16)
        (by decide) (by decide) (by decide) x hx
  have mt := inAccMem_sub lay.mV (off := PvOff.totalShares) (w := 8) (by decide)
  let t2 := t1.writeU64 (AccountView.dataPtr a.vault + PvOff.totalShares) (totSh - burnSh)
  have fr2 : MemStackOr s0 t2 (fun x => inSpan (AccountView.dataPtr a.receipt) 152 x ∨
      inSpan (AccountView.dataPtr a.vault + PvOff.totalShares) 8 x) :=
    (frQ.trans (f1.trans (CpiBufAuto.memStackOr_writeU64 _ mt.noWrap))).weaken fun x hx => hx.elim False.elim id
  have mR240 := inAccMem_rec240 lay.mHr lay.mR
  have e1 := CpiBufAuto.readU64_outside_writes fr2 (CpiBufAuto.inAccMem_hdr_lamports lay.mHo) (fun x hx hw => hw.elim
    (fun h => (av_disj_sub_symm (s1 := 88) lay.mHo mR240 lay.d1 (o1 := ABI.accLamportsOffset)
        (w1 := 8) (o2 := ABI.accDataOffset) (w2 := 152) (by decide) (by decide)) x hx h)
    (av_disj_sub_symm (s1 := 88) lay.mHo lay.mV lay.dVO (o1 := ABI.accLamportsOffset) (w1 := 8)
      (o2 := PvOff.totalShares) (w2 := 8) (by decide) (by decide) x hx))
  have e2 := CpiBufAuto.readU64_outside_writes fr2 (CpiBufAuto.inAccMem_hdr_lamports lay.mHr) (fun x hx hw => hw.elim
    (fun h => (av_same_sub mR240 (o1 := ABI.accLamportsOffset) (w1 := 8)
        (o2 := ABI.accDataOffset) (w2 := 152) (by decide) (by decide) (by decide)) x hx h)
    (av_disj_sub_symm mR240 lay.mV lay.dVR (o1 := ABI.accLamportsOffset) (w1 := 8)
      (o2 := PvOff.totalShares) (w2 := 8) (by decide) (by decide) x hx))
  have hQ0 : ∀ {off : Ptr}, off.toNat + 8 ≤ 128 →
      t2.readU64 (AccountView.dataPtr a.receipt + off) = s0.readU64 (AccountView.dataPtr a.receipt + off) :=
    fun {off} hhi => by
      have mO := inAccMem_sub lay.mR (off := off) (w := 8) (by omega)
      have hV2 := CpiBufAuto.readU64_outside_writes
        (CpiBufAuto.memStackOr_writeU64 (s := t1) (totSh - burnSh) mt.noWrap) mO (av_data lay.mHr lay.mR (by
          simpa only [u64_add_0] using av_disj_sub_symm mR240 lay.mV lay.dVR (o1 := 0) (w1 := 240)
            (o2 := PvOff.totalShares) (w2 := 8) (by decide) (by decide)) (Nat.le_trans hhi (by decide)))
      have hNotIn := CpiBufAuto.readU64_outside_writes f1t mO (av_same_sub (sz := 152) lay.mR
        (Nat.le_trans hhi (by decide)) (by decide) (Or.inl (Nat.le_trans hhi (by decide))))
      exact hV2.trans (hNotIn.trans ((lsq.readU64 mO).trans (CpiBufAuto.readU64_outside_writes hF mO av_false)))
  have eQP := hQ0 (off := PvRecOff.pendingWithdrawShares) (by decide)
  have eQE := hQ0 (off := PvRecOff.exitCapPayout) (by decide)
  have room' : StackRoom t2 8 := (lsq.step.trans (StackStep.of_eq sp1)).room_after (room.mono (by omega))
  obtain ⟨u, hu, fu, rqf⟩ : ∃ u, pvApplyWithdrawReceipt a.receipt a.owner (curSh - burnSh) burnSh t2 = .ok () u ∧
      MemStackOr t2 u (Wb2 a) ∧ RecQueueFacts a burnSh curSh t2 u := by
    by_cases hr : curSh - burnSh = 0
    · obtain ⟨u, hu, fu, k1, k2, k3, rdZero⟩ := apply_full_ext a.receipt a.owner burnSh t2 lay.mR lay.mHr lay.mHo
        lay.d1 (by simpa only [e1, e2] using fitL hr)
      exact ⟨u, hr ▸ hu, fu, ⟨fun h => absurd hr h, fun _ => ⟨k1, k2, k3⟩⟩, fun _ => ⟨rdZero _ (by decide) (by decide),
        rdZero _ (by decide) (by decide), rdZero _ (by decide) (by decide), rdZero _ (by decide) (by decide)⟩,
        fun h => absurd hr h⟩
    · obtain ⟨u, hu, fu, ksh, hDr, hPart⟩ := apply_partial_queue a.receipt a.owner (curSh - burnSh) burnSh t2 hr
        lay.mR room'
      exact ⟨u, hu, fu.weaken fun x hx => Or.inl (dsub lay.mHr x hx),
        ⟨fun _ => ksh, fun h => absurd h hr⟩, fun h => absurd h hr, fun _ => ⟨hDr, hPart⟩⟩
  obtain ⟨pl, st⟩ := app_pl a.receipt a.owner (curSh - burnSh) burnSh t2 () u room'.1 hu
  obtain ⟨v, hv, pv⟩ := T u ⟨(fr2.trans fu).weaken fun x hx => by
        rcases hx with (h | h) | h
        · exact Or.inl (Or.inl (dsub lay.mHr x h))
        · exact Or.inr h
        · exact Or.inl h,
      (pF.trans lsq.plain).trans ((pl1.trans ⟨_, _, rfl⟩).trans pl),
      ((sF.trans queueStep).trans (StackStep.of_eq sp1)).trans st,
      (CpiBufAuto.readU64_outside_writes fu mt (fun x hx hw => hw.elim
        (fun h => av_disj_sub lay.mV mR240 lay.dVR (o1 := PvOff.totalShares) (w1 := 8) (o2 := 0) (w2 := 240)
          (by decide) (by decide) x hx (by simpa only [u64_add_0] using h))
        (fun h => av_disj_sub lay.mV lay.mHo lay.dVO (o1 := PvOff.totalShares) (w1 := 8) (o2 := 0) (w2 := 88)
          (by decide) (by decide) x hx (by simpa only [u64_add_0] using h)))).trans
        (SvmState.readU64_writeU64_same _ _ _),
      RecQueueFacts.pre_eq rqf e1 e2 eQP eQE⟩
  refine ⟨v, ?_, pv⟩
  rw [bind_okV (rfl : loadU64 (AccountView.dataPtr a.vault) PvOff.withdrawDelaySlots w = .ok _ w),
    bind_okV hq0, bind_okV h1, bind_okV (fwd_storeU64 _ PvOff.totalShares _ t1 mt.noWrap).run]
  unfold hwB2
  exact (bind_ok_iff ..).mpr ⟨(), u, hu, hv⟩
structure PreReads (a : Accs) (ix : LeanSVM.ByteSlice) (s0 w : SvmState) : Prop where
  eI : w.readU64 (ix.ptr + 1) = s0.readU64 (ix.ptr + 1)
  eS : w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) =
    s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares)
  eT : w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) =
    s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)
  eLo : w.readU64 (a.owner + ABI.accLamportsOffset) = s0.readU64 (a.owner + ABI.accLamportsOffset)
  eLr : w.readU64 (a.receipt + ABI.accLamportsOffset) = s0.readU64 (a.receipt + ABI.accLamportsOffset)
  eCap : capOf a w = capOf a s0
theorem PreReads.of_stk {a : Accs} {ix : LeanSVM.ByteSlice} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun _ => False)) : PreReads a ix s t :=
  ⟨rd64_sub (sz := 9) f lay.mI av_false (by decide), rd64_sub (sz := 152) f lay.mR av_false (by decide),
    rd64_sub f lay.mV av_false (by decide),
    CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_lamports lay.mHo) av_false,
    CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_lamports lay.mHr) av_false, capOf_stk lay f⟩
theorem b1_full {a : Accs} (ix : LeanSVM.ByteSlice) (curSlot cap mk nm : UInt64)
    (s0 w : SvmState) {kF q : Nat} {P : SvmState → Prop} (cost : QueueBudget a s0 q)
    (hF : MemStackOr s0 w (fun _ => False)) (pF : Plain s0 w) (sF : StackStep s0 w kF)
    (room : StackRoom w 116) (lay : Lay a ix) (h : B1HypFull a ix w) (qh : QueueHyp a ix curSlot s0)
    (pr : PreReads a ix s0 w)
    (T : ∀ live u, live.toNat = floorMulDiv (s0.readU64 (ix.ptr + 1)).toNat cap.toNat
        (s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat →
      PreCpiFull a (s0.readU64 (ix.ptr + 1)) (s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
        (s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) (Wb1 a) (kF + 8 + q + 8) s0 u →
      ∃ v, hwCpi a (expectedPayoutOf a ix live s0) mk nm u = .ok () v ∧ P v) :
    ∃ v, hwB1 a ix curSlot cap mk nm w = .ok () v ∧ P v := by
  obtain ⟨hb, fitL, -⟩ := h
  unfold hwB1
  refine seq_ld rfl (seq_ld rfl (seq_ld rfl (seq_req hb ?_)))
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ : ((_ ∧ _) ∧ _) ∧ _ := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hb
  have fitL0 := fitL
  rw [pr.eI, pr.eS, pr.eLo, pr.eLr] at fitL0
  by_cases hc : (cap == 0) = true
  · simp only [hc, ↓reduceIte]
    refine seq_pure ?_
    rw [pr.eI, pr.eS, pr.eT]
    refine b1b_full curSlot _ _ _ 0 mk nm s0 w cost hF pF sF (room.mono (by omega)) lay rfl qh fitL0 fun u pc =>
      T 0 u ?_ ⟨pc.frame, pc.plain, pc.step.mono (by omega), pc.tot, pc.rqf⟩
    rw [beq_iff_eq.mp hc]
    simp only [UInt64.toNat_zero, floorMulDiv, Nat.mul_zero, Nat.zero_div]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine seq_mulP (UInt64.pos_iff_ne_zero.mp (UInt64.lt_of_le_of_lt (UInt64.zero_le)
        (UInt64.lt_of_lt_of_le h1 (UInt64.le_trans h2 h3)))) (Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _
        (UInt64.le_iff_toNat_le.mp (UInt64.le_trans h2 h3))) (UInt64.toNat_lt _))
      (room.mono (by omega)) fun r t fr pl hr => ?_
    rw [pr.eI, pr.eS, pr.eT]
    refine b1b_full curSlot _ _ _ r mk nm s0 t cost (hF.trans_same fr.2) (pF.trans pl) (sF.trans fr.1)
      (fr.1.room_after (room.mono (by omega))) lay rfl qh fitL0 fun u pc =>
      T r u (by rw [hr, pr.eI, pr.eT]) ⟨pc.frame, pc.plain, pc.step, pc.tot, pc.rqf⟩
abbrev HdrN := Header
theorem HdrN.ofHdr {input : Ptr} {a : Accs} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState} :
    Hdr input a ix progId s → HdrN 11 input a ix progId s := id
/-- Extended layout hypotheses covering the 11 base accounts plus `0 ≤ k ≤ 8` trailing market accounts. -/
structure LayTrail (a : Accs) (ix : LeanSVM.ByteSlice) (mkts : List AccountView) : Prop where
  toLay : Lay a ix
  mM : ∀ m ∈ mkts, inAccMem m 88
  mMD : ∀ m ∈ mkts, inAccMem (AccountView.dataPtr m) MktOff.size.toNat
  dVM : ∀ m ∈ mkts, spansDisjoint (AccountView.dataPtr a.vault) PvOff.size m 88
  dVMD : ∀ m ∈ mkts, spansDisjoint (AccountView.dataPtr a.vault) PvOff.size (AccountView.dataPtr m) MktOff.size
/-- Execution contract for the additional withdrawal account geometry and live spot check.
    The check may allocate stack memory but preserves account bytes. Callers supply this
    contract for the immutable matcher and feeds serialized after the market accounts. -/
structure WithdrawSafety (a : Accs) (mkts : List AccountView) (n : UInt64) (s : SvmState) : Prop where
  count : ∀ w, MemStackOr s w (fun x => inSpan (AccountView.dataPtr a.vault +
    PvOff.totalPendingShares) 8 x) →
    pvDepositMktCount (AccountView.dataPtr a.vault) a.vaultPfl (n - 1) w =
      .ok (UInt64.ofNat mkts.length) w
  shape : (n > 11) = (UInt64.ofNat mkts.length > 0)
  bounds : n >= 11 + UInt64.ofNat mkts.length
  cpiCount : ∀ w, MemStackOr s w (fun x => inSpan (AccountView.dataPtr a.vault +
    PvOff.totalPendingShares) 8 x) →
    (if w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) == 0 then n - 11
      else UInt64.ofNat mkts.length) = UInt64.ofNat mkts.length
  aligned : ∀ w ctx, MemStackOr s w (fun x => inSpan (AccountView.dataPtr a.vault +
    PvOff.totalPendingShares) 8 x) → Plain s w →
    w.readU64 ctx = trailStartOf mkts → w.readU64 (ctx + 8) = AccountView.keyPtr a.percProg →
    w.readU64 (ctx + 16) = UInt64.ofNat mkts.length → StackRoom w 372 →
    w.stackSp.toNat % 8 = 0 →
    ∃ t, pvCheckDepositSpotAligned (AccountView.dataPtr a.vault) a.vaultPfl a.percProg ctx true w = .ok () t ∧
      LocalStackRun 256 w t
private theorem avo_trail_lt {p sz vData : Ptr} (mp : inAccMem p sz.toNat) (mv : inAccMem vData PvOff.size.toNat)
    (d : spansDisjoint vData PvOff.size p sz) :
    CpiBufAuto.Avoids p sz (fun x => inSpan (vData + PvOff.totalPendingShares) 8 x) := by
  simpa only [u64_add_0] using av_disj_sub_symm mp mv d (o1 := 0) (w1 := sz)
    (o2 := PvOff.totalPendingShares) (w2 := 8) (by simp) (by decide)
/-- The general case budgets 192 bytes for the leg scan and 256 for authenticated pairs. -/
theorem checkedMarkets {n : UInt64} {a : Accs} {ix : LeanSVM.ByteSlice} {mkts : List AccountView}
    {s : SvmState} (layT : LayTrail a ix mkts)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (safe : WithdrawSafety a mkts n s) :
    Ready a n (trailStartOf mkts) (UInt64.ofNat mkts.length) s.slot 448 s := by
  intro w f plain
  obtain ⟨_, mV, _, _, _, mP, mHp, mHg, _, _, _, _, _, dVP, _, dVHp, dVHg⟩ := layT.toLay
  have fw := fh.mem_frame f mV mP mHp mHg mHg layT.mM layT.mMD
    (av_same_sub mV (by decide) (by decide) (by decide))
    (avo_trail_lt mP mV dVP) (avo_trail_lt mHp mV dVHp) (avo_trail_lt mHg mV dVHg) (avo_trail_lt mHg mV dVHg)
    (fun m hm => avo_trail_lt (layT.mM m hm) mV (layT.dVM m hm))
    (fun m hm => avo_trail_lt (layT.mMD m hm) mV (layT.dVMD m hm))
  refine ⟨safe.count w f, ?_, ?_, safe.cpiCount w f, safe.bounds, ?_⟩
  · simp only [safe.shape]
    exact mktStart_eval fw.mktsLen fw.mktsAt
  · exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq
      (u64_ofNat_toNat_lt (Nat.lt_of_le_of_lt fh.mktsLen (by decide)))) fh.mktsLen)
  intro t ctx frame pt hi sp start key count room align
  have fresh := fw.mem_frame frame mV mP mHp mHg mHg layT.mM layT.mMD
    av_false av_false av_false av_false av_false (fun _ _ => av_false) (fun _ _ => av_false)
  obtain ⟨u, nav, step⟩ := loadFreshPvNav_ok mV mP mHp mHg layT.mM layT.mMD
    hi (sp ▸ Nat.le_refl _) (room.mono (by decide)) start key count fresh
  have keep (off : UInt64) (ho : off.toNat + 8 ≤ 24) :
      u.readU64 (ctx + off) = t.readU64 (ctx + off) := by
    have := UInt64.toNat_lt STACK_MEM_HI
    have eq := u64_add_toNat_noWrap (a := ctx) (b := off) (by omega)
    exact step.readU64_above (by rw [sp, eq]
                                 omega) (by omega)
  obtain ⟨v, spot, st⟩ := safe.aligned u ctx
    (f.trans_same ((frame.trans_same step.frame).weaken fun _ h => False.elim h))
    ((plain.trans pt).trans step.plain) (by simpa using (keep 0 (by decide)).trans start)
    ((keep 8 (by decide)).trans key) ((keep 16 (by decide)).trans count)
    (step.step.room_after room) (step.aligned align)
  exact ⟨_, u, v, nav, spot, step.frame.trans_same st.frame, step.plain.trans st.plain,
    (step.step.trans st.step).mono (by decide)⟩
theorem branch {α : Type} (p : Prop) [Decidable p] (yes no : SolanaM α)
    (f : α → SolanaM Unit) : (if p then yes >>= f else no >>= f) = ((if p then yes else no) >>= f) := by
  split
  all_goals rfl
end Percolator.Verify.AbstractVaultWithdrawFull
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawFull."
