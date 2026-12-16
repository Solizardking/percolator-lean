import Percolator.Verify.AbstractVaultWithdrawFullJ
namespace Percolator.Verify.AbstractVaultWithdrawFull
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawMarket
private theorem nav_full {nAccounts : UInt64} (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (curSlot : UInt64) (s0 w : SvmState) {kF : Nat} {P : SvmState → Prop}
    (hF : MemStackOr s0 w (fun _ => False)) (pF : Plain s0 w) (sF : StackStep s0 w kF)
    {k qCost : Nat} (room : StackRoom w (24 + (k + 116))) (align : w.stackSp.toNat % 8 = 0)
    (lay : Lay a ix) (nh : NavHyp a ix curSlot w)
    (h : B1HypFull a ix w) (qh : QueueHyp a ix curSlot s0)
    (ready : Ready a nAccounts (trailStartOf mkts) (UInt64.ofNat mkts.length) curSlot k s0)
    (cost : QueueBudget a s0 qCost) (pr : PreReads a ix s0 w)
    (hPend0 : w.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
      s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares))
    (hRPend0 : w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) =
      s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (T : ∀ live u, live.toNat = floorMulDiv (s0.readU64 (ix.ptr + 1)).toNat (capOf a s0).toNat
        (s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat →
      PreCpiFull a (s0.readU64 (ix.ptr + 1)) (s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
        (s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) (Wall a) (kF + (40 + k + qCost)) s0 u →
      u.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
        s0.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
          (if s0.readU64 (ix.ptr + 1) ≥ s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            then s0.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            else s0.readU64 (ix.ptr + 1)) →
      ∃ v, hwCpi a (expectedPayoutOf a ix live s0) (trailStartOf mkts) (UInt64.ofNat mkts.length) u = .ok () v ∧ P v) :
    ∃ v, hwNav a nAccounts ix curSlot w = .ok () v ∧ P v := by
  unfold hwNav
  refine seq_ld rfl (seq_ld rfl (seq_add nh.fitU (seq_req nh.lock (seq_ld rfl (seq_ld rfl
    (seq_req nh.pre (seq_ld rfl (seq_ld rfl (seq_ld rfl (seq_sub nh.pend ?_))))))))))
  have mt := inAccMem_sub lay.mV (off := PvOff.totalPendingShares) (w := 8) (by decide)
  refine seq_u (Q := fun t => MemStackOr w t (fun x => inSpan (AccountView.dataPtr a.vault +
    PvOff.totalPendingShares) 8 x) ∧ t.stackSp = w.stackSp ∧
    t.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
      w.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
        (if w.readU64 (ix.ptr + 1) ≥ w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
          then w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
          else w.readU64 (ix.ptr + 1)) ∧ Plain w t)
    ⟨_, (fwd_storeU64 (AccountView.dataPtr a.vault) PvOff.totalPendingShares _ w mt.noWrap).run,
      CpiBufAuto.memStackOr_writeU64 _ mt.noWrap, rfl, SvmState.readU64_writeU64_same _ _ _, ⟨_, _, rfl⟩⟩
    fun t1 q => ?_
  obtain ⟨mI, mV, mR, mHr, mHo, mP, mHp, mHg, d1, dRP, dOP, dVR, dVO, dVP, dIV, dVHp, dVHg⟩ := id lay
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := vnums
  have rdh : ∀ {p : Ptr}, inAccMem p 8 →
      CpiBufAuto.Avoids p 8 (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
      t1.readU64 p = w.readU64 p := fun m av => CpiBufAuto.readU64_outside_writes q.1 m av
  have eI := rdh (inAccMem_sub mI (off := 1) (w := 8) (by decide)) (by avo)
  have eS := rdh (inAccMem_sub mR (off := PvRecOff.shares) (w := 8) (by decide)) (by avo)
  have eT := rdh (inAccMem_sub mV (off := PvOff.totalShares) (w := 8) (by decide)) (by avo)
  have eLo := rdh (CpiBufAuto.inAccMem_hdr_lamports mHo) (by avo)
  have eLr := rdh (CpiBufAuto.inAccMem_hdr_lamports mHr) (by avo)
  have eCap1 : capOf a t1 = capOf a s0 := by
    unfold capOf
    rw [rdh (inAccMem_sub mP (off := PflOff.capital) (w := 8) (by decide)) (by avo),
      rdh (inAccMem_sub mP (off := PflOff.totalLockedMm) (w := 8) (by decide)) (by avo)]
    exact pr.eCap
  have mR240 := inAccMem_rec240 mHr mR
  have avPendWb1 : CpiBufAuto.Avoids (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 (Wb1 a) :=
    fun x hx hw => by
      rcases hw with (hw | hw) | hw
      · exact av_disj_sub mV mR240 dVR (o1 := PvOff.totalPendingShares) (w1 := 8) (o2 := 0) (w2 := 240)
          (by decide) (by decide) x hx (by simpa only [u64_add_0] using hw)
      · exact av_disj_sub mV mHo dVO (o1 := PvOff.totalPendingShares) (w1 := 8) (o2 := 0) (w2 := 88)
          (by decide) (by decide) x hx (by simpa only [u64_add_0] using hw)
      · exact av_same_sub mV (by decide) (by decide) (by decide) x hx hw
  have e104 : PflOff.totalIm.toNat = 104 := rfl
  rw [← rdh (inAccMem_sub mP (off := PflOff.totalIm) (w := 8) (by decide)) (by avo)]
  have f1 : MemStackOr s0 t1 (pending a) := (hF.trans q.1).weaken fun _ hx => hx.elim False.elim id
  have market := ready t1 f1 (pF.trans q.2.2.2)
  have roomT : StackRoom t1 (24 + (k + 116)) := (StackStep.of_eq q.2.1).room_after (room.mono (by omega))
  unfold hwN2
  refine seq_ld market.countRun ?_
  rw [branch]
  refine seq_ld market.startRun ?_
  refine mk_mCtx_cps (trailStartOf mkts) a.percProg.keyPtr (UInt64.ofNat mkts.length) _ (roomT.mono (by omega))
    fun t st sp sub r0 r8 r16 => ?_
  refine seq_ld (show loadU64 (t1.stackSp - 24) 16 t = .ok (UInt64.ofNat mkts.length) t from by
    simp only [loadU64, rawLoadU64, r16]) (seq_req (by simp [market.limit]) ?_)
  rw [market.cpi]
  refine seq_req (decide_eq_true market.bounds) ?_
  obtain ⟨nav, u, v, run, guard, frame, pl, step⟩ := market.check t _ st.frame st.plain
    (by have := roomT.1
        have := roomT.2
        omega) sp r0 r8 r16 (st.step.room_after (roomT.mono (by omega))) (st.aligned (by rwa [q.2.1]))
  refine seq (Q := fun r z => r = (capOf a t, nav) ∧ z = u) ⟨_, _, run, rfl, rfl⟩ ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine seq_u ⟨v, guard, rfl⟩ fun z hz => ?_
  subst z
  rw [capOf_stk lay st.frame]
  have all := st.frame.trans_same frame
  refine b1_full ix curSlot _ _ _ t1 v (cost.frame lay f1) all (st.plain.trans pl) (st.step.trans step)
    (step.room_after (st.step.room_after (roomT.mono (by omega)))) lay ((h.heap lay q.1).stk lay all)
    (QueueHyp.heap lay q.1 (QueueHyp.stk lay hF qh)) (PreReads.of_stk lay all) fun live u hlive pc => ?_
  have e1I := eI.trans pr.eI
  have e1T := eT.trans pr.eT
  rw [e1I, eS.trans pr.eS, e1T] at pc
  have e2Pend := (rdh (inAccMem_sub mR (off := PvRecOff.pendingWithdrawShares) (w := 8) (by decide))
    (avRecPend_of_lay lay (by decide))).trans hRPend0
  have e2Ex := (rdh (inAccMem_sub mR (off := PvRecOff.exitCapPayout) (w := 8) (by decide))
    (avRecPend_of_lay lay (by decide))).trans (rd64_sub (sz := 152) hF mR av_false (by decide))
  unfold expectedPayoutOf
  rw [rdh (inAccMem_sub mV (off := PvOff.withdrawDelaySlots) (w := 8) (by decide)) (by avo),
    rd64_sub (off := PvOff.withdrawDelaySlots) hF mV av_false (by decide), e1I, e2Pend, e2Ex]
  exact T live u (by rw [hlive, e1I, e1T, eCap1])
    ⟨(f1.trans pc.frame).weaken fun _ hx => hx.elim Or.inr Or.inl, (pF.trans q.2.2.2).trans pc.plain,
      ((sF.trans (StackStep.of_eq q.2.1)).trans pc.step).mono (by omega), pc.tot,
      pc.rqf.pre_eq (eLo.trans pr.eLo) (eLr.trans pr.eLr) e2Pend e2Ex⟩
    (by rw [CpiBufAuto.readU64_outside_writes pc.frame mt avPendWb1, q.2.2.1, hPend0, pr.eI, hRPend0])
theorem withdrawPrefix {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState) {P : SvmState → Prop}
    {k q : Nat} (ready : Ready a nAccounts (trailStartOf mkts) (UInt64.ofNat mkts.length) s.slot k s)
    (cost : QueueBudget a s q)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s (40 + (24 + (k + 116)))) (align : s.stackSp.toNat % 8 = 0)
    (lay : Lay a ix) (nh : NavHyp a ix s.slot s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s)
    (T : ∀ live u, live.toNat = floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat
        (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat →
      PreCpiFull a (s.readU64 (ix.ptr + 1)) (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
        (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) (Wall a) (40 + (40 + k + q)) s u →
      u.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
        s.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
          (if s.readU64 (ix.ptr + 1) ≥ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            then s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            else s.readU64 (ix.ptr + 1)) →
      ∃ v, hwCpi a (expectedPayoutOf a ix live s) (trailStartOf mkts) (UInt64.ofNat mkts.length) u = .ok () v ∧ P v) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧ P v := by
  rw [handle_split]
  obtain ⟨hp, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
    g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27⟩ := hdr
  obtain ⟨e40, s40, q1, q2, q3, q4⟩ := clock_pre_hyps (room.mono (by omega)) align
  have tokFwd : checkSplTokenProg a.tokProg s = .ok () s := by
    simp only [Bool.and_eq_true, beq_iff_eq] at g22
    have hSpl : accKey s a.tokProg = splTokenProgId := by
      unfold accKey readPubkey AccountView.keyPtr
      simp only [AccountView.keyPtr, UInt64.add_zero] at g22
      rw [g22.1.1.1, g22.1.1.2, g22.1.2, g22.2]
      decide
    exact (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff a.tokProg PErr.invalidTokenProg s s).mpr ⟨rfl, Or.inl hSpl⟩
  unfold hwPre
  show ∃ u, _ ∧ _
  repeat
    svm_fwd_step using [fwd_of_eq hp, fwd_of_eq c1, fwd_of_eq c2, fwd_of_eq c3, fwd_of_eq c4, fwd_of_eq c5,
      fwd_of_eq c6, fwd_of_eq c7, fwd_of_eq c8, fwd_of_eq c9, fwd_of_eq c10, fwd_of_eq tokFwd]
  rename_i fmA rc w cert pAll pRc pSp pSlot pEp pEpoch pLs pTs fm1 fm
  have hF : MemStackOr s w (fun _ => False) := fm.weaken fun x hx => by simp at hx
  have hsp : w.stackSp = s.stackSp - 40 := by rw [pSp, e40]
  rw [show w.readU64 (s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608) + 0) = s.slot from by
    rw [UInt64.add_zero, pSlot]]
  have pS : Plain s w := Plain.trans ⟨_, _, rfl⟩ (PlainM.sysClock _ _ rc w (Nat.zero_le _) cert.run).1
  have sw : StackStep s w 40 := by
    unfold StackStep
    rw [hsp, s40]
    have := room.1
    omega
  have roomW := sw.room_after (need := 24 + (k + 116)) (room.mono (by omega))
  have alignW : w.stackSp.toNat % 8 = 0 := by
    rw [hsp, s40]
    have := room.1
    omega
  exact nav_full a mkts ix s.slot s w hF pS sw roomW alignW lay (nh.stk lay hF) (h.stk lay hF) qh
    ready cost (PreReads.of_stk lay hF) (rd64_sub hF lay.mV av_false (by decide))
    (rd64_sub (sz := 152) hF lay.mR av_false (by decide)) T
/-- CPS forward execution of generalized `PercolatorVault.handleWithdrawVault` with `0 ≤ k ≤ 8` markets.
    `WithdrawSafety` supplies the account geometry and framed execution of the live spot check.
    Open withdrawals serialize `12 + 2 * k` accounts, including matcher context and feeds, while
    the Core CPI receives only the `k` markets. Exits may be immediate or use a matured queue. -/
theorem handleWithdrawVault_full_cps {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState) {P : SvmState → Prop}
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 856) (align : s.stackSp.toNat % 8 = 0) (layT : LayTrail a ix mkts)
    (nh : NavHyp a ix s.slot s) (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s)
    (T : ∀ live u, live.toNat = floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat
        (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat →
      PreCpiFull a (s.readU64 (ix.ptr + 1)) (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
        (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) (Wall a) 536 s u →
      u.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
        s.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
          (if s.readU64 (ix.ptr + 1) ≥ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            then s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            else s.readU64 (ix.ptr + 1)) →
      ∃ v, hwCpi a (expectedPayoutOf a ix live s) (trailStartOf mkts) (UInt64.ofNat mkts.length) u = .ok () v ∧ P v) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧ P v := by
  exact withdrawPrefix input a mkts ix progId s (checkedMarkets layT fh safe) (q := 8) (Or.inl rfl)
    hdr (room.mono (by decide)) align layT.toLay nh h qh T
/-- All CPI accounts for `handleWithdrawVault`: the 7 base CPI accounts plus `0 ≤ k ≤ 8` trailing markets. -/
abbrev WViews (a : Accs) (mkts : List AccountView) : List AccountView :=
  vtViewsTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts
/-- All account headers read by the CPI payment premises (`WViews` plus `vault` and `percProg`). -/
abbrev WHdrs (a : Accs) (mkts : List AccountView) : List AccountView :=
  WViews a mkts ++ [a.vault, a.percProg]
/-- Memory-dependent premises of the generalized Core `WithdrawCollateral` CPI payment (`7 + k` accounts). -/
structure CpiMemHTrail (a : Accs) (mkts : List AccountView) (bump : UInt8) (s : SvmState) : Prop where
  nodup : ((WViews a mkts).map (accKey s)).Nodup
  wDex : SplTokenSpecs.accCallerWritable s a.dex = true
  wPfl : SplTokenSpecs.accCallerWritable s a.vaultPfl = true
  wDest : SplTokenSpecs.accCallerWritable s a.destTok = true
  wDexV : SplTokenSpecs.accCallerWritable s a.dexVault = true
  hnd : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker
  hc : TrailCursors (trailStartOf mkts) mkts s
  pdaEq : pdaDerive (pda3SeedsBytes TAG_PV_AUTH (readPubkey s (AccountView.keyPtr a.vault)) bump)
    s.callerProgramId = pubkeyToBytes (accKey s a.vaultAuthPda)
  offCurve : ConcreteIsOffCurvePda (accKey s a.vaultAuthPda)
  link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s a.percProg)) = true
  geom : VtGeomTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts
theorem inW {a : Accs} {mkts : List AccountView} :
    ∀ x ∈ [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg], x ∈ WViews a mkts :=
  fun _ hx => List.mem_append_left _ hx
theorem CpiMemHTrail.frame {a : Accs} {mkts : List AccountView} {bump : UInt8}
    {s P : SvmState} {W : Ptr → Prop} (h : CpiMemHTrail a mkts bump s)
    (f : MemStackOr s P W) (pl : Plain s P) (mem : ∀ x ∈ WHdrs a mkts, inAccMem x 88)
    (av : ∀ x ∈ WHdrs a mkts, CpiBufAuto.Avoids x 88 W) : CpiMemHTrail a mkts bump P := by
  obtain ⟨m, sp, rfl⟩ := pl
  have key : ∀ x ∈ WHdrs a mkts, accKey _ x = accKey s x := fun x hx => hdr_key_eq f (mem x hx) (av x hx)
  have dl : ∀ x ∈ WViews a mkts, _ = s.readU64 (x + ABI.accDataLenOffset) := fun x hx =>
    hdr_dlen_eq f (mem x (List.mem_append_left _ hx)) (av x (List.mem_append_left _ hx))
  have wr : ∀ x ∈ [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg],
      SplTokenSpecs.accCallerWritable s x = true → SplTokenSpecs.accCallerWritable _ x = true := fun x hx w =>
    writ_frame f rfl (mem x (List.mem_append_left _ (inW x hx))) (av x (List.mem_append_left _ (inW x hx))) w
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.geom
  refine ⟨(List.map_congr_left fun x hx => key x (List.mem_append_left _ hx)) ▸ h.nodup,
    wr _ (by simp) h.wDex, wr _ (by simp) h.wPfl, wr _ (by simp) h.wDest, wr _ (by simp) h.wDexV,
    fun x hx => (hdr_b0_eq f (mem x (List.mem_append_left _ (List.mem_append_right _ hx)))
      (av x (List.mem_append_left _ (List.mem_append_right _ hx)))).trans (h.hnd x hx),
    TrailCursors.mem_frame f mkts (fun x hx => mem x (List.mem_append_left _ (List.mem_append_right _ hx)))
      (fun x hx => av x (List.mem_append_left _ (List.mem_append_right _ hx))) h.hc,
    by rw [key a.vaultAuthPda (List.mem_append_left _ (inW _ (by simp))),
        show readPubkey _ (AccountView.keyPtr a.vault) = readPubkey s (AccountView.keyPtr a.vault) from
          key a.vault (by simp [WHdrs])]
       exact h.pdaEq,
    key a.vaultAuthPda (List.mem_append_left _ (inW _ (by simp))) ▸ h.offCurve,
    key a.percProg (by simp [WHdrs]) ▸ h.link,
    ⟨fun x hx => (dl x hx).symm ▸ g1 x hx, fun x hx => by
      have hx' : x ∈ WViews a mkts := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        all_goals exact inW _ (by simp)
      exact (dl x hx').symm ▸ g2 x hx,
      (dl a.vaultPfl (inW _ (by simp))).symm ▸ g3, (dl a.destTok (inW _ (by simp))).symm ▸ g4,
      (dl a.dexVault (inW _ (by simp))).symm ▸ g5⟩⟩
/-- Generalized payment premises for `7 + k` (`0 ≤ k ≤ 8`) CPI accounts at caller state `s`. -/
structure PayHypsTrail (a : Accs) (mkts : List AccountView) (s : SvmState) : Prop where
  hlen : mkts.length ≤ 8
  mem : ∀ x ∈ WHdrs a mkts, inAccMem x 88
  slots : ∀ x ∈ WViews a mkts, CallerAccount s x
  mems : CpiMemHTrail a mkts (s.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) s
  callerLen : s.callerProgramId.length = 32
  noBase : s.cpiBaselineMem = none
  avW : ∀ x ∈ WHdrs a mkts, CpiBufAuto.Avoids x 88 (Wall a)
  avF : ∀ x, CpiFoot s (WViews a mkts) x → ¬ inSpan a.receipt 240 x ∧ ¬ inSpan a.owner 88 x ∧
    ¬ inSpan (AccountView.dataPtr a.vault) PvOff.size x
/-- Generalized Core payment contract, stable under prefix-permitted memory (`Wall a`) and stack (`592`-byte)
    changes. -/
def PayContractTrail (a : Accs) (mkts : List AccountView) (pay : UInt64) (s : SvmState) : Prop :=
  ∀ P, MemStackOr s P (Wall a) → Plain s P → StackStep s P 592 →
    CoreVaultWithdrawTrailPaymentContract P a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg mkts pay
/-- Core payment contract with explicit `FiveImGateWords` (`5 × totalIm ≤ capital + totalLockedMm`). -/
def CoreVaultWithdrawTrailPaymentContract5x (s : SvmState)
    (percProg dex vaultPfl pda destTok mint dexVault tokProg : AccountView)
    (mkts : List AccountView) (amount : UInt64) : Prop :=
  Payment FiveImGateWords s percProg vaultPfl destTok dexVault
    (VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts) amount
end Percolator.Verify.AbstractVaultWithdrawFull
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawFull."
