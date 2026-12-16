import Percolator.Verify.AbstractWindDownLosingLegL

namespace Percolator.Verify.AbstractWindDownLosingLeg
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs
local macro "peel_verify_mkt_fresh " ctx:ident h1:term:arg h2:term:arg h3:term:arg h4:term:arg h5:term:arg : tactic =>
  `(tactic| (
    unfold Core.Kernels.verifyLegMktFresh
    refine bind_step ((loadU64_ok_iff $ctx 0 _ ..).mpr ⟨(u64_add_0 $ctx ▸ $h1).symm, rfl⟩)
      (bind_step ((loadU64_ok_iff $ctx 8 _ ..).mpr ⟨($h2).symm, rfl⟩)
      (bind_step ((loadU64_ok_iff $ctx 16 1 ..).mpr ⟨($h3).symm, rfl⟩)
      (bind_step ((loadU64_ok_iff $ctx 24 _ ..).mpr ⟨($h4).symm, rfl⟩)
      (bind_step ((loadU64_ok_iff $ctx 32 _ ..).mpr ⟨($h5).symm, rfl⟩) ?_))))
    rw [ite_eq_left (by decide)]))
/-- **Constructive `ClearDeadLeg` (`Op 13`) on a losing or bankrupt-marked leg (`sf > 0`, `OI > 0`)**:
    executes compiled `Core.TradeAndLiqOps.handleClearDeadLeg` and `Core.dispatch` cleanly, runs the exact
    `settleFirewallLoss` waterfall, runs `checkAllLegsFreshLoop` across mixed solvent + bankrupt-probed siblings
    via trailing markets, reduces the leg's side (`closeWdM`), zeroes the slot to `zeroLeg`, keeps other accounts. -/
losing_op13_theorem op13_clearDeadLeg_losing_constructive :
    let metas := trailMetas dexKey mktKey pflKey trailing
    ∃ t, Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO (serializeTx c metas [] clearDeadIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO (serializeTx c metas [] clearDeadIx pid) = .ok () t ∧
      let post := commitTx c metas [] t
      let D0 := Dex.readBytes d.data
      let M0 := Market.readBytes m.data
      let H0 := PortfolioHeader.readBytes f.data
      let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧ d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = losingClearedD D0 M0 L0 H0 ∧ Market.readBytes m'.data = losingClearedM M0 L0 H0 ∧
        PortfolioHeader.readBytes f'.data = losingClearedH H0 L0 ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = Core.Kernels.Specs.zeroLeg ∧
        ∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  intro metas
  let n := metas.length
  let S : LocalTxSetup c metas [] clearDeadIx pid :=
    trailExitSetup pid (by decide) htrLen distinct hd hm hf size fun k hk =>
      let ⟨a, ha, _, hsz, _⟩ := (hTr k hk).acct
      ⟨a, ha, hsz⟩
  let b : TxSlotBundle c metas [] clearDeadIx pid n := S.slots
  have hnEq : n = 3 + trailing.length := by simp [n, metas, trailMetas_length]
  have hn3 : 3 ≤ n := by omega
  obtain ⟨active, marketId, marketKey, openSide, positive⟩ := target
  obtain ⟨pf, hNd, hKeysTr, _, checks, rd, trRd, epi⟩ :=
    trailExitFacts S hd hm hf owner size magic linked idxLt first ⟨active, marketId, marketKey⟩ hTr
  obtain ⟨clk, clock, clockFrame, hspv⟩ := clock_sample b
  obtain ⟨pre, _⟩ := rd _ (MemStackOr.refl _ _)
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  have room : StackRoom clk 344 := by
    rw [MathSpecs.StackRoom, hspv]
    decide
  let D0 := Dex.readBytes d.data
  let M0 := Market.readBytes m.data
  let H0 := PortfolioHeader.readBytes f.data
  let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
  obtain ⟨-, ePb, eFd, eLd, eCapDeb, -⟩ := shortfall_pos_of_lt (lt_of_shortfall_pos hSf)
  obtain ⟨hE1, hQm, hDm, hQi, hDi, hMm, hIm⟩ := marginFits
  obtain ⟨sA, nM, nI, hSettle, hnM, hnI, cA, stA, -⟩ := settle_losing_win_run pf idxLt c.slot true c0
    (room.mono (by omega)) winddown openSide positive hLt (fun _ => rfl) (ePb.symm ▸ hPbLe)
    (by rw [ePb, eFd, eLd]
        exact hLock)
    (eCapDeb.symm ▸ hCapDebLe.2) hTBuf (eCapDeb ▸ hIns) (eCapDeb ▸ hTIns) (eCapDeb ▸ hPool) (eCapDeb ▸ hRes)
    hE1 hQm hDm hQi hDi hMm hIm hLock hCap
  let D1 := losingClearedD D0 M0 L0 H0
  let Mwf := waterfallM M0 (minU (lossOf L0 M0) L0.posPnl) (bufChargeOf L0 M0 H0) (capDebOf L0 M0 H0)
  obtain ⟨wfMag, -, -, -, wfMp, wfLos, -, wfMm, wfMin, wfOiL, wfOiS, wfRawL, wfRawS, wfKL, wfKS, wfAct, -, -⟩ :=
    waterfallM_unchanged_fields M0 (minU (lossOf L0 M0) L0.posPnl) (bufChargeOf L0 M0 H0) (capDebOf L0 M0 H0)
  let H0' := { H0 with capital := 0, totalLockedMm := H0.totalLockedMm - L0.lockedMm }
  let L0' := { { { L0 with entryK := kSideOf L0 M0 } with posPnl := 0 } with lockedMm := 0 }
  let H1 := syncH H0' L0' nM nI
  let L1 := syncL L0' M0.lastOracleSlot H0' c.slot nM nI
  have hSyncHCap0 : H1.capital = 0 :=
    congrArg (fun p => p.2.1) (lockRebal_zero_cap nM (H0.totalLockedMm - L0.lockedMm))
  have hSyncLLk0 : L1.lockedMm = 0 :=
    congrArg Prod.fst (lockRebal_zero_cap nM (H0.totalLockedMm - L0.lockedMm))
  have cA1 : Ctx clk sA (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (Core.Kernels.legPtrAt (b.dataPtr 2) idx)
      D1 Mwf H1 L1 :=
    cA.cc rfl rfl (by simp only [H1, H0', L0', L0, M0, H0, ePb, eFd, eLd, UInt64.sub_self])
      (by simp only [L1, H0', L0', L0, M0, H0, ePb, eFd, eLd, UInt64.sub_self])
  have hSpA : StackRoom sA 296 := StackStep.room_after (need := 296) (k := 48) room stA
  have ⟨hSpLoA, hSpHiA⟩ := hSpA
  have hStkHiCap : STACK_MEM_HI.toNat + 8 ≤ 2 ^ 64 := by decide
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  let f3 : Fin 3 → Fin metas.length := fun i => ⟨i.val, by omega⟩
  have hWritesA : MemStackOr b.sPre sA (b.inDirtyDataSlots [0, 1, 2]) :=
    MemStackOr.stack_then clockFrame ((op17_wall_of_ctx (pf.leg idxLt) cA1).weaken fun _ =>
      trail_wall_slots b hn3 (hNd (f3 0)) (hNd (f3 1)) (hNd (f3 2))
        (slot_acct b (i := f3 0) hd ▸ Nat.le_of_eq size.1.symm)
        (slot_acct b (i := f3 1) hm ▸ Nat.le_of_eq size.2.1.symm)
        (slot_acct b (i := f3 2) hf ▸ Nat.le_of_eq size.2.2.symm) idxLt pf.vp)
  obtain ⟨hNumA, hHdrA, -, -, -, -⟩ := trRd sA hWritesA
  let arr := sA.stackSp - 8
  let ts := if 0 < trailing.length then b.slotPtr 3 else 0
  let tc := UInt64.ofNat trailing.length
  let sCtx := freshSetupState (b.slotPtr 1) b.progIdPtr ts tc sA
  let ctx := sCtx.stackSp
  have hSetup := freshSetup_exists (b.slotPtr 1) b.progIdPtr ts tc sA (hSpA.mono (by omega))
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hArrToNat : arr.toNat = sA.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  have hCtxToNat : ctx.toNat = sA.stackSp.toNat - 48 := by
    rw [show ctx = arr - 40 from rfl, u64_sub_toNat_noWrap (by omega), hArrToNat]
    omega
  have hCtxFields := freshSetup_fields (b.slotPtr 1) b.progIdPtr ts tc arr ctx sA rfl rfl (hSpA.mono (by omega))
  have hTrPos : 0 < trailing.length →
      AccountView.nextCursor (b.slotPtr 2) (({ sA with stackSp := arr }).writeU64 arr (b.slotPtr 1)) =
      .ok (b.slotPtr 3) (({ sA with stackSp := arr }).writeU64 arr (b.slotPtr 1)) := fun _ =>
    nextCursor_of_hdrUnchanged (i := f3 2) (by
      omega) (hNd (f3 2)) fun x hx => by
      have hSl2 : ACC_MEM_LO.toNat ≤ (b.slotPtr (f3 2).val).toNat := (b.slot_info (hNd (f3 2))).1
      have hArr8 : (arr + 8).toNat = arr.toNat + 8 := u64_add_toNat_noWrap (by
        omega)
      have hMax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
      rw [SvmState.mem_writeU64_outside { sA with stackSp := arr } arr x (b.slotPtr 1)
        (UInt64.le_iff_toNat_le.mpr (by omega))
        (Or.inr (UInt64.le_iff_toNat_le.mpr (by
          have := hx.1
          omega)))]
      exact hHdrA (f3 2) x hx
  let P (k : Nat) (t : SvmState) : Prop :=
    t.stackSp.toNat ≤ ctx.toNat ∧
    SymExec.MemBelowBoundOr ctx.toNat sCtx t (fun _ => False) ∧
    StackRoom t (56 + (8 - k) * 24)
  have hMemStackOfP : ∀ {k t}, P k t → MemStackOr sA t (fun _ => False) := fun ⟨_, hBelow, _⟩ =>
    hSetup.2.2.2.trans_same fun x hx => hBelow x fun h =>
      h.elim (fun hlt => hx (Or.inl (Nat.lt_of_lt_of_le hlt (by omega)))) False.elim
  have hCtxT : ∀ {k t}, P k t →
      t.readU64 ctx = b.progIdPtr ∧ t.readU64 (ctx + 8) = arr ∧ t.readU64 (ctx + 16) = 1 ∧
      t.readU64 (ctx + 24) = ts ∧ t.readU64 (ctx + 32) = tc ∧ t.readU64 arr = b.slotPtr 1 := by
    intro k t ⟨_, hBelow, _⟩
    have eqO (off : UInt64) (ho : off.toNat + 8 ≤ 48) : t.readU64 (ctx + off) = sCtx.readU64 (ctx + off) := by
      have := u64_add_toNat_noWrap (a := ctx) (b := off) (by omega)
      exact readU64_of_belowBound hBelow (by omega) (by omega)
    exact ⟨(readU64_of_belowBound hBelow (Nat.le_refl _) (by omega)).trans hCtxFields.1,
      (eqO 8 (by decide)).trans hCtxFields.2.1, (eqO 16 (by decide)).trans hCtxFields.2.2.1,
      (eqO 24 (by decide)).trans hCtxFields.2.2.2.1, (eqO 32 (by decide)).trans hCtxFields.2.2.2.2.1,
      (readU64_of_belowBound hBelow (by omega) (by omega)).trans hCtxFields.2.2.2.2.2⟩
  have pCtxOf : ∀ {k t}, P k t → Ctx clk t (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (Core.Kernels.legPtrAt (b.dataPtr 2) idx) D1 Mwf H1 L1 := fun hk =>
    cA1.stackOnly (pf.leg idxLt) (hMemStackOfP hk)
  have pOtherLeg : ∀ {j : UInt64} {k t}, j.toNat < 8 → j ≠ idx → P k t →
      Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) j) = portfolioLayout.readSlotBytes f.data j.toNat := by
    intro j k t hj hne ht
    refine (Ctx.other_leg pf idxLt hj hne.symm (pCtxOf ht)).trans ((leg_read_of_frame pf.vp hj clockFrame).trans ?_)
    have ha2 := slot_acct b (i := f3 2) hf
    rw [← ha2]
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, portfolioLayout.slotPtr_eq_slotAddr,
      UInt64.ofNat_toNat] using!
      S.readArray (f3 2) legLayout portfolioLayout.elem (ha2 ▸ Nat.le_of_eq size.2.2.symm) (by decide) (j := j.toNat) hj
  obtain ⟨sEnd, hLoopRun, hLoopPost⟩ := checkAllLegsFreshLoop_live_compose (b.dataPtr 2) ctx c.slot 0 sCtx P
    ⟨Nat.le_refl _, SymExec.MemBelowBoundOr.refl _ _ _, by
      rw [MathSpecs.StackRoom, show sCtx.stackSp = ctx from rfl]
      omega⟩
    hSetup.2.1 (fun j t _ hj ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.mono (by omega)⟩)
    (fun j t _ hj ht ha hs => by
      by_cases he : j = idx
      · subst he
        rw [(pCtxOf ht).rl]
        simp only [L1, syncL]
      · have hLegJ := pOtherLeg hj he ht
        rw [hLegJ] at ha hs ⊢
        exact (hSib j.toNat hj (fun e => he (UInt64.toNat_inj.mp e)) ha hs).2.stamped)
    (fun j t _ hj ht ha hs => by
      obtain ⟨_, hHdrT, hTraT, hOwn1T, hLen1T, hKey1T⟩ :=
        trRd t (hWritesA.trans_same ((hMemStackOfP ht).weaken fun _ => False.elim))
      have hCtT := hCtxT ht
      have cT := pCtxOf ht
      have hRoom24 : StackRoom t 24 := ht.2.2.mono (by omega)
      by_cases he : j = idx
      · subst j
        have hArr := findMktInArrLoop_hit0 hCtT.2.2.2.2.2 (by
          change readPubkey t (AccountView.keyPtr (b.slotPtr 1)) =
            (Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) idx)).market
          rw [hKey1T, congrArg Leg.market cT.rl]
          exact marketKey.symm)
        have wfEq := waterfallM_eval_eq L1 M0 (minU (lossOf L0 M0) L0.posPnl) (bufChargeOf L0 M0 H0) (capDebOf L0 M0 H0)
        have hEffWf : effNat L1 Mwf = effNat L0 M0 :=
          wfEq.1.trans (by simp only [effNat, L1, syncL, L0'])
        have hMmWf : newMarginNat L1 Mwf Mwf.mmBps = newMarginNat L0 M0 M0.mmBps :=
          wfEq.2.2.trans (by
            simp only [newMarginNat, marginAdlFloorNat, adlDustNat, marginReqNat, effNat, L1, syncL, L0'])
        obtain ⟨u, hVf, _, _⟩ := verifyLegFreshAgainstMkt_solvent_exists (b.dataPtr 2)
          (Core.Kernels.legPtrAt (b.dataPtr 2) idx) (b.slotPtr 1) b.progIdPtr c.slot (pf.leg idxLt).vl
          cT.rl cT.rm hOwn1T hLen1T (wfMag.trans magic.2.1) (by simpa only [L1, syncL, L0'] using openSide)
          (by simpa only [L1, syncL, L0'] using positive) (by simp only [L1, syncL])
          ((by simp only [TypedGeneralLiveness.kSideOf, L1, syncL, L0'] :
              L1.entryK = TypedGeneralLiveness.kSideOf L1 M0).trans wfEq.2.1.symm)
          (by
            by_cases hOr : M0.lastOracleSlot = c.slot
            · exact Or.inr (by simp [L1, syncL, hOr])
            · exact Or.inl (wfLos.symm ▸ hOr))
          (by
            rw [show L1.cachedMm = nM from by simp only [L1, syncL], hMmWf]
            exact hnM)
          hRoom24 (wfMp ▸ hEffWf.symm ▸ hE1) (by
            rw [hEffWf]
            simp only [L1, syncL, L0']
            rw [wfMp, wfMm, wfOiL, wfOiS, wfRawL, wfRawS]
            exact hDm)
        have hSl1Ne0 : b.slotPtr 1 ≠ 0 :=
          slotPtr_ne_zero (i := f3 1) b (hNd (f3 1))
        have hRun : Core.Kernels.verifyLegMktFresh (b.dataPtr 2) (Core.Kernels.legPtrAt (b.dataPtr 2) idx)
            ctx c.slot false t = .ok () u := by
          peel_verify_mkt_fresh ctx hCtT.1 hCtT.2.1 hCtT.2.2.1 hCtT.2.2.2.1 hCtT.2.2.2.2.1
          refine bind_step hArr ?_
          dsimp only
          rw [ite_eq_left (bne_iff_ne.mpr hSl1Ne0)]
          exact bind_step rfl (bind_step (guard (bne_iff_ne.mpr hSl1Ne0)) hVf)
        exact ⟨u, hRun, fresh_step_next ht.1 ht.2.1 ht.2.2 idxLt (verifyLegMktFresh_stepFrame hRun hRoom24)⟩
      · have hLegJ := pOtherLeg hj he ht
        have ⟨hRawPos, hSibJ⟩ := hSib j.toNat hj (fun e => he (UInt64.toNat_inj.mp e)) (hLegJ ▸ ha) (hLegJ ▸ hs)
        obtain ⟨u, hRun, hFr⟩ := verifyLegMktFresh_mem (arr := arr) b hnEq rfl hNd hKeysTr
          (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).2).2 hTr
          hKey1T hHdrT hTraT hCtT (pf.leg hj).vl (pf.vp.mono (by decide)) hLegJ cT.rh
          ⟨hSibJ.idxTr, hSibJ.neMkt, hSibJ.stamped, fun m' hm' =>
            (hSibJ.kind m' hm').elim Or.inl fun hBk => Or.inr ⟨hBk.1, hBk.2.1, by
              rw [hSyncHCap0, UInt64.toNat_zero]
              omega⟩⟩
          hSibJ.neMkt (hLegJ ▸ hs) hRawPos hRoom24
        exact ⟨u, hRun, fresh_step_next ht.1 ht.2.1 ht.2.2 hj hFr⟩)
  obtain ⟨sC1, hCloseRun, hCloseSt, cC1⟩ := close_wd_run_clean (pf.leg idxLt)
    (cA1.stackOnly (pf.leg idxLt) (hMemStackOfP hLoopPost)) L0.side L0.rawBasis
    (hLoopPost.2.2.mono (by omega)) (by
      rw [wfRawL, wfRawS]
      exact rawFits)
  obtain ⟨sC2, hSideRun, sp2, cC2⟩ := ctx_set_Leg_side (pf.leg idxLt) cC1 SIDE_FLAT
  obtain ⟨sC3, hRawRun, sp3, cC3⟩ := ctx_set_Leg_rawBasis (pf.leg idxLt) cC2 0
  have cw := closeWdM_unchanged_fields Mwf L0.side L0.rawBasis
  obtain ⟨_, sC4, hActRun, sp4, cC4⟩ := ctx_sub_Market_activeLegs (pf.leg idxLt) cC3 1 (by
    rw [cw.2.2.2.2.2.2.2.2.2.2.2.1, wfAct]
    exact legsLeft)
  obtain ⟨sC5, hSyncRun, _, cC5⟩ := sync_flat_zero_run pf idxLt c.slot cC4
    ((StackStep.room_after (need := 40) (k := 16) hLoopPost.2.2 hCloseSt).of_sp_eq (sp4.trans (sp3.trans sp2)))
    rfl rfl hSyncLLk0 hSyncHCap0
  obtain ⟨sC6, hFreeRun⟩ := op17_freeLeg_total (b.dataPtr 2) idx sC5
  obtain ⟨w6, z6, _, _, hh6, dd6, mm6⟩ := freeLegIfEmpty_spec pf idx idxLt _ sC6 hFreeRun
  have hTcNat : tc.toNat = trailing.length := u64_ofNat_toNat_of_lt (by omega)
  have hRun : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
      (serializeTx c metas [] clearDeadIx pid) = .ok () sC6 := by
    refine bind_step (op13_unpack3 b hn3 hNd) (checks _ _ (bind_step (fieldRun Market.status pre.rm)
      (bind_step (guard ((Bool.or_eq_true _ _).mpr (Or.inr (beq_iff_eq.mpr winddown)))) (bind_step clock
        (scan _ _ (bind_step (fieldRun Leg.side c0.rl) (bind_step (fieldRun Leg.rawBasis c0.rl)
          (bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr openSide,
            decide_eq_true (UInt64.lt_iff_toNat_lt.mpr positive)⟩)) (bind_step hSettle ?_)))))))))
    rw [ite_eq_left ((u64_pos_iff_toNat_pos _).mpr hSf)]
    refine freshSetup_bind_run ACC_MEM_LO (b.dataPtr 2) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr ts tc
      (UInt64.ofNat n) c.slot sA sEnd sC6 _ ((rawLoadU64_ok_iff ..).mpr ⟨hNumA.symm, rfl⟩)
      (hnEq ▸ op13_tc_eq htrLen)
      (fun hgt => by
        have hp : 0 < trailing.length := hTcNat ▸ (u64_pos_iff_toNat_pos tc).mp hgt
        change AccountView.nextCursor (b.slotPtr 2) _ = .ok (if 0 < trailing.length then b.slotPtr 3 else 0) _
        rw [ite_eq_left hp]
        exact hTrPos hp)
      (fun hng => ite_eq_right fun hp => hng ((u64_pos_iff_toNat_pos tc).mpr (hTcNat.symm ▸ hp)))
      hLoopRun ?_
    rw [beq_iff_eq.mpr winddown]
    by_cases hb : (L0.side == SIDE_LONG) = true
    all_goals
      simp only [L0, hb, Bool.false_eq_true, ↓reduceIte] at hCloseRun ⊢
      exact bind_step hCloseRun (bind_step hSideRun (bind_step hRawRun
        (bind_step hActRun (bind_step hSyncRun hFreeRun))))
  refine ⟨sC6, hRun, (route_serialized bounds (by decide)).trans hRun, ?_⟩
  apply epi clk sC6 clockFrame
    ((op17_wall_of_ctx (pf.leg idxLt) cC5).trans_same
      (legWrites_wall (d := S.slots.dataPtr 0) (m := S.slots.dataPtr 1) (p := S.slots.dataPtr 2) w6))
  intro d' m' f' eD eM eH eL eO
  refine ⟨eD.trans (dd6.trans cC5.rd), by
      rw [eM, mm6, cC5.rm]
      unfold losingClearedM
      rw [cw.2.2.2.2.2.2.2.2.2.2.2.1, wfAct],
    ?_, eL.trans (z6 (by
      rw [cC5.rl]
      exact ⟨by simpa only [L1, syncL, L0'] using active, rfl, rfl, by simp only [L1, syncL, L0'], hSyncLLk0⟩)), eO⟩
  rw [eH, hh6, cC5.rh]
  simp only [losingClearedH, H1, L1, syncH, syncL, H0', L0', lockRebal_zero_cap]
  rw [tot_back (if H0.totalMm ≥ L0.cachedMm then H0.totalMm - L0.cachedMm else 0) nM (hnM ▸ hMm),
    tot_back (if H0.totalIm ≥ L0.cachedIm then H0.totalIm - L0.cachedIm else 0) nI (hnI ▸ hIm)]
end Percolator.Verify.AbstractWindDownLosingLeg
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingLeg."
