import Percolator.Verify.AbstractWindDownLosingLegC

namespace Percolator.Verify.AbstractWindDownLosingLeg
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs
local macro "live_act " h:ident run:term : tactic => `(tactic| (
  refine afterAct rfl $run fun _ _ $h _ => ?_
  try dsimp only
  ctx_peel_step $h
  obtain ⟨⟨⟩, ⟨⟩⟩ := (pure_ok_iff ..).mp $h))
theorem syncLegMargins_act_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hF : SyncFits L M H) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M (syncH H L nM nI)
        (syncL L M.lastOracleSlot H curSlot nM nI) ∧
      StackStep s s' 40 ∧ LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  obtain ⟨hE1, _, hDm, _, hDi, hMm, hIm, hlock, hcap⟩ := hF
  let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨eff, sA, hEffRun, stA, memA⟩ := effQtyCeil_exists_clean L.rawBasis oi raw (hSp.mono (by omega))
  obtain ⟨eq, _⟩ := effQtyCeil_spec (hSp.mono (by omega)) hEffRun
  have val : eff.toNat = effNat L M := by simp [eq, effNat, hs, UInt64.pos_iff_ne_zero.mp hr, oi, raw]
  have roomA := StackStep.room_after (need := 16) (k := 8) (hSp.mono (by omega)) stA
  obtain ⟨n0, sB, hCm1, stB, memB⟩ := cmaf_exists_clean eff oi raw M.markPrice M.mmBps M.minMm roomA
    (val ▸ hE1) (val ▸ hDm)
  obtain ⟨mVal, _⟩ := computeMarginWithAdlFloor_spec roomA hCm1
  have roomB := StackStep.room_after (need := 16) (k := 24) hSp (stA.trans stB)
  obtain ⟨n1, sC, hCm2, _, memC⟩ := cmaf_exists_clean eff oi raw M.markPrice M.imBps M.minMm roomB
    (val ▸ hE1) (val ▸ hDi)
  obtain ⟨iVal, _⟩ := computeMarginWithAdlFloor_spec roomB hCm2
  have mm := newMargin_toNat val mVal rfl
  have im := newMargin_toNat val iVal rfl
  simp only [bne_iff_ne.mpr hs, decide_eq_true ((u64_pos_iff_toNat_pos L.rawBasis).mpr hr), Bool.true_and] at mm im
  have hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr
  have f := pf.leg hi
  have runBody : ExecAuto.ExecOk (Core.Kernels.syncLegMargins m p i curSlot) s (fun _ _ => True) := by
    refine syncLegMargins_rebal_exec pf hi curSlot c true eff n0 n1 hact
      (by simpa [Core.Kernels.activeEffQty] using hEffRun) memA hCm1 memB hCm2 memC
      (by simpa [Bool.true_and, ← mm] using hMm) (by simpa [Bool.true_and, ← im] using hIm) fun _ c _ => ?_
    generalize (if (true && decide (n0 < M.minMm)) = true then M.minMm else n0) = nM at mm ⊢
    by_cases hA : L.lockedMm > nM
    · rw [ite_eq_left hA]
      have hsub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hA)
      live_act h ⟨(), _, rfl, rfl⟩
      live_act h (sp_sub (show _ ≤ (PortfolioHeader.read _ p).totalLockedMm.toNat by
        rw [c.rh]
        dsimp only
        omega))
      live_act h (sp_add (show (PortfolioHeader.read _ p).capital.toNat + _ < _ by
        rw [c.rh]
        dsimp only
        omega))
      exact ⟨(), _, rfl, trivial⟩
    · rw [ite_eq_right hA]
      by_cases hB : nM > L.lockedMm
      · rw [ite_eq_left hB]
        refine ExecAuto.ExecOk.bind_of_eq (fieldRun PortfolioHeader.capital c.rh) ?_
        generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
        have htu : tu.toNat ≤ H.capital.toNat := hTU ▸ minU_le_right_toNat (nM - L.lockedMm) H.capital
        by_cases hT : tu > 0
        · rw [ite_eq_left hT]
          live_act h ⟨(), _, rfl, rfl⟩
          live_act h (sp_add (show (PortfolioHeader.read _ p).totalLockedMm.toNat + _ < _ by
            rw [c.rh]
            dsimp only
            omega))
          obtain ⟨tFin, hFin, -⟩ := ctx_set_Leg_lockedMm (pf.leg hi) c (L.lockedMm + tu)
          exact ⟨(), tFin, hFin, trivial⟩
        · rw [ite_eq_right hT]
          exact ⟨(), _, rfl, trivial⟩
      · rw [ite_eq_right hB]
        exact ⟨(), _, rfl, trivial⟩
  obtain ⟨_, t, run, _⟩ := runBody
  obtain ⟨nM, nI, vM, vI, ct, hLF, _⟩ := syncLegMargins_spec pf hi curSlot s t c.rd c.rm c.rh c.rl hSp run
  exact ⟨t, nM, nI, run, vM, vI, c.trans ct,
    Percolator.Verify.AbstractKernelInvPfl.syncLegMargins_stack pf hi curSlot s t hSp run, hLF⟩

/-! ### 4. Losing / Non-Losing `settleAndRefreshLeg`, Mixed-Leg `checkAllLegsFreshLoop`, and `closeWd` -/

theorem realizeWinner_winddown_clean (d m p : Ptr) (pp : UInt64) (s : SvmState) {M : Market}
    (hM : Market.read s m = M) (hSt : M.status = STATUS_WINDDOWN) :
    Core.Kernels.realizeWinnerPnl d m p pp s = .ok pp s := by
  subst M
  change s.readU8 (m + Market.statusOff) = STATUS_WINDDOWN at hSt
  by_cases hp : pp = 0
  · subst pp
    rfl
  have different : (s.readU8 (m + Market.statusOff) != STATUS_ACTIVE) = true := hSt ▸ rfl
  unfold Core.Kernels.realizeWinnerPnl
  rw [ite_eq_right (by simpa using hp)]
  svm_fwd

private theorem margin_congr_losing (L : Leg) (M : Market) (kS pp' lk pb buf capDeb bps : UInt64) :
    newMarginNat { { { L with entryK := kS } with posPnl := pp' } with lockedMm := lk }
      (waterfallM M pb buf capDeb) bps = newMarginNat L M bps := rfl

theorem mulDiv64Sat_ok_clean (a b d : UInt64) (s : SvmState) (hd : d ≠ 0) (hSp : StackRoom s 8) :
    ∃ q s', Core.Kernels.mulDiv64Sat a b d s = .ok q s' ∧ StackStep s s' 8 ∧ MemStackOr s s' (fun _ => False) := by
  unfold Core.Kernels.mulDiv64Sat
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  obtain ⟨q, t, run, _, _, step, mem, -⟩ := mulDiv64_succeeds_full a b d s hd
    (mulHi_lt (UInt64.not_le.mp ‹_›)) hSp
  exact ⟨q, t, run, step, memStackOr_false_of_stack mem⟩

theorem StackStep.of_sp_eq_left {a b c : SvmState} {k : Nat}
    (h : b.stackSp = a.stackSp) (st : StackStep b c k) : StackStep a c k :=
  ⟨h ▸ st.1, h ▸ st.2⟩

theorem finK_win_tail {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot kS pp sf : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : StackRoom s 40)
    (hSt : M.status = STATUS_WINDDOWN) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hF : SyncFits L M H) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      finK d m p i curSlot kS pp sf s = .ok sf s' ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M (syncH H L nM nI)
        (syncL { { L with entryK := kS } with posPnl := pp } M.lastOracleSlot H curSlot nM nI) ∧
      StackStep s s' 40 ∧ LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  obtain ⟨s1, hE, sp1, c1⟩ := ctx_set_Leg_entryK f c kS
  have hRw := realizeWinner_winddown_clean d m p pp s1 c1.rm hSt
  obtain ⟨s2, hP, sp2, c2⟩ := ctx_set_Leg_posPnl f c1 pp
  have hSp2 : StackRoom s2 40 := hSp.of_sp_eq (sp2.trans sp1)
  have hF2 : SyncFits { { L with entryK := kS } with posPnl := pp } M H := hF
  obtain ⟨s', nM, nI, hSync, hnM, hnI, cFin, stSync, hLF⟩ :=
    syncLegMargins_act_exists pf hi curSlot c2 hSp2 hs hr hF2
  exact ⟨s', nM, nI, by
    exact bind_step hE (bind_step hRw (bind_step hP (bind_step hSync rfl))),
    hnM, hnI, cFin, StackStep.of_sp_eq_left (sp2.trans sp1) stSync, hLF⟩

local macro "peel_settle_open " c:ident L:ident M:ident hs:ident hr:ident : tactic =>
  `(tactic| (
    have hact : (($L).side != SIDE_FLAT && decide (($L).rawBasis > 0)) = true := by
      simpa [UInt64.lt_iff_toNat_lt] using And.intro $hs $hr
    unfold Core.Kernels.settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side ($c).rl) (bind_step (fieldRun Leg.rawBasis ($c).rl)
      (bind_step (fieldRun Leg.posPnl ($c).rl) ?_))
    rw [ite_eq_left hact]
    refine bind_step (load_sideSel _ _ ($L).side Market.kLongOff Market.kShortOff ($M).kLong ($M).kShort
      (congrArg Market.kLong ($c).rm) (congrArg Market.kShort ($c).rm)) (bind_step (fieldRun Leg.entryK ($c).rl) ?_)))

/-- `settleAndRefreshLeg` on a losing open leg (`kSideOf L M < L.entryK`) in `STATUS_WINDDOWN`. -/
theorem settle_losing_win_run {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) (allowBankrupt : Bool) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : StackRoom s 48)
    (hSt : M.status = STATUS_WINDDOWN) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hLt : kSideOf L M < L.entryK)
    (hab : shortfallOf L M H ≠ 0 → allowBankrupt = true)
    (hPbLe : (minU (lossOf L M) L.posPnl).toNat ≤ M.totalPosPnl.toNat)
    (hLdLe : (minU ((lossOf L M - minU (lossOf L M) L.posPnl) -
      minU (lossOf L M - minU (lossOf L M) L.posPnl) H.capital) L.lockedMm).toNat ≤ H.totalLockedMm.toNat)
    (hCapDebLe : (capDebOf L M H).toNat ≤ D.totalCapital.toNat)
    (hTBuf : (bufChargeOf L M H).toNat ≤ D.totalBuffer.toNat)
    (hIns : M.insurance.toNat + (bufChargeOf L M H).toNat + (capDebOf L M H).toNat < 2 ^ 64)
    (hTIns : D.totalInsurance.toNat + (bufChargeOf L M H).toNat + (capDebOf L M H).toNat < 2 ^ 64)
    (hPool : M.realizedPool.toNat + (bufChargeOf L M H).toNat + (capDebOf L M H).toNat < 2 ^ 64)
    (hRes : D.totalResidual.toNat + (bufChargeOf L M H).toNat + (capDebOf L M H).toNat < 2 ^ 64)
    (hE1 : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hQm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64)
    (hDm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hQi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64)
    (hDi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat +
      newMarginNat L M M.mmBps < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat +
      newMarginNat L M M.imBps < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    let loss := lossOf L M
    let pb := minU loss L.posPnl
    let fd := minU (loss - pb) H.capital
    let ld := minU ((loss - pb) - fd) L.lockedMm
    let sf := shortfallOf L M H
    let buf := bufChargeOf L M H
    let capDeb := capDebOf L M H
    let D1 := waterfallD D M pb buf capDeb
    let M1 := waterfallM M pb buf capDeb
    let H1 := { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
    let L1 := { { { L with entryK := kSideOf L M } with posPnl := L.posPnl - pb } with
      lockedMm := L.lockedMm - ld }
    ∃ (s' : SvmState) (nM nI : UInt64),
      Core.Kernels.settleAndRefreshLeg d m p i curSlot allowBankrupt s = .ok sf s' ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D1 M1 (syncH H1 L1 nM nI)
        (syncL L1 M.lastOracleSlot H1 curSlot nM nI) ∧
      StackStep s s' 48 ∧ LockFacts L1.lockedMm nM H1.capital H1.totalLockedMm := by
  obtain ⟨lossV, sA, hCeil, hLossNat, hLossMem⟩ := ceil_sat_run (a := L.rawBasis)
    (b := L.entryK - kSideOf L M) (d := POS_SCALE * K_SCALE) (by decide) (hSp.mono (by omega))
  have hLossStep := (mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hCeil).2
  have hLossEq : lossV = lossOf L M := (UInt64.ofNat_toNat (x := lossV)).symm.trans (congrArg UInt64.ofNat hLossNat)
  let pb := minU lossV L.posPnl
  let fd := minU (lossV - pb) H.capital
  let ld := minU ((lossV - pb) - fd) L.lockedMm
  let sf := ((lossV - pb) - fd) - ld
  let buf := minU sf M.buffer
  let capDeb := fd + ld
  have hSfEq : sf = shortfallOf L M H := by simp only [sf, fd, ld, pb, hLossEq, shortfallOf]
  have hBufEq : buf = bufChargeOf L M H := by simp only [buf, bufChargeOf, hSfEq]
  have hCapEq : capDeb = capDebOf L M H := by simp only [capDeb, fd, ld, pb, hLossEq, capDebOf]
  have hFdLe : fd.toNat ≤ H.capital.toNat := minU_le_right_toNat ..
  have hLdLeL : ld.toNat ≤ L.lockedMm.toNat := minU_le_right_toNat ..
  have hLdLe' : ld.toNat ≤ H.totalLockedMm.toNat := by simpa only [ld, fd, pb, hLossEq] using hLdLe
  have hCapDebFit : fd.toNat + ld.toNat < 2 ^ 64 := by omega
  have hab' : sf ≠ 0 → allowBankrupt = true := hSfEq ▸ hab
  rw [← hCapEq] at hCapDebLe hIns hTIns hPool hRes
  rw [← hBufEq] at hTBuf hIns hTIns hPool hRes
  obtain ⟨sB, hSfl, spB, cB⟩ := settleFirewallLoss_exists (pf.leg hi) (c.stackOnly (pf.leg hi) hLossMem) lossV
    allowBankrupt hab' (by simpa only [pb, hLossEq] using hPbLe) hLdLe' hCapDebFit
    hCapDebLe hTBuf hIns hTIns hPool hRes
  let Mwf := waterfallM M pb buf capDeb
  let H1 := { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
  have wf := waterfallM_unchanged_fields M pb buf capDeb
  obtain ⟨s', nM, nI, hTail, hnM, hnI, cFin, stTail, hLF⟩ :=
    finK_win_tail pf hi curSlot (kSideOf L M) (L.posPnl - pb) sf
      (cB.cc rfl rfl rfl rfl : Ctx _ _ _ _ _ _ (waterfallD D M pb buf capDeb) Mwf H1 _)
      ((StackStep.room_after (need := 40) (k := 8) (hSp.mono (by omega)) hLossStep.1).of_sp_eq spB)
      (wf.2.1.trans hSt) hs hr ⟨hE1, hQm, hDm, hQi, hDi, hMm, hIm,
        by
          rw [u64_sub_toNat hLdLeL, u64_sub_toNat hLdLe']
          omega,
        by
          rw [u64_sub_toNat hFdLe, u64_sub_toNat hLdLe']
          omega⟩
  refine ⟨s', nM, nI, ?_, hnM.trans (margin_congr_losing ..), hnI.trans (margin_congr_losing ..),
    cFin.cc (by simp only [pb, hLossEq, hBufEq, hCapEq])
      (by simp only [Mwf, pb, hLossEq, hBufEq, hCapEq]) (by simp only [syncH, H1, pb, fd, ld, hLossEq])
      (by
        rw [wf.2.2.2.2.2.1]
        simp only [H1, pb, fd, ld, hLossEq]),
    (hLossStep.1.trans (StackStep.of_sp_eq_left spB stTail)).mono (by omega),
    by simpa only [H1, pb, fd, ld, hLossEq] using hLF⟩
  rw [← hSfEq]
  peel_settle_open c L M hs hr
  unfold TypedGeneralLiveness.kSideOf at hLt
  rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt hLt)), ite_eq_left hLt]
  refine bind_step hCeil (bind_step hSfl ?_)
  dsimp only
  by_cases hsfPos : sf > 0
  · rw [ite_eq_left hsfPos]
    refine bind_step (fieldRun Market.status cB.rm) ?_
    rw [beq_false_of_ne (by
      rw [wf.2.1.trans hSt]
      decide)]
    exact hTail
  · exact (ite_eq_right hsfPos).symm ▸ hTail
end Percolator.Verify.AbstractWindDownLosingLeg
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingLeg."
