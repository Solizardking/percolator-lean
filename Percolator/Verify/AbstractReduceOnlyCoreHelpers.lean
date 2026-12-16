import Percolator.Verify.AbstractReduceOnlyGuard
import Percolator.Verify.AbstractCoreExactRules
import Percolator.Verify.AbstractLiqMode1ExistsC
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.StructFrameAuto

/-! Core leg-debit, settlement, frame-transport, and below-sp frame lemmas for reduce-only & Op 23. -/

namespace Percolator.Verify.AbstractReduceOnlyCoreHelpers

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.AbstractWindDownTrace Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.AbstractLiqForwardHelpers Percolator.Verify.AbstractLiqMode1Base
open Percolator.Verify.AbstractLiqMode1HelpersA Percolator.Verify.AbstractLiqMode1HelpersB
open Percolator.Verify.AbstractLiqMode1ExistsA Percolator.Verify.AbstractLiqMode1ExistsB
open Percolator.Verify.AbstractLiqMode1ExistsC Percolator.Verify.AbstractLiqMode1StackFrame
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.TypedMultiMarketOutageExit
open Percolator.Verify.AbstractReduceOnlyGuard

private theorem u64_ofNat_eq {a : UInt64} {n : Nat} (ha : a.toNat = n) : UInt64.ofNat n = a :=
  UInt64.toNat_inj.mp (by rw [← ha, UInt64.ofNat_toNat])
theorem syncLegMargins_act_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : MathSpecs.StackRoom s 40) (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) (hF : SyncFits L M H) :
    ∃ t nM nI, syncLegMargins m p i curSlot s = .ok () t ∧ StackStep s t 40 ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 t d m p (legPtrAt p i) D M { H with
        totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM,
        totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI,
        capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1,
        totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 } { L with
        cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
        postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
        lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  obtain ⟨_, t, run, _⟩ := sync_act pf hi curSlot c room hs hr hF
  obtain ⟨nM, nI, hnM, hnI, cs, hLF, -⟩ := syncLegMargins_spec pf hi curSlot s t c.rd c.rm c.rh c.rl room run
  exact ⟨t, nM, nI, run, AbstractKernelInvPfl.syncLegMargins_stack pf hi curSlot s t room run, hnM, hnI, c.trans cs, hLF⟩
def debitedLeg (L : Leg) (rawSub : UInt64) : Leg :=
  if L.rawBasis = rawSub then { L with rawBasis := 0, side := SIDE_FLAT }
  else { L with rawBasis := L.rawBasis - rawSub }
def debitedMkt (M : Market) (L : Leg) (rawSub : UInt64) : Market :=
  if L.rawBasis = rawSub then { M with activeLegs := M.activeLegs - 1 } else M
def settledHdr (H : PortfolioHeader) (L : Leg) (M : Market) : PortfolioHeader :=
  let nM := UInt64.ofNat (newMarginNat L M M.mmBps)
  { H with
    totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM,
    totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + UInt64.ofNat (newMarginNat L M M.imBps),
    capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1,
    totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
def settledLeg (H : PortfolioHeader) (L : Leg) (M : Market) (curSlot : UInt64) : Leg :=
  let nM := UInt64.ofNat (newMarginNat L M M.mmBps)
  { L with
    cachedMm := nM, cachedIm := UInt64.ofNat (newMarginNat L M M.imBps), lastRefreshSlot := curSlot,
    bankruptMark := 0, postOracle := (if M.lastOracleSlot == curSlot then 1 else 0),
    lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 }
theorem debitLegRaw_reduce_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (rawSub curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : MathSpecs.StackRoom s 40) (hs : L.side ≠ SIDE_FLAT)
    (_hPos : 0 < rawSub.toNat) (hle : rawSub ≤ L.rawBasis) (hCnt : L.rawBasis = rawSub → 1 ≤ M.activeLegs.toNat)
    (hFullMm : L.rawBasis = rawSub →
      (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFullIm : L.rawBasis = rawSub →
      (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFits : SyncFits (debitedLeg L rawSub) (debitedMkt M L rawSub) H) :
    ∃ t nM nI, debitLegRaw m p i rawSub curSlot s = .ok () t ∧ StackStep s t 40 ∧
      nM.toNat = newMarginNat (debitedLeg L rawSub) (debitedMkt M L rawSub) M.mmBps ∧
      nI.toNat = newMarginNat (debitedLeg L rawSub) (debitedMkt M L rawSub) M.imBps ∧
      Ctx s0 t d m p (legPtrAt p i) D (debitedMkt M L rawSub) { H with
        totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM,
        totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI,
        capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1,
        totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 } { debitedLeg L rawSub with
        cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
        postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
        lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  obtain ⟨s1, r1, sp1, c1⟩ := ctx_set_Leg_rawBasis f c (L.rawBasis - rawSub)
  by_cases hFull : L.rawBasis = rawSub
  · have hRem0 : L.rawBasis - rawSub = 0 := by rw [hFull, UInt64.sub_self]
    obtain ⟨s2, r2, sp2, c2⟩ := ctx_set_Leg_side f c1 SIDE_FLAT
    obtain ⟨_, s3, r3, sp3, c3⟩ := ctx_sub_Market_activeLegs f c2 1 (hCnt hFull)
    simp only [debitedLeg, debitedMkt, hFull, ↓reduceIte] at hFits ⊢
    obtain ⟨-, -, -, -, -, -, -, hlock, hcap⟩ := hFits
    obtain ⟨t, _, _, sync, spt, -, -, flat, ct, lf⟩ := sync_run pf hi curSlot (by simpa [hRem0] using c3)
      (room.of_sp_eq (sp3.trans (sp2.trans sp1))) (Or.inl rfl) (by simpa using hFullMm hFull)
      (by simpa using hFullIm hFull) hlock hcap
    obtain ⟨rfl, rfl⟩ := flat rfl
    have hsp := sp3.trans (sp2.trans sp1)
    refine ⟨t, 0, 0, bind_step (fieldRun Leg.rawBasis c.rl) (bind_step r1 (by
      simpa only [beq_iff_eq.mpr hRem0, ↓reduceIte] using bind_step r2 (bind_step r3 sync))),
      ⟨hsp ▸ spt ▸ Nat.sub_le _ _, hsp ▸ spt ▸ Nat.le_refl _⟩,
      by simp [newMarginNat, effNat, marginAdlFloorNat], by simp [newMarginNat, effNat, marginAdlFloorNat], ct, lf⟩
  · have hRemPos : 0 < (L.rawBasis - rawSub).toNat := by
      have hLe := UInt64.le_iff_toNat_le.mp hle
      rw [MathAuto.toNat_sub_eq hLe]
      have : L.rawBasis.toNat ≠ rawSub.toNat := fun h => hFull (UInt64.toNat_inj.mp h)
      omega
    have hRemNe : (L.rawBasis - rawSub == 0) = false := beq_eq_false_iff_ne.mpr fun e => by simp [e] at hRemPos
    simp only [debitedLeg, debitedMkt, hFull, ↓reduceIte] at hFits ⊢
    obtain ⟨t, nM, nI, sync, spt, hm, hi', ct, lf⟩ :=
      syncLegMargins_act_exists pf hi curSlot c1 (room.of_sp_eq sp1) hs hRemPos hFits
    exact ⟨t, nM, nI, bind_step (fieldRun Leg.rawBasis c.rl) (bind_step r1
      (by simpa only [hRemNe, Bool.false_eq_true, ↓reduceIte] using sync)), ⟨sp1 ▸ spt.1, sp1 ▸ spt.2⟩, hm, hi', ct, lf⟩
theorem quad_transport_other_pfl {d m pA pB : Ptr} (qf : QuadFrame d m pA pB) {iB : UInt64} (hiB : iB.toNat < 8)
    {s0 s1 : SvmState} {D D1 : Dex} {M M1 : Market} {HA : PortfolioHeader} {LA : Leg} {HB : PortfolioHeader} {LB : Leg}
    {iA : UInt64} (hiA : iA.toNat < 8) (cA : Ctx s0 s1 d m pA (legPtrAt pA iA) D1 M1 HA LA)
    (cB : Ctx s0 s0 d m pB (legPtrAt pB iB) D M HB LB) :
    Ctx s1 s1 d m pB (legPtrAt pB iB) D1 M1 HB LB := AbstractLiqMode1ExistsA.Ctx.foreign qf hiA hiB cA cB
theorem findLegLoop_of_mem_agree {d m : Ptr} (pf : PFrame d m p) (mid idx : UInt64) {s t : SvmState}
    (hMem : ∀ x, inSpan p PflOff.size x → t.mem x = s.mem x) {r : UInt64} (h : findLegLoop p mid idx s = .ok r s) :
    findLegLoop p mid idx t = .ok r t := by
  induction idx using Core.Kernels.findLegLoop.induct p with
  | case1 idx hi =>
    rw [Core.Kernels.findLegLoop, dite_eq_left hi] at h ⊢
    exact (pure_ok_iff ..).mp h |>.1 ▸ rfl
  | case2 idx hi ih =>
    rw [Core.Kernels.findLegLoop, dite_eq_right hi] at h ⊢
    have hlt : idx.toNat < 8 := Nat.lt_of_not_le fun hge => hi (UInt64.le_iff_toNat_le.mpr hge)
    have hLeg := Leg.read_eq_of_mem_agree (pf.leg hlt).vl fun x hx => (hMem x (legPtrAt_inSpan_pfl pf hlt hx)).symm
    obtain ⟨act, s1, hActS, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hAct1, hS1⟩ := SvmStep.ok.inj (by simpa only [Leg.get_active, loadU8, rawLoadU8] using hActS)
    rw [← hAct1, ← hS1] at h
    refine bind_step (show Leg.get_active (legPtrAt p idx) t =
        .ok (s.readU8 (legPtrAt p idx + Leg.activeOff)) t from by
      simp [Leg.get_active, loadU8, rawLoadU8, Leg.activeOff, show t.readU8 (legPtrAt p idx) =
        s.readU8 (legPtrAt p idx) from by simpa [Leg.read, Leg.activeOff] using congrArg Leg.active hLeg]) ?_
    by_cases hA : (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true
    · simp only [hA, ↓reduceIte] at h ⊢
      obtain ⟨lmid, s2, hMidS, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hMid1, hS2⟩ := SvmStep.ok.inj (by simpa only [Leg.get_marketId, loadU64, rawLoadU64] using hMidS)
      rw [← hMid1, ← hS2] at h
      refine bind_step (show Leg.get_marketId (legPtrAt p idx) t =
          .ok (s.readU64 (legPtrAt p idx + Leg.marketIdOff)) t from by
        simp [Leg.get_marketId, loadU64, rawLoadU64, show t.readU64 (legPtrAt p idx + Leg.marketIdOff) =
          s.readU64 (legPtrAt p idx + Leg.marketIdOff) from
            by simpa [Leg.read, Leg.marketIdOff] using congrArg Leg.marketId hLeg]) ?_
      by_cases hM : (s.readU64 (legPtrAt p idx + Leg.marketIdOff) == mid) = true
      · simp only [hM, ↓reduceIte] at h ⊢
        exact (pure_ok_iff ..).mp h |>.1 ▸ rfl
      · simp only [hM, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ih h
    · simp only [hA, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih h
theorem settleAndRefreshLeg_settled_anyStatus {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) (ab : Bool) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40)
    (side : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT) (raw : 0 < L.rawBasis.toNat)
    (entry : L.entryK = kSideOf L M) (pnl : L.posPnl = 0) (fits : SyncFits L M H) :
    ∃ t : SvmState, ∃ nM nI : UInt64, settleAndRefreshLeg d m p i curSlot ab s = .ok 0 t ∧
      StackStep s t 40 ∧ nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 t d m p (legPtrAt p i) D M (settledHdr H L M) (settledLeg H L M curSlot) := by
  have openSide : L.side ≠ SIDE_FLAT :=
    side.elim (by simp [·, SIDE_LONG, SIDE_FLAT]) (by simp [·, SIDE_SHORT, SIDE_FLAT])
  obtain ⟨a, putEntry, spa, ca⟩ := ctx_set_Leg_entryK (pf.leg hi) c L.entryK
  obtain ⟨b, putPnl, spb, cb⟩ := ctx_set_Leg_posPnl (pf.leg hi) (by simpa using ca : Ctx s0 a ..) L.posPnl
  obtain ⟨t, nM, nI, sync, spt, mm, im, ct, _⟩ := syncLegMargins_act_exists pf hi curSlot
    (by simpa using cb : Ctx s0 b ..) (room.of_sp_eq (spb.trans spa)) openSide raw fits
  refine ⟨t, nM, nI, ?_, ⟨(spb.trans spa) ▸ spt.1, (spb.trans spa) ▸ spt.2⟩, mm, im,
    by
      unfold settledHdr settledLeg
      exact u64_ofNat_eq mm ▸ u64_ofNat_eq im ▸ ct⟩
  unfold settleAndRefreshLeg
  refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
    (bind_step (fieldRun Leg.posPnl c.rl) ?_))
  rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using And.intro openSide raw)]
  refine bind_step ((show (if L.side = SIDE_LONG then M.kLong else M.kShort) = L.entryK from by
      simpa [TypedGeneralLiveness.kSideOf] using entry.symm) ▸ TypedMultiMarketOutageExit.load_sideSel s m L.side
      Market.kLongOff Market.kShortOff M.kLong M.kShort (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm))
    (bind_step (fieldRun Leg.entryK c.rl) ?_)
  simp only [UInt64.lt_irrefl, ↓reduceIte]
  exact bind_step putEntry (bind_step (pnl ▸ (rfl : realizeWinnerPnl d m p 0 a = .ok 0 a))
    (bind_step putPnl (bind_step sync rfl)))
theorem wspan_off {p x c sz : Ptr} (v : SpanValid p sz) (hc : c.toNat + 8 ≤ sz.toNat)
    (h : SymExec.WSpan (p + c) 8 x) : inSpan p sz x :=
  (SymExec.WSpan.iff_inSpan (len := sz) (Nat.le_of_lt v.2)).mp ((SymExec.WSpan.of_shift h).mono hc)
private theorem wspan_cap {p x : Ptr} (v : SpanValid p PflOff.size)
    (h : SymExec.WSpan (p + PortfolioHeader.capitalOff) 8 x) : inSpan p PflOff.size x := wspan_off v (by decide) h
theorem applyExecSpread_belowSp {d m pA pB : Ptr} (qf : QuadFrame d m pA pB) {qty execPrice : UInt64} {clamp : Bool}
    {s t : SvmState} (room : StackRoom s 16) (run : applyExecSpread m pA pB qty execPrice clamp s = .ok () t) :
    AccountFrameAuto.StepFrame (QuadWall d m pA pB) 16 s t := by
  unfold applyExecSpread at run
  svm_symexec +split run using []
  all_goals first | exact .of_eq hpost _ _ | svm_step_compose
  all_goals first | exact fun x hx => Or.inr (Or.inr (Or.inl (wspan_cap qf.pfL.vp hx))) |
    exact fun x hx => Or.inr (Or.inr (Or.inr (wspan_cap qf.pfS.vp hx)))
theorem debitLegRaw_belowSp {d m p : Ptr} (pf : PFrame d m p) {i raw cur : UInt64} (hi : i.toNat < 8)
    {s t : SvmState} (room : StackRoom s 40) (run : debitLegRaw m p i raw cur s = .ok () t) :
    SymExec.SymFrame (fun x => inSpan m Market.size x ∨ inSpan p PflOff.size x) s t ∧ StackStep s t 40 :=
  AccountFrameAuto.StepFrame.iff_symFrame.mp (AbstractKernelInvPfl.rawLeg_frame (side := none) pf hi room run)
theorem bilateralReduceCore_belowSp {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {slotL slotS qty redL redS curSlot : UInt64} {req : Bool} (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    {s t : SvmState} (room : StackRoom s 112)
    (run : bilateralReduceCore m pL pS slotL slotS qty redL redS curSlot req s = .ok () t) :
    AccountFrameAuto.StepFrame (QuadWall d m pL pS) 112 s t := by
  have pfL := qf.pfL
  have pfS := qf.pfS
  unfold bilateralReduceCore at run
  svm_symexec +split run using [deriveAdl_frame, AbstractKernelInvPfl.closeCap_frame, debitLegRaw_belowSp]
  all_goals first | exact .of_eq hpost _ _ | svm_step_compose
  all_goals first | exact fun x hx => Or.inr (Or.inl (wspan_off qf.pfL.vm (by decide) hx)) |
    exact fun x hx => Or.inr (Or.inl hx) | exact fun x hx => Or.inr (Or.inr (Or.inl hx)) |
    exact fun x hx => Or.inr (Or.inr (Or.inr hx))
theorem getClockSlot_belowSp {s t : SvmState} {r : UInt64} (room : StackRoom s 41)
    (run : LeanSVM.getClockSlot s = .ok r t) :
    HandlerAuto.MemBelowSpOr s t (fun _ => False) ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  have hRm := room.1
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hRm)
  have hNe : s.stackSp - 40 ≠ 0 := fun h => by
    have h0 := congrArg UInt64.toNat h
    rw [hSub] at h0
    simp only [UInt64.toNat_zero] at h0
    omega
  obtain ⟨-, hsp, hmem⟩ := getClockSlot_ok_spec r s t (by omega) hNe run
  have h40 : (40 : UInt64).toNat = 40 := rfl
  exact ⟨fun x hx => hmem x fun hIn => hx (Or.inl (Nat.lt_of_lt_of_eq hIn.2 (by rw [hSub, h40, Nat.sub_add_cancel
      (Nat.le_trans (by decide) hRm)]))), Nat.le_trans (Nat.le_of_eq ((congrArg UInt64.toNat hsp).trans hSub))
    (Nat.sub_le _ _)⟩
theorem wall_of_triL {d m pL pS x : Ptr} (h : inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan pL PflOff.size x) :
    QuadWall d m pL pS x := h.elim Or.inl (fun h' => h'.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))
theorem wall_of_triS {d m pL pS x : Ptr} (h : inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan pS PflOff.size x) :
    QuadWall d m pL pS x := h.elim Or.inl (fun h' => h'.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))
theorem wall_swap {d m pL pS x : Ptr} (h : QuadWall d m pS pL x) : QuadWall d m pL pS x := h.elim Or.inl
  (fun h' => h'.elim (Or.inr ∘ Or.inl) (fun h'' => h''.elim (Or.inr ∘ Or.inr ∘ Or.inr) (Or.inr ∘ Or.inr ∘ Or.inl)))
theorem below_writeU64_at {s : SvmState} {a c v : UInt64} {b : Nat} (hc : c.toNat + 8 ≤ 40)
    (hb : a.toNat + 40 ≤ b) (hNw : a.toNat + 40 ≤ 2 ^ 64) :
    HandlerAuto.MemBelowBoundOr b s (s.writeU64 (a + c) v) (fun _ => False) :=
  have hAdd : (a + c).toNat = a.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  fun _ hx => mem_writeU64_outside_span s (a + c) _ v (by omega)
    fun hIn => hx (Or.inl (Nat.lt_of_lt_of_le hIn.2 (by omega)))
theorem below_writeU8_at {s : SvmState} {a c : UInt64} {v : UInt8} {b : Nat} (hc : c.toNat < 40)
    (hb : a.toNat + 40 ≤ b) (hNw : a.toNat + 40 ≤ 2 ^ 64) :
    HandlerAuto.MemBelowBoundOr b s (s.writeU8 (a + c) v) (fun _ => False) :=
  have hAdd : (a + c).toNat = a.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  fun _ hx => mem_writeU8_ne s (a + c) _ v
    fun e => hx (Or.inl (Nat.lt_of_le_of_lt (Nat.le_of_eq ((congrArg UInt64.toNat e).trans hAdd)) (by omega)))

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyCoreHelpers."

end Percolator.Verify.AbstractReduceOnlyCoreHelpers
