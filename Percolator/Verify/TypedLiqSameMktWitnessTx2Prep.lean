/-
  Issue #161 (Constructive Tx 2 Helper — Bob Mode-0 Bankruptcy & Active Proportional ADL):
  Proves `bob_settle_ok` (`buffer: 1000 -> 900`, `shortfall = 100`, `status = STATUS_ACTIVE`)
  and `bob_adl_ok` (`oiLong: 800_000 -> 600_000`, `oiShort: 800_000 -> 600_000`,
  `rawBasisShort: 800_000 -> 600_000`) symbolically (ZERO `decide +kernel` on `SolanaM`).
-/
import Percolator.Verify.TypedLiqSameMktWitnessTx1
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqSameMktWitnessTx2Prep

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Exists Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedLiqMode1StackFrame
open Percolator.Verify.TypedLiqSameMktWitnessData Percolator.Verify.TypedLiqSameMktWitnessTx1Prep

def wD2Val : Dex := { wD1Val with totalBuffer := 900, totalResidual := 100 }

def wM2Settle : Market :=
  { (bumped wM1Val) with buffer := 900, cumBadDebtPaid := 100, realizedPool := 100 }

def wM2Post : Market :=
  { wM2Settle with
    oiLong := 600000
    oiShort := 600000
    rawBasisShort := 600000
    adlLong := 600000000
    adlShort := ADL_ONE
    activeLegs := 3 }

private theorem subMktBuf {d m p : Ptr} {i : UInt64} {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (f : Frame d m p (legPtrAt p i))
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (v : UInt64) (hle : v.toNat ≤ M.buffer.toNat) :
    ∃ s', (Market.sub_buffer m v) s = .ok (M.buffer - v) s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p (legPtrAt p i) D { M with buffer := M.buffer - v } H L := by
  refine ⟨s.writeU64 (m + Market.bufferOff) (M.buffer - v), ?_, writeU64_stackSp .., ?_⟩
  · unfold Market.sub_buffer
    exact bind_step (fieldRun Market.buffer c.rm)
      (bind_step (checkedSub64_succeeds M.buffer v _ s hle) (bind_step rfl rfl))
  · obtain ⟨r, w⟩ := Market.read_after_set_buffer m (M.buffer - v) s _ f.vm rfl
    exact c.wM f (by decide) (by decide) (by rw [r, c.rm]) w

private theorem subDexBuf {d m p : Ptr} {i : UInt64} {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (f : Frame d m p (legPtrAt p i))
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (v : UInt64) (hle : v.toNat ≤ D.totalBuffer.toNat) :
    ∃ s', (Dex.sub_totalBuffer d v) s = .ok (D.totalBuffer - v) s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p (legPtrAt p i) { D with totalBuffer := D.totalBuffer - v } M H L := by
  refine ⟨s.writeU64 (d + Dex.totalBufferOff) (D.totalBuffer - v), ?_, writeU64_stackSp .., ?_⟩
  · unfold Dex.sub_totalBuffer
    exact bind_step (fieldRun Dex.totalBuffer c.rd)
      (bind_step (checkedSub64_succeeds D.totalBuffer v _ s hle) (bind_step rfl rfl))
  · obtain ⟨r, w⟩ := Dex.read_after_set_totalBuffer d (D.totalBuffer - v) s _ f.vd rfl
    exact c.wD f (by decide) (by decide) (by rw [r, c.rd]) w

private theorem setMktBadDebt {d m p : Ptr} {i : UInt64} {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (f : Frame d m p (legPtrAt p i))
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (v : UInt64) :
    ∃ s', Market.set_cumBadDebtPaid m v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p (legPtrAt p i) D { M with cumBadDebtPaid := v } H L := by
  refine ⟨s.writeU64 (m + Market.cumBadDebtPaidOff) v, rfl, writeU64_stackSp .., ?_⟩
  obtain ⟨r, w⟩ := Market.read_after_set_cumBadDebtPaid m v s _ f.vm rfl
  exact c.wM f (by decide) (by decide) (by rw [r, c.rm]) w

private theorem addMktPool {d m p : Ptr} {i : UInt64} {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (f : Frame d m p (legPtrAt p i))
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (v : UInt64) (hFit : M.realizedPool.toNat + v.toNat < 2 ^ 64) :
    ∃ s', (Market.add_realizedPool m v) s = .ok (M.realizedPool + v) s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p (legPtrAt p i) D { M with realizedPool := M.realizedPool + v } H L := by
  refine ⟨s.writeU64 (m + Market.realizedPoolOff) (M.realizedPool + v), ?_, writeU64_stackSp .., ?_⟩
  · unfold Market.add_realizedPool
    exact bind_step (fieldRun Market.realizedPool c.rm)
      (bind_step (checkedAdd64_succeeds M.realizedPool v s hFit) (bind_step rfl rfl))
  · obtain ⟨r, w⟩ := Market.read_after_set_realizedPool m (M.realizedPool + v) s _ f.vm rfl
    exact c.wM f (by decide) (by decide) (by rw [r, c.rm]) w

private theorem addDexRes {d m p : Ptr} {i : UInt64} {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (f : Frame d m p (legPtrAt p i))
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (v : UInt64) (hFit : D.totalResidual.toNat + v.toNat < 2 ^ 64) :
    ∃ s', (Dex.add_totalResidual d v) s = .ok (D.totalResidual + v) s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p (legPtrAt p i) { D with totalResidual := D.totalResidual + v } M H L := by
  refine ⟨s.writeU64 (d + Dex.totalResidualOff) (D.totalResidual + v), ?_, writeU64_stackSp .., ?_⟩
  · unfold Dex.add_totalResidual
    exact bind_step (fieldRun Dex.totalResidual c.rd)
      (bind_step (checkedAdd64_succeeds D.totalResidual v s hFit) (bind_step rfl rfl))
  · obtain ⟨r, w⟩ := Dex.read_after_set_totalResidual d (D.totalResidual + v) s _ f.vd rfl
    exact c.wD f (by decide) (by decide) (by rw [r, c.rd]) w

theorem bob_settle_ok {d m p : Ptr} (pf : PFrame d m p) {s0 : SvmState}
    (c : Ctx s0 s0 d m p (legPtrAt p 0) wD1Val (bumped wM1Val) wB1Val wBL1Val)
    (room : StackRoom s0 64) :
    ∃ t, settleAndRefreshLeg d m p 0 100 true s0 = .ok 100 t ∧
      Ctx s0 t d m p (legPtrAt p 0) wD2Val wM2Settle wB1Val { wBL1Val with entryK := K_ZERO } ∧
      StackStep s0 t 56 := by
  have f := pf.leg (by decide : (0 : UInt64).toNat < 8)
  obtain ⟨q, s1, hLoss, hqV, st1⟩ := mulDiv64CeilSat_exists wBL1Val.rawBasis
    (wBL1Val.entryK - kSideOf wBL1Val (bumped wM1Val)) (POS_SCALE * K_SCALE) s0 (by decide) (room.mono (by omega))
  have hq : q = 100 := UInt64.toNat_inj.mp (hqV.trans (by decide))
  subst hq
  have c1 := c.stackOnly f st1.2.1
  obtain ⟨s2, r2, sp2, c2⟩ := subMktBuf f c1 100 (by decide)
  obtain ⟨s3, r3, sp3, c3⟩ := subDexBuf f c2 100 (by decide)
  obtain ⟨s4, r4, sp4, c4⟩ := setMktBadDebt f c3 100
  obtain ⟨s5, r5, sp5, c5⟩ := addMktPool f c4 100 (by decide)
  obtain ⟨s6, r6, sp6, c6⟩ := addDexRes f c5 100 (by decide)
  obtain ⟨s7a, r7, sp7, c7a⟩ := ctx_set_Leg_entryK f c6 K_ZERO
  obtain ⟨s7, r7p, sp7p, c7raw⟩ := ctx_set_Leg_posPnl f c7a 0
  have c7 : Ctx s0 s7 d m p (legPtrAt p 0) wD2Val wM2Settle wB1Val { wBL1Val with entryK := K_ZERO } :=
    ⟨by rw [c7raw.rd]
        decide,
     by rw [c7raw.rm]
        decide,
     c7raw.rh,
     by rw [c7raw.rl]
        decide, c7raw.w⟩
  have room7 : StackRoom s7 56 := (st1.1.room_after room).of_sp_eq (sp7p.trans (sp7.trans (sp6.trans (sp5.trans
    (sp4.trans (sp3.trans sp2))))))
  obtain ⟨rM1, s8, hM1, hvM1, _, stM1, mM1, _⟩ :=
    mulDiv64Ceil_succeeds_full 200000 1000 POS_SCALE s7 (by decide) (by decide) (room7.mono (by omega))
  have hrM1 : rM1 = 200 := UInt64.toNat_inj.mp (hvM1.trans (by decide))
  subst hrM1
  have room8 : StackRoom s8 48 := stM1.room_after room7
  obtain ⟨rM2, s9, hM2, hvM2, _, stM2, mM2, _⟩ :=
    mulDiv64Ceil_succeeds_full 200 1000 BPS_DEN s8 (by decide) (by decide) (room8.mono (by omega))
  have hrM2 : rM2 = 20 := UInt64.toNat_inj.mp (hvM2.trans (by decide))
  subst hrM2
  have room9 : StackRoom s9 40 := stM2.room_after room8
  obtain ⟨rI1, s10, hI1, hvI1, _, stI1, mI1, _⟩ :=
    mulDiv64Ceil_succeeds_full 200000 1000 POS_SCALE s9 (by decide) (by decide) (room9.mono (by omega))
  have hrI1 : rI1 = 200 := UInt64.toNat_inj.mp (hvI1.trans (by decide))
  subst hrI1
  have room10 : StackRoom s10 32 := stI1.room_after room9
  obtain ⟨rI2, s11, hI2, hvI2, _, stI2, mI2, _⟩ :=
    mulDiv64Ceil_succeeds_full 200 2000 BPS_DEN s10 (by decide) (by decide) (room10.mono (by omega))
  have hrI2 : rI2 = 40 := UInt64.toNat_inj.mp (hvI2.trans (by decide))
  subst hrI2
  have c9 := c7.stackOnly f ((memStackOr_false_of_stack mM1).trans_same (memStackOr_false_of_stack mM2))
  have c11 := c9.stackOnly f ((memStackOr_false_of_stack mI1).trans_same (memStackOr_false_of_stack mI2))
  obtain ⟨t1, rt1, spt1, ct1⟩ := ctx_set_PortfolioHeader_totalMm f c11 20
  obtain ⟨t2, rt2, spt2, ct2⟩ := ctx_set_PortfolioHeader_totalIm f ct1 40
  obtain ⟨t3, rt3, spt3, ct3⟩ := ctx_set_Leg_cachedMm f ct2 20
  obtain ⟨t4, rt4, spt4, ct4⟩ := ctx_set_Leg_cachedIm f ct3 40
  obtain ⟨t5, rt5, spt5, ct5⟩ := ctx_set_Leg_lastRefreshSlot f ct4 100
  obtain ⟨t6, rt6, spt6, ct6⟩ := ctx_set_Leg_bankruptMark f ct5 0
  obtain ⟨t, rt7, spt7, ct7⟩ := ctx_set_Leg_postOracle f ct6 1
  have hMm : computeMarginWithAdlFloor 200000 800000 800000 1000 1000 10 s7 = .ok 20 s9 := by
    unfold computeMarginWithAdlFloor computeMarginReq
    simp only [show ((200000 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact bind_step (bind_step hM1 hM2) (bind_step (checkedAdd64_succeeds 20 0 s9 (by decide)) rfl)
  have hIm : computeMarginWithAdlFloor 200000 800000 800000 1000 2000 10 s9 = .ok 40 s11 := by
    unfold computeMarginWithAdlFloor computeMarginReq
    simp only [show ((200000 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact bind_step (bind_step hI1 hI2) (bind_step (checkedAdd64_succeeds 40 0 s11 (by decide)) rfl)
  have hSync : syncLegMargins m p 0 100 s7 = .ok () t := by
    unfold syncLegMargins
    refine bind_step (fieldRun Leg.cachedMm c7.rl) (bind_step (fieldRun Leg.cachedIm c7.rl)
      (bind_step (fieldRun Leg.side c7.rl) (bind_step (fieldRun Leg.rawBasis c7.rl)
      (bind_step (fieldRun Market.oiShort c7.rm (action := loadU64 _ _))
      (bind_step (fieldRun Market.rawBasisShort c7.rm (action := loadU64 _ _))
      (bind_step (by
        unfold activeEffQty effQtyCeil
        rfl)
      (bind_step (fieldRun Market.markPrice c7.rm) (bind_step (fieldRun Market.minMm c7.rm)
      (bind_step (fieldRun Market.mmBps c7.rm) (bind_step hMm
      (bind_step (fieldRun Market.imBps c9.rm) (bind_step hIm
      (bind_step (fieldRun PortfolioHeader.totalMm c11.rh) (bind_step (fieldRun PortfolioHeader.totalIm c11.rh)
      (bind_step (checkedAdd64_succeeds 0 20 s11 (by decide)) (bind_step (checkedAdd64_succeeds 0 40 s11 (by decide))
      (bind_step rt1 (bind_step rt2 (bind_step rt3 (bind_step rt4 (bind_step rt5 (bind_step rt6
      (bind_step (fieldRun Market.lastOracleSlot ct6.rm) (bind_step rt7
      (bind_step (fieldRun Leg.lockedMm ct7.rl)
      (bind_step (fieldRun PortfolioHeader.capital ct7.rh) rfl))))))))))))))))))))))))))
  have hCred : creditMarketFromLoser d m 100 s4 = .ok () s6 := by
    unfold creditMarketFromLoser
    refine bind_step (fieldRun Market.insFronted c4.rm) ?_
    simp (config := { decide := true }) only [wM1Val, bumped, ↓reduceIte]
    exact bind_step r5 (bind_step r6 rfl)
  have hWrite : writeOffShortfall d m 100 true s1 = .ok 100 s6 := by
    unfold writeOffShortfall
    refine bind_step (fieldRun Market.buffer c1.rm) ?_
    simp (config := { decide := true }) only [↓reduceIte]
    exact bind_step r2 (bind_step r3 (bind_step (fieldRun Market.cumBadDebtPaid c3.rm)
      (bind_step r4 (bind_step hCred rfl))))
  have hFire : settleFirewallLoss d m p (legPtrAt p 0) 0 100 true s1 = .ok (0, 100) s6 := by
    unfold settleFirewallLoss
    refine bind_step (fieldRun PortfolioHeader.capital c1.rh) ?_
    simp (config := { decide := true }) only [wB1Val, ↓reduceIte]
    refine bind_step (fieldRun Leg.lockedMm c1.rl) ?_
    simp (config := { decide := true }) only [wBL1Val, ↓reduceIte]
    exact bind_step hWrite rfl
  have hReal : realizeWinnerPnl d m p 0 s7a = .ok 0 s7a := by
    unfold realizeWinnerPnl
    rfl
  have hRun : settleAndRefreshLeg d m p 0 100 true s0 = .ok 100 t := by
    unfold settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
      (bind_step (fieldRun Leg.posPnl c.rl) ?_))
    simp only [wBL1Val, show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine bind_step (fieldRun Market.kShort c.rm (action := loadU64 _ _))
      (bind_step (fieldRun Leg.entryK c.rl) ?_)
    simp only [wM1Val, bumped, wBL1Val, show ¬ (K_ZERO > K_ZERO + 500 * K_SCALE) from by decide,
      show (K_ZERO + 500 * K_SCALE > K_ZERO) from by decide, ↓reduceIte]
    refine bind_step hLoss (bind_step hFire ?_)
    simp only [show ((100 : UInt64) > 0) from by decide, ↓reduceIte]
    refine bind_step (fieldRun Market.status c6.rm) (bind_step (fieldRun Market.buffer c6.rm) ?_)
    simp only [wM1Val, bumped,
      show (STATUS_ACTIVE == STATUS_ACTIVE && ((1000 : UInt64) - 100 == 0)) = false from by decide,
      Bool.false_eq_true, ↓reduceIte]
    exact bind_step r7 (bind_step hReal (bind_step r7p (bind_step hSync rfl)))
  have hEqH : PortfolioHeader.read t p = wB1Val := by
    rw [ct7.rh]
    decide
  have hEqL : Leg.read t (legPtrAt p 0) = { wBL1Val with entryK := K_ZERO } := by
    rw [ct7.rl]
    decide
  have hSt : StackStep s0 t 56 := by
    have h1 := ((st1.1.trans (StackStep.of_sp_eq 0 (sp7p.trans (sp7.trans (sp6.trans (sp5.trans
      (sp4.trans (sp3.trans sp2)))))))).trans ((stM1.trans stM2).trans (stI1.trans stI2))).trans
      (StackStep.of_sp_eq 0 (spt7.trans (spt6.trans (spt5.trans (spt4.trans (spt3.trans (spt2.trans spt1)))))))
    exact h1.mono (by omega)
  exact ⟨t, hRun, ⟨ct7.rd, ct7.rm, hEqH, hEqL, ct7.w⟩, hSt⟩

theorem bob_adl_ok {d m p : Ptr} (pf : PFrame d m p) {s0 s : SvmState}
    (c : Ctx s0 s d m p (legPtrAt p 0) wD2Val wM2Settle wB1Val { wBL1Val with entryK := K_ZERO })
    (room : StackRoom s 64) :
    ∃ t, TypedLiqPhases.adlActive m SIDE_SHORT 200000 s = .ok () t ∧
      Ctx s0 t d m p (legPtrAt p 0) wD2Val { wM2Post with activeLegs := 4 } wB1Val
        { wBL1Val with entryK := K_ZERO } ∧
      StackStep s t 48 := by
  have f := pf.leg (by decide : (0 : UInt64).toNat < 8)
  obtain ⟨rP, s1, hP, hvP, _, stP, mP, _⟩ :=
    mulDiv64Ceil_succeeds_full 200000 800000 800000 s (by decide) (by decide) (room.mono (by omega))
  have hrP : rP = 200000 := UInt64.toNat_inj.mp (hvP.trans (by decide))
  subst hrP
  have rm1 : StackRoom s1 56 := stP.room_after room
  obtain ⟨rA1, s2, hA1, hvA1, _, stA1, mA1, _⟩ :=
    mulDiv64_succeeds_full 600000 ADL_ONE 1000000 s1 (by decide) (by decide) (rm1.mono (by omega))
  have hrA1 : rA1 = 600000000 := UInt64.toNat_inj.mp (hvA1.trans (by decide))
  subst hrA1
  have rm2 : StackRoom s2 48 := stA1.room_after rm1
  obtain ⟨rA2, s3, hA2, hvA2, _, stA2, mA2, _⟩ :=
    mulDiv64_succeeds_full 600000 ADL_ONE 600000 s2 (by decide) (by decide) (rm2.mono (by omega))
  have hrA2 : rA2 = ADL_ONE := UInt64.toNat_inj.mp (hvA2.trans (by decide))
  subst hrA2
  have c3 := c.stackOnly f ((memStackOr_false_of_stack mP).trans_same
    ((memStackOr_false_of_stack mA1).trans_same (memStackOr_false_of_stack mA2)))
  obtain ⟨s4, r4, sp4, c4⟩ := ctx_set_Market_oiLong f c3 600000
  obtain ⟨s5, r5, sp5, c5⟩ := ctx_set_Market_oiShort f c4 600000
  obtain ⟨s6, r6, sp6, c6⟩ := ctx_set_Market_rawBasisLong f c5 1000000
  obtain ⟨s7, r7, sp7, c7⟩ := ctx_set_Market_rawBasisShort f c6 600000
  have rm7 : StackRoom s7 40 := ((stP.trans (stA1.trans stA2)).room_after room).of_sp_eq
    (sp7.trans (sp6.trans (sp5.trans sp4)))
  obtain ⟨rA3, s8, hA3, hvA3, _, stA3, mA3, _⟩ :=
    mulDiv64_succeeds_full 600000 ADL_ONE 1000000 s7 (by decide) (by decide) (rm7.mono (by omega))
  have hrA3 : rA3 = 600000000 := UInt64.toNat_inj.mp (hvA3.trans (by decide))
  subst hrA3
  have c8 := c7.stackOnly f (memStackOr_false_of_stack mA3)
  obtain ⟨s9, r9, sp9, c9⟩ := ctx_set_Market_adlLong f c8 600000000
  have rm9 : StackRoom s9 32 := (stA3.room_after rm7).of_sp_eq sp9
  obtain ⟨rA4, s10, hA4, hvA4, _, stA4, mA4, _⟩ :=
    mulDiv64_succeeds_full 600000 ADL_ONE 600000 s9 (by decide) (by decide) (rm9.mono (by omega))
  have hrA4 : rA4 = ADL_ONE := UInt64.toNat_inj.mp (hvA4.trans (by decide))
  subst hrA4
  have c10 := c9.stackOnly f (memStackOr_false_of_stack mA4)
  obtain ⟨t, rt, spt, ct⟩ := ctx_set_Market_adlShort f c10 ADL_ONE
  have hProp : proportionalOiForRawU64 200000 800000 800000 s = .ok 200000 s1 := hP
  have hDer1 : deriveAdlU64 600000 1000000 s1 = .ok 600000000 s2 := hA1
  have hDer2 : deriveAdlU64 600000 600000 s2 = .ok ADL_ONE s3 := hA2
  have hDer3 : deriveAdlU64 600000 1000000 s7 = .ok 600000000 s8 := hA3
  have hDer4 : deriveAdlU64 600000 600000 s9 = .ok ADL_ONE s10 := hA4
  have hRun : TypedLiqPhases.adlActive m SIDE_SHORT 200000 s = .ok () t := by
    unfold TypedLiqPhases.adlActive
    refine bind_step (fieldRun Market.oiLong c.rm) (bind_step (fieldRun Market.oiShort c.rm)
      (bind_step (fieldRun Market.rawBasisLong c.rm) (bind_step (fieldRun Market.rawBasisShort c.rm)
      (bind_step hProp (bind_step (checkedSub64_succeeds 1000000 0 _ s1 (by decide))
      (bind_step (checkedSub64_succeeds 800000 200000 _ s1 (by decide))
      (bind_step hDer1 (bind_step hDer2 ?_))))))))
    refine bind_step (guard (by decide)) (bind_step r4 (bind_step r5 (bind_step r6 (bind_step r7
      (bind_step hDer3 (bind_step r9 (bind_step hDer4 rt)))))))
  have hEqM : Market.read t m = { wM2Post with activeLegs := 4 } := by
    rw [ct.rm]
    decide
  have hSt : StackStep s t 48 := by
    have h0 := (stP.trans (stA1.trans stA2)).trans
      (StackStep.of_sp_eq 0 (sp7.trans (sp6.trans (sp5.trans sp4))))
    have h1 := h0.trans ((stA3.trans (StackStep.of_sp_eq 0 sp9)).trans (stA4.trans (StackStep.of_sp_eq 0 spt)))
    exact h1.mono (by omega)
  exact ⟨t, hRun, ⟨ct.rd, hEqM, ct.rh, ct.rl, ct.w⟩, hSt⟩

end Percolator.Verify.TypedLiqSameMktWitnessTx2Prep

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktWitnessTx2Prep."
