import Percolator.Verify.TypedTradeChainKernels
import LeanSVM.Verify.Hygiene

/-!
`creditLegRaw_flat0_exists`, `debitLegRaw_full0_exists`, and deferred-winner
`settleAndRefreshLeg_winDeferred0_exists` for constructive compiled Op 11 (`Trade`).
-/

namespace Percolator.Verify.TypedTradeChainPrefix

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedLiqMultiLegExists Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedTradeChainHelpers
open Percolator.Verify.TypedTradeChainKernels

/-- `creditLegRaw` on a flat slot 0 (`side = SIDE_FLAT`, `rawBasis = 0`, `lockedMm = 0`,
`H.totalMm = H.totalIm = H.totalLockedMm = 0`) opening `rawAdd` on `targetSide` with
sufficient free capital (`nM ≤ H.capital`). -/
theorem creditLegRaw_flat0_exists {d m p : Ptr} (pf : PFrame d m p)
    (targetSide : UInt8) (rawAdd curSlot : UInt64) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p 0) D M H L) (room : StackRoom s 40)
    (flat : L.side = SIDE_FLAT) (zRaw : L.rawBasis = 0) (zMm : L.cachedMm = 0)
    (zIm : L.cachedIm = 0) (zLock : L.lockedMm = 0)
    (hH0 : H.totalMm = 0 ∧ H.totalIm = 0 ∧ H.totalLockedMm = 0)
    (hSideNe : targetSide ≠ SIDE_FLAT) (hRawPos : 0 < rawAdd.toNat)
    (hActFit : M.activeLegs.toNat + 1 < 2 ^ 64)
    (hSync : let kS := if targetSide = SIDE_LONG then M.kLong else M.kShort
      let L1 := { L with side := targetSide, entryK := kS, rawBasis := rawAdd }
      let M1 := { M with activeLegs := M.activeLegs + 1 }
      SyncFits L1 M1 H ∧ newMarginNat L1 M1 M1.mmBps ≤ H.capital.toNat) :
    let kS := if targetSide = SIDE_LONG then M.kLong else M.kShort
    let L1 := { L with side := targetSide, entryK := kS, rawBasis := rawAdd }
    let M1 := { M with activeLegs := M.activeLegs + 1 }
    let nM := UInt64.ofNat (newMarginNat L1 M1 M1.mmBps)
    let nI := UInt64.ofNat (newMarginNat L1 M1 M1.imBps)
    ∃ t, creditLegRaw m p 0 targetSide rawAdd curSlot s = .ok () t ∧ StackStep s t 40 ∧
      Ctx s0 t d m p (legPtrAt p 0) D M1
        { H with capital := H.capital - nM, totalLockedMm := nM, totalMm := nM, totalIm := nI }
        { L1 with
          cachedMm := nM
          cachedIm := nI
          lastRefreshSlot := curSlot
          bankruptMark := 0
          postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0
          lockedMm := nM } := by
  dsimp only
  have f := pf.leg (by decide : (0 : UInt64).toNat < 8)
  let kS := if targetSide = SIDE_LONG then M.kLong else M.kShort
  let L1 := { L with side := targetSide, entryK := kS, rawBasis := rawAdd }
  let M1 := { M with activeLegs := M.activeLegs + 1 }
  let s1 := s.writeU8 (legPtrAt p 0 + Leg.sideOff) targetSide
  have h1 : Leg.set_side (legPtrAt p 0) targetSide s = .ok () s1 := rfl
  obtain ⟨r1, w1⟩ := Leg.read_after_set_side (legPtrAt p 0) targetSide s s1 f.vl rfl
  have c1 := c.wL f (by decide) (by decide) (c.rl ▸ r1) w1
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_entryK f c1 kS
  obtain ⟨_, s3, h3⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.activeLegsOff) (delta := 1) (s := s2) (by
      rw [show s2.readU64 (m + Market.activeLegsOff) = (Market.read s2 m).activeLegs from rfl, c2.rm]
      have hOne : (1 : UInt64).toNat = 1 := rfl
      omega)
  obtain ⟨r3, -, -, -, w3⟩ := Market.read_after_add_activeLegs _ _ _ _ _ f.vm h3
  have sp3 : s3.stackSp = s2.stackSp := ((addU64AtErr_ok_iff ..).mp h3).2.2.2 ▸ rfl
  have c3 := c2.wM f (by decide) (by decide) (c2.rm ▸ r3) w3
  obtain ⟨_, s4, h4⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := legPtrAt p 0)
    (off := Leg.rawBasisOff) (delta := rawAdd) (s := s3) (by
      rw [show s3.readU64 (legPtrAt p 0 + Leg.rawBasisOff) = (Leg.read s3 (legPtrAt p 0)).rawBasis from rfl,
        c3.rl]
      change L.rawBasis.toNat + rawAdd.toNat < 2 ^ 64
      rw [zRaw, UInt64.toNat_zero, Nat.zero_add]
      exact rawAdd.toNat_lt)
  obtain ⟨r4, -, -, -, w4⟩ := Leg.read_after_add_rawBasis _ _ _ _ _ f.vl h4
  have sp4 : s4.stackSp = s3.stackSp := ((addU64AtErr_ok_iff ..).mp h4).2.2.2 ▸ rfl
  have c4 := c3.wL f (by decide) (by decide) (c3.rl ▸ r4) w4
  have hL4 : { { { L with side := targetSide } with entryK := kS } with rawBasis := L.rawBasis + rawAdd } = L1 := by
    simp [L1, zRaw]
  rw [hL4] at c4
  have hSp4 : s4.stackSp = s.stackSp := sp4.trans (sp3.trans sp2)
  obtain ⟨t, nM, nI, hSyncRun, hNmV, hNiV, ct, hSt, -⟩ := TypedWindDownLosingLeg.syncLegMargins_act_exists
    pf (by decide) curSlot c4 (room.of_sp_eq hSp4) hSideNe hRawPos hSync.1
  have hNmEq : nM = UInt64.ofNat (newMarginNat L1 M1 M1.mmBps) :=
    UInt64.toNat_inj.mp (hNmV.trans (Nat.mod_eq_of_lt (hNmV ▸ nM.toNat_lt)).symm)
  have hNiEq : nI = UInt64.ofNat (newMarginNat L1 M1 M1.imBps) :=
    UInt64.toNat_inj.mp (hNiV.trans (Nat.mod_eq_of_lt (hNiV ▸ nI.toNat_lt)).symm)
  have hReb : lockRebal 0 nM H.capital 0 = (nM, H.capital - nM, nM) := by
    unfold lockRebal
    by_cases hp : nM > 0
    · have hLe : nM ≤ H.capital := UInt64.le_iff_toNat_le.mpr (hNmV ▸ hSync.2)
      have hMin : minU nM H.capital = nM := UInt64.toNat_inj.mp (by
        rw [minU_toNat, Nat.min_eq_left (UInt64.le_iff_toNat_le.mp hLe)])
      simp [hp, UInt64.sub_zero, hMin, UInt64.zero_add]
    · have hZ : nM = 0 := UInt64.toNat_inj.mp (by
        have : ¬ (0 < nM.toNat) := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h)
        rw [UInt64.toNat_zero]
        omega)
      simp [hZ]
  have hH_eq : { H with
      totalMm := (if H.totalMm ≥ L1.cachedMm then H.totalMm - L1.cachedMm else 0) + nM
      totalIm := (if H.totalIm ≥ L1.cachedIm then H.totalIm - L1.cachedIm else 0) + nI
      capital := (lockRebal L1.lockedMm nM H.capital H.totalLockedMm).2.1
      totalLockedMm := (lockRebal L1.lockedMm nM H.capital H.totalLockedMm).2.2 } =
      { H with capital := H.capital - nM, totalLockedMm := nM, totalMm := nM, totalIm := nI } := by
    have hL1z : L1.cachedMm = 0 ∧ L1.cachedIm = 0 ∧ L1.lockedMm = 0 := ⟨zMm, zIm, zLock⟩
    simp only [hH0.1, hH0.2.1, hH0.2.2, hL1z.1, hL1z.2.1, hL1z.2.2, ge_iff_le, UInt64.le_refl,
      ↓reduceIte, UInt64.sub_zero, UInt64.zero_add, hReb]
  have hL_eq : { L1 with
      cachedMm := nM
      cachedIm := nI
      lastRefreshSlot := curSlot
      bankruptMark := 0
      postOracle := if (M1.lastOracleSlot == curSlot) = true then 1 else 0
      lockedMm := (lockRebal L1.lockedMm nM H.capital H.totalLockedMm).1 } =
      { L1 with
        cachedMm := nM
        cachedIm := nI
        lastRefreshSlot := curSlot
        bankruptMark := 0
        postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0
        lockedMm := nM } := by
    have hLk : L1.lockedMm = 0 := zLock
    simp only [hLk, hH0.2.2, hReb, M1]
  dsimp only [TypedWindDownLosingLeg.syncH, TypedWindDownLosingLeg.syncL] at ct
  rw [hH_eq, hL_eq, hNmEq, hNiEq] at ct
  refine ⟨t, ?_, ⟨hSp4.symm ▸ hSt.1, hSp4.symm ▸ hSt.2⟩, ct⟩
  unfold creditLegRaw
  refine bind_step (fieldRun Leg.side c.rl) ?_
  rw [ite_eq_left (beq_iff_eq.mpr flat)]
  refine bind_step h1 ?_
  have hLoadK := Percolator.Verify.TypedMultiMarketOutageExit.load_sideSel s1 m targetSide
    Market.kLongOff Market.kShortOff M.kLong M.kShort (congrArg Market.kLong c1.rm)
    (congrArg Market.kShort c1.rm)
  change loadU64 m (if targetSide == SIDE_LONG then Market.kLongOff else Market.kShortOff) s1 = .ok kS s1 at hLoadK
  exact bind_step hLoadK (bind_step h2 (bind_step h3 (bind_step h4 hSyncRun)))

/-- `debitLegRaw` fully closing slot 0 (`rawSub = L.rawBasis`): flattens `side := SIDE_FLAT`,
zeros `rawBasis`, decrements `activeLegs`, and releases `L.lockedMm` back into `H.capital`. -/
theorem debitLegRaw_full0_exists {d m p : Ptr} (pf : PFrame d m p) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p 0) D M H L)
    (hActGe : 1 ≤ M.activeLegs.toNat) (hLockLe : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (hCapFit : H.capital.toNat + L.lockedMm.toNat < 2 ^ 64) :
    let baseMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
    let baseIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0
    ∃ t, debitLegRaw m p 0 L.rawBasis curSlot s = .ok () t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p (legPtrAt p 0) D { M with activeLegs := M.activeLegs - 1 }
        { H with
          totalMm := baseMm
          totalIm := baseIm
          capital := H.capital + L.lockedMm
          totalLockedMm := H.totalLockedMm - L.lockedMm }
        { L with
          rawBasis := 0
          side := SIDE_FLAT
          cachedMm := 0
          cachedIm := 0
          lastRefreshSlot := curSlot
          bankruptMark := 0
          postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0
          lockedMm := 0 } := by
  dsimp only
  have f := pf.leg (by decide : (0 : UInt64).toNat < 8)
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Leg_rawBasis f c 0
  let s2 := s1.writeU8 (legPtrAt p 0 + Leg.sideOff) SIDE_FLAT
  have h2 : Leg.set_side (legPtrAt p 0) SIDE_FLAT s1 = .ok () s2 := rfl
  obtain ⟨r2, w2⟩ := Leg.read_after_set_side (legPtrAt p 0) SIDE_FLAT s1 s2 f.vl rfl
  have c2 := c1.wL f (by decide) (by decide) (c1.rl ▸ r2) w2
  obtain ⟨_, s3, h3⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.activeLegsOff) (delta := 1) (s := s2) (by
      rw [show s2.readU64 (m + Market.activeLegsOff) = (Market.read s2 m).activeLegs from rfl, c2.rm]
      have hOne : (1 : UInt64).toNat = 1 := rfl
      omega)
  obtain ⟨r3, -, -, -, w3⟩ := Market.read_after_sub_activeLegs m 1 _ _ _ _ f.vm h3
  have sp3 : s3.stackSp = s2.stackSp := ((subU64At_ok_iff ..).mp h3).2.2.2 ▸ rfl
  have c3 := c2.wM f (by decide) (by decide) (c2.rm ▸ r3) w3
  obtain ⟨t, hSync, sp4, ct⟩ := syncLegMargins_flat_release_exists pf (by decide) curSlot c3
    rfl rfl hLockLe hCapFit
  refine ⟨t, ?_, sp4.trans (sp3.trans sp1), ct⟩
  unfold debitLegRaw
  refine bind_step (fieldRun Leg.rawBasis c.rl) ?_
  simp only [UInt64.sub_self, beq_self_eq_true, ↓reduceIte]
  exact bind_step h1 (bind_step h2 (bind_step h3 hSync))

/-- `settleAndRefreshLeg` on an open winning leg (`entryK < kSide`) on an active market
whose pool is unfunded (`realizedPool = 0`, `maxFrontBps = 0`): credits `winGain` to `posPnl`
and `totalPosPnl`, **defers** `realizeWinnerPnl`, stamps `entryK := kSide`, and syncs margins. -/
theorem settleAndRefreshLeg_winDeferred0_exists {d m p : Ptr} (pf : PFrame d m p) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p 0) D M H L) (room : StackRoom s 56)
    (hAct : M.status = STATUS_ACTIVE) (zPool : M.realizedPool = 0) (zFront : M.maxFrontBps = 0)
    (hSide : L.side ≠ SIDE_FLAT) (hRaw : 0 < L.rawBasis.toNat)
    (hWin : L.entryK < kSideOf L M) (hTotPos : 0 < (M.totalPosPnl + winGain L M).toNat)
    (hSync : SyncFits { L with entryK := kSideOf L M, posPnl := L.posPnl + winGain L M }
      { M with totalPosPnl := M.totalPosPnl + winGain L M } H) :
    let M1 := { M with totalPosPnl := M.totalPosPnl + winGain L M }
    let L1 := { L with entryK := kSideOf L M, posPnl := L.posPnl + winGain L M }
    let nM := UInt64.ofNat (newMarginNat L1 M1 M1.mmBps)
    let nI := UInt64.ofNat (newMarginNat L1 M1 M1.imBps)
    ∃ t, settleAndRefreshLeg d m p 0 curSlot false s = .ok 0 t ∧ StackStep s t 48 ∧
      Ctx s0 t d m p (legPtrAt p 0) D M1
        { H with
          totalMm := (if H.totalMm ≥ L1.cachedMm then H.totalMm - L1.cachedMm else 0) + nM
          totalIm := (if H.totalIm ≥ L1.cachedIm then H.totalIm - L1.cachedIm else 0) + nI
          capital := (lockRebal L1.lockedMm nM H.capital H.totalLockedMm).2.1
          totalLockedMm := (lockRebal L1.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { L1 with
          cachedMm := nM
          cachedIm := nI
          lastRefreshSlot := curSlot
          bankruptMark := 0
          postOracle := if (M1.lastOracleSlot == curSlot) = true then 1 else 0
          lockedMm := (lockRebal L1.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  dsimp only
  have f := pf.leg (by decide : (0 : UInt64).toNat < 8)
  have act : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro hSide hRaw
  have loadK := Percolator.Verify.TypedMultiMarketOutageExit.load_sideSel s m L.side
    Market.kLongOff Market.kShortOff M.kLong M.kShort
    (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)
  change loadU64 m (if L.side == SIDE_LONG then Market.kLongOff else Market.kShortOff) s =
    .ok (kSideOf L M) s at loadK
  obtain ⟨g, a, gr, gs, gm⟩ := coverMulDiv64Sat_ok L.rawBasis (kSideOf L M - L.entryK)
    (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
  obtain ⟨gv, -⟩ := mulDiv64Sat_spec (by decide) (room.mono (by omega)) gr
  have ca := c.stackOnly f gm
  obtain ⟨pp, b, br⟩ : ∃ pp b, creditSatGain m L.posPnl g a = .ok pp b := ⟨_, _, rfl⟩
  obtain ⟨rfl, bsp, -, cb⟩ := creditSatGain_spec f _ _ _ _ _ ca.rd ca.rm ca.rh ca.rl br
  have gain : winGain L M = satAddGain g L.posPnl M.totalPosPnl := by
    rw [winGain, ite_eq_left hWin, winRawGain, ← gv, UInt64.ofNat_toNat]
  obtain ⟨e, er, esp, ce⟩ := ctx_set_Leg_entryK f (ca.trans cb) (kSideOf L M)
  rw [← gain] at ce
  have hDefer := realizeWinnerPnl_deferred_zero_pool (d := d) (m := m) (p := p) ce.rm
    hAct zPool zFront hTotPos (L.posPnl + winGain L M)
  obtain ⟨u, ur, usp, cu⟩ := ctx_set_Leg_posPnl f ce (L.posPnl + winGain L M)
  have hSpE : e.stackSp = a.stackSp := esp.trans bsp
  have hRoomU : StackRoom u 40 := ((gs.room_after (need := 40) (room.mono (by omega))).of_sp_eq hSpE).of_sp_eq usp
  obtain ⟨t, nM, nI, tr, hNmV, hNiV, ct, hStSync, hLF⟩ :=
    TypedWindDownLosingLeg.syncLegMargins_act_exists pf (by decide) curSlot cu hRoomU hSide hRaw hSync
  have hNmEq : nM = UInt64.ofNat (newMarginNat
      { L with entryK := kSideOf L M, posPnl := L.posPnl + winGain L M }
      { M with totalPosPnl := M.totalPosPnl + winGain L M }
      ({ M with totalPosPnl := M.totalPosPnl + winGain L M }).mmBps) :=
    UInt64.toNat_inj.mp (hNmV.trans (Nat.mod_eq_of_lt (hNmV ▸ nM.toNat_lt)).symm)
  have hNiEq : nI = UInt64.ofNat (newMarginNat
      { L with entryK := kSideOf L M, posPnl := L.posPnl + winGain L M }
      { M with totalPosPnl := M.totalPosPnl + winGain L M }
      ({ M with totalPosPnl := M.totalPosPnl + winGain L M }).imBps) :=
    UInt64.toNat_inj.mp (hNiV.trans (Nat.mod_eq_of_lt (hNiV ▸ nI.toNat_lt)).symm)
  rw [hNmEq, hNiEq] at ct
  rw [hNmEq] at hLF
  have hStepU : StackStep s u 8 := by
    refine ⟨(usp.trans hSpE).symm ▸ gs.1, (usp.trans hSpE).symm ▸ gs.2⟩
  refine ⟨t, ?_, hStepU.trans hStSync, ct, hLF⟩
  unfold settleAndRefreshLeg
  refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
    (bind_step (fieldRun Leg.posPnl c.rl) ?_))
  rw [ite_eq_left act]
  refine bind_step loadK (bind_step (fieldRun Leg.entryK c.rl) ?_)
  rw [ite_eq_left hWin]
  refine bind_step gr (bind_step br (bind_step er ?_))
  rw [← gain]
  exact bind_step hDefer (bind_step ur (bind_step tr rfl))

#print axioms creditLegRaw_flat0_exists
#print axioms debitLegRaw_full0_exists
#print axioms settleAndRefreshLeg_winDeferred0_exists

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeChainPrefix."

end Percolator.Verify.TypedTradeChainPrefix
