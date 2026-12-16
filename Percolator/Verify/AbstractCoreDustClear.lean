import Percolator.Verify.AbstractLiqMode1HelpersA
import Percolator.Verify.TypedGeneralLiveness
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.Hygiene
/-! # Issue #192: Cap-0 Dust Leg Clearing on Active Markets (`legCloseCap = 0`, `STATUS_ACTIVE`). -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractCoreDustClear
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify MathSpecs DoStep WitnessAuto LeanSVM.Input HandlerAuto ExecAuto TxBuilderAuto WireAuto ChainLiveness
  TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator TypedAccounts Core Kernels Kernels.Specs
  TradeAndLiqOps AbstractWindDownAndLiveness AbstractWindDownTrace TypedGeneralLiveness AbstractLiqMode1HelpersA
open TypedMultiMarketOutageExit (load_sideSel)
/-- A cap-0 leg (`legCloseCap rawB oi r = 0`) with `0 < oi ≤ r` satisfies `rawB * oi < r`. -/
theorem dust_share_lt_one {rawB oi r : UInt64} {s t : SvmState} (hSp : StackRoom s 8) (hOi : 0 < oi.toNat)
    (hLe : oi.toNat ≤ r.toNat) (hCap : legCloseCap rawB oi r s = .ok 0 t) : rawB.toNat * oi.toNat < r.toNat := by
  obtain ⟨hVal, _⟩ := legCloseCap_spec hSp hCap
  have hrPos := Nat.lt_of_lt_of_le hOi hLe
  rw [UInt64.toNat_zero, ite_eq_right (fun e => by simp [e] at hrPos)] at hVal
  by_cases hGe : oi ≥ r
  · exact (ite_eq_left hGe ▸ hVal) ▸ (Nat.zero_mul oi.toNat).symm ▸ hrPos
  · rw [ite_eq_right hGe] at hVal
    exact Classical.byContradiction fun h => absurd (Nat.div_pos (Nat.le_of_not_lt h) hrPos) (by omega)
/-- Removing a cap-0 dust leg (`rawB * oi < r`, `0 < oi ≤ r`) preserves `oi ≤ r - rawB`. -/
theorem dust_removal_keeps_oi_le_raw {rawB oi r : Nat} (hDust : rawB * oi < r) (hOi : 0 < oi) (hLe : oi ≤ r) :
    rawB ≤ r ∧ oi ≤ r - rawB := by
  by_cases hRb : rawB = 0
  · exact hRb ▸ ⟨Nat.zero_le r, by omega⟩
  · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hRb
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hOi)
    have : rawB + oi ≤ rawB * oi + 1 := ha ▸ hb ▸ (Nat.succ_mul _ _ ▸ Nat.mul_succ _ _ ▸ by omega)
    exact ⟨by omega, by omega⟩
/-- Clearing one cap-0 dust leg raises any bystander's ceiling effective qty by at most `1`. -/
theorem bystander_eff_bump_le_one {rawB oi r bystanderRaw : Nat} (hDust : rawB * oi < r) (hOi : 0 < oi)
    (hLe : oi ≤ r) (hFit : bystanderRaw ≤ r - rawB) :
    (bystanderRaw * oi + (r - rawB) - 1) / (r - rawB) ≤ (bystanderRaw * oi + r - 1) / r + 1 := by
  obtain ⟨hRbLe, hOiLe'⟩ := dust_removal_keeps_oi_le_raw hDust hOi hLe
  let r' := r - rawB
  have hr'Pos := Nat.lt_of_lt_of_le hOi hOiLe'
  let q := (bystanderRaw * oi + r - 1) / r
  have h1 := Nat.mul_comm r q ▸ Nat.div_add_mod (bystanderRaw * oi + r - 1) r
  have h2 := Nat.mod_lt (bystanderRaw * oi + r - 1) (Nat.lt_of_lt_of_le hOi hLe)
  by_cases hGoal : (bystanderRaw * oi + r' - 1) / r' ≤ q + 1
  · exact hGoal
  · have hM0 : (q + 1) * r' + r' ≤ bystanderRaw * oi + r' - 1 :=
      (Nat.succ_mul (q + 1) r').symm ▸ (Nat.le_div_iff_mul_le hr'Pos).mp (Nat.lt_of_not_le hGoal)
    have ⟨hM1, hM2⟩ : (q + 1) * r' = q * r' + r' ∧ (q + 1) * rawB = q * rawB + rawB := by simp [Nat.add_mul]
    have hQi := Nat.lt_of_mul_lt_mul_right (Nat.mul_comm oi r' ▸
      Nat.lt_of_lt_of_le (by omega : (q + 1) * r' < bystanderRaw * oi) (Nat.mul_le_mul_right oi hFit))
    have hQr := Nat.sub_add_cancel hRbLe ▸ Nat.mul_add q r' rawB
    have hBnd2 := Nat.mul_comm rawB oi ▸ Nat.mul_le_mul_right rawB (Nat.le_of_lt hQi)
    omega
/-- Post-clear active market state preserving `oi` and updating `rawBasis` and `adl`. -/
def dustM (M : Market) (side : UInt8) (rawB : UInt64) : Market :=
  if side = SIDE_LONG then
    { M with rawBasisLong := M.rawBasisLong - rawB, adlLong := wdAdl M.oiLong (M.rawBasisLong - rawB) }
  else { M with rawBasisShort := M.rawBasisShort - rawB, adlShort := wdAdl M.oiShort (M.rawBasisShort - rawB) }
private theorem adl_ok (oi r : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ t, deriveAdlU64 oi r s = .ok (wdAdl oi r) t ∧ MemStackOr s t (fun _ => False) := by
  by_cases h0 : r = 0 ∨ oi ≥ r
  · exact ⟨s, by simp [deriveAdlU64, wdAdl, h0], MemStackOr.refl _ _⟩
  · have hLe := Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp fun g => h0 (Or.inr g)))
    have hFit : floorMulDiv ADL_ONE.toNat oi.toNat r.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_comm _ _ ▸ Nat.mul_le_mul_right _ hLe)) ADL_ONE.toNat_lt
    obtain ⟨q, t, hM, hEq, _, _, hMem, _⟩ := mulDiv64_succeeds_full ADL_ONE oi r s (fun e => h0 (Or.inl e)) hFit room
    unfold floorMulDiv at hEq hFit
    have hQ : q = wdAdl oi r := UInt64.toNat_inj.mp
      (by rw [hEq, wdAdl, ite_eq_right h0, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFit])
    exact ⟨t, by simpa only [deriveAdlU64, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, h0, ↓reduceIte, hQ]
      using hM, memStackOr_false_of_stack hMem⟩
/-- Compiled `closeSingleLegSide` on an `ACTIVE` side succeeds for cap-0 dust (`rawB * oi < r`). -/
theorem closeSingleLegSide_active_dust_ok {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState} {D : Dex}
    {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64)
    (hSp : StackRoom s 16) (hOi : 0 < (if side = SIDE_LONG then M.oiLong else M.oiShort).toNat)
    (hLe : (if side = SIDE_LONG then M.oiLong else M.oiShort).toNat ≤
      (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hDust : rawB.toNat * (if side = SIDE_LONG then M.oiLong else M.oiShort).toNat <
      (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ s', (if side == SIDE_LONG then
        closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB false
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB false) s =
        .ok () s' ∧ StackStep s s' 16 ∧ Ctx s0 s' d m p lp D (dustM M side rawB) H L := by
  let oi := if side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨hRbLe, _⟩ := dust_removal_keeps_oi_le_raw hDust hOi hLe
  have hrPos := Nat.lt_of_lt_of_le hOi hLe
  have hrNe : raw ≠ 0 := fun e => Nat.lt_irrefl 0 (by simpa only [raw, e, UInt64.toNat_zero] using hrPos)
  obtain ⟨sC, hCapRun, hStC, hMemC⟩ :
      ∃ sC, legCloseCap rawB oi raw s = .ok 0 sC ∧ StackStep s sC 8 ∧ MemStackOr s sC (fun _ => False) := by
    by_cases hGe : oi ≥ raw
    · have hRb : rawB = 0 := UInt64.toNat_inj.mp (Classical.byContradiction fun hz => absurd (Nat.le_antisymm hLe
        (UInt64.le_iff_toNat_le.mp hGe) ▸ (hDust : rawB.toNat * oi.toNat < raw.toNat))
        (Nat.not_lt.mpr (Nat.le_mul_of_pos_left raw.toNat (Nat.pos_of_ne_zero hz))))
      exact ⟨s, by simp [legCloseCap, hrNe, hGe, hRb], StackStep.refl _ _, MemStackOr.refl _ _⟩
    · have hDiv0 : floorMulDiv rawB.toNat oi.toNat raw.toNat = 0 := Nat.div_eq_of_lt hDust
      obtain ⟨q, sC, hMul, hQeq, _, hSt, hMem, _⟩ :=
        mulDiv64_succeeds_full rawB oi raw s hrNe (hDiv0 ▸ by decide) (hSp.mono (by decide))
      exact ⟨sC, by simp [legCloseCap, hrNe, hGe, hMul, UInt64.toNat_inj.mp ((hQeq.trans hDiv0).trans
        UInt64.toNat_zero.symm)], hSt, memStackOr_false_of_stack hMem⟩
  have cC := c.stackOnly f hMemC
  have rOi := load_sideSel s m side Market.oiLongOff Market.oiShortOff _ _
    (congrArg Market.oiLong c.rm) (congrArg Market.oiShort c.rm)
  have rRaw := load_sideSel s m side Market.rawBasisLongOff Market.rawBasisShortOff _ _
    (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)
  by_cases hl : side = SIDE_LONG
  all_goals simp only [dustM, oi, raw, beq_iff_eq, hl, ↓reduceIte] at rOi rRaw hCapRun hRbLe ⊢
  case' pos => obtain ⟨_, putRaw, sp1, c1⟩ := ctx_set_Market_rawBasisLong f cC (M.rawBasisLong - rawB)
  case' neg => obtain ⟨_, putRaw, sp1, c1⟩ := ctx_set_Market_rawBasisShort f cC (M.rawBasisShort - rawB)
  all_goals obtain ⟨_, adl, fw⟩ := adl_ok _ _ ((StackStep.room_after (need := 8) (k := 8) hSp hStC).of_sp_eq sp1)
            have c2 := c1.stackOnly f fw
  case' pos => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlLong f c2 (wdAdl M.oiLong (M.rawBasisLong - rawB))
  case' neg => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlShort f c2 (wdAdl M.oiShort (M.rawBasisShort - rawB))
  all_goals
    have hRun : (if side == SIDE_LONG then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff
        Market.adlLongOff rawB false else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff
        Market.adlShortOff rawB false) s = .ok () t := by
      simp only [beq_iff_eq, hl, ↓reduceIte]
      unfold closeSingleLegSide
      refine bind_step rOi (bind_step rRaw ?_)
      rw [ite_eq_left (by decide)]
      exact bind_step hCapRun (bind_step (guard (by simp))
        (bind_step (checkedSub64_succeeds _ _ _ sC hRbLe) (bind_step putRaw (bind_step adl putAdl))))
    exact ⟨t, by simpa only [beq_iff_eq, hl, ↓reduceIte] using hRun, TypedLiqPhases.closeSingleLegSide_stack
      _ _ _ _ _ _ hSp (by simpa only [beq_iff_eq, hl, ↓reduceIte] using hRun), post⟩
private theorem minMm_le_newMargin (L : Leg) (M : Market) (bps : UInt64) (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) : M.minMm.toNat ≤ newMarginNat L M bps := by
  dsimp only [newMarginNat]
  generalize marginAdlFloorNat _ _ _ _ _ _ = mg
  split
  · exact Nat.le_refl _
  · next h => exact Nat.le_of_not_lt fun hlt => h ⟨⟨hs, hr⟩, hlt⟩
section ActiveDustClear
variable (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
local notation "mkt0" => Market.readBytes m.data
local notation "hdr0" => PortfolioHeader.readBytes f.data
local notation "slot0" => portfolioLayout.readSlotBytes f.data
/-- Compiled `Core.dispatch` & `handleClearDeadLeg` clear cap-0 dust on `ACTIVE`, releasing `lockedMm`. -/
theorem handleClearDeadLeg_active_dust_ok (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] clearDeadIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid) (size :
      d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (mkt0).magic = MAGIC_MARKET ∧ (hdr0).magic = MAGIC_PORTFOLIO)
    (linked : (mkt0).dex = dexKey ∧ (hdr0).dex = dexKey) (activeSt : (mkt0).status = STATUS_ACTIVE) (idx : UInt64)
    (idxLt : idx.toNat < 8) (first : ∀ j < idx.toNat, (slot0 j).active = 0 ∨ (slot0 j).marketId ≠ (mkt0).marketId)
    (target : (slot0 idx.toNat).active ≠ 0 ∧ (slot0 idx.toNat).marketId = (mkt0).marketId ∧
      (slot0 idx.toNat).market = mktKey ∧ (slot0 idx.toNat).side ≠ SIDE_FLAT ∧ 0 < (slot0 idx.toNat).rawBasis.toNat)
    (settled : (slot0 idx.toNat).entryK =
      (if (slot0 idx.toNat).side = SIDE_LONG then (mkt0).kLong else (mkt0).kShort) ∧ (slot0 idx.toNat).posPnl = 0)
    (dust : let oi := if (slot0 idx.toNat).side = SIDE_LONG then (mkt0).oiLong else (mkt0).oiShort
      let raw := if (slot0 idx.toNat).side = SIDE_LONG then (mkt0).rawBasisLong else (mkt0).rawBasisShort
      0 < oi.toNat ∧ oi.toNat ≤ raw.toNat ∧ (slot0 idx.toNat).rawBasis.toNat * oi.toNat < raw.toNat)
    (legsLeft : 0 < (mkt0).activeLegs.toNat) (hF : SyncFits (slot0 idx.toNat) mkt0 hdr0) :
    ∃ t, handleClearDeadLeg ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] clearDeadIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] clearDeadIx pid) = .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧ d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        f'.data.size = f.data.size ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧ Market.readBytes m'.data =
          { dustM mkt0 (slot0 idx.toNat).side (slot0 idx.toNat).rawBasis with activeLegs := (mkt0).activeLegs - 1 } ∧
        PortfolioHeader.readBytes f'.data = { hdr0 with
          capital := (hdr0).capital + (slot0 idx.toNat).lockedMm,
          totalMm := if (hdr0).totalMm ≥ (slot0 idx.toNat).cachedMm then (hdr0).totalMm - (slot0 idx.toNat).cachedMm
            else 0, totalIm := if (hdr0).totalIm ≥ (slot0 idx.toNat).cachedIm then
            (hdr0).totalIm - (slot0 idx.toNat).cachedIm else 0,
          totalLockedMm := (hdr0).totalLockedMm - (slot0 idx.toNat).lockedMm } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = zeroLeg ∧
        ∀ j < 8, j ≠ idx.toNat → portfolioLayout.readSlotBytes f'.data j = slot0 j) := by
  let S := exitSetup (ix := clearDeadIx) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ :=
    exitFacts S hd hm hf owner size magic linked idxLt first ⟨target.1, target.2.1, target.2.2.1⟩
  obtain ⟨clk, clock, clockFrame, hspv⟩ := clock_sample S.slots
  obtain ⟨pre, -⟩ := rd _ (MemStackOr.refl _ _)
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  have room : StackRoom clk 112 := by rw [StackRoom, hspv]
                                      decide
  have f0 := pf.leg idxLt
  generalize hL0 : slot0 idx.toNat = L0 at *
  generalize hM0 : mkt0 = M0 at *
  generalize hH0 : hdr0 = H0 at *
  have hc : (L0.side != SIDE_FLAT && decide (L0.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using target.2.2.2
  obtain ⟨sA1, hK1, spK1, cK1⟩ := ctx_set_Leg_entryK f0 c0 (if L0.side = SIDE_LONG then M0.kLong else M0.kShort)
  obtain ⟨sA2, hK2, spK2, cK2⟩ := ctx_set_Leg_posPnl f0 cK1 0
  have hRmSync : StackRoom sA2 40 := (room.mono (by omega)).of_sp_eq (spK2.trans spK1)
  obtain ⟨_, sa, hSync1, -⟩ :=
    TypedGeneralLiveness.sync_act pf idxLt c.slot cK2 hRmSync target.2.2.2.1 target.2.2.2.2 hF
  obtain ⟨_, _, _, _, _, hMmN, hImN, lockFits, capFits⟩ := hF
  obtain ⟨nM, nI, a1, a2, cs, lf1, -⟩ :=
    syncLegMargins_spec pf idxLt c.slot sA2 sa cK2.rd cK2.rm cK2.rh cK2.rl hRmSync hSync1
  dsimp only at cs lf1
  have hset : settleAndRefreshLeg (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      idx c.slot true clk = .ok 0 sa := by
    unfold settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side c0.rl) (bind_step (fieldRun Leg.rawBasis c0.rl)
      (bind_step (fieldRun Leg.posPnl c0.rl) (ite_eq_left hc ▸ bind_step (load_sideSel clk _ L0.side
        Market.kLongOff Market.kShortOff _ _ (congrArg Market.kLong c0.rm) (congrArg Market.kShort c0.rm))
        (bind_step (fieldRun Leg.entryK c0.rl) ?_))))
    rw [ite_eq_right (settled.1 ▸ UInt64.lt_irrefl _), ite_eq_right (settled.1 ▸ UInt64.lt_irrefl _), settled.2]
    exact bind_step hK1 (bind_step (rfl : realizeWinnerPnl _ _ _ 0 sA1 = .ok 0 sA1)
      (bind_step hK2 (bind_step hSync1 rfl)))
  have hSpA := StackStep.room_after (need := 56) (k := 56) room
    (AbstractLiqMode1Base.settle_keeps pf idxLt c.slot true (room.mono (by omega)) hset).2
  have c1 := (Ctx.init (s := sa)).cc cs.rd cs.rm cs.rh cs.rl
  obtain ⟨s1, h1, sp1, c2⟩ := closeSingleLegSide_active_dust_ok f0 c1 L0.side L0.rawBasis
    (hSpA.mono (by omega)) dust.1 dust.2.1 dust.2.2
  obtain ⟨s2, h2, sp2, c3⟩ := ctx_set_Leg_side f0 c2 SIDE_FLAT
  obtain ⟨s3, h3, sp3, c4⟩ := ctx_set_Leg_rawBasis f0 c3 0
  have ⟨sameMin, sameCount⟩ : (dustM M0 L0.side L0.rawBasis).minMm = M0.minMm ∧
      (dustM M0 L0.side L0.rawBasis).activeLegs = M0.activeLegs :=
    if h : L0.side = SIDE_LONG then by simp [dustM, h] else by simp [dustM, h]
  obtain ⟨_, s4, h4, sp4, c5⟩ := ctx_sub_Market_activeLegs f0 c4 1 (sameCount.symm ▸ legsLeft)
  change nM.toNat = newMarginNat L0 M0 M0.mmBps at a1
  change nI.toNat = newMarginNat L0 M0 M0.imBps at a2
  have hmin1 := minMm_le_newMargin L0 M0 M0.mmBps target.2.2.2.1 target.2.2.2.2
  have hmin2 := minMm_le_newMargin L0 M0 M0.imBps target.2.2.2.1 target.2.2.2.2
  have hb1 := tot_back (if H0.totalMm ≥ L0.cachedMm then H0.totalMm - L0.cachedMm else 0) nM (by omega)
  have hb2 := tot_back (if H0.totalIm ≥ L0.cachedIm then H0.totalIm - L0.cachedIm else 0) nI (by omega)
  obtain ⟨locked, capital⟩ := lf1
  have hSp4 :=
    (StackStep.room_after (need := 40) (k := 16) (hSpA.mono (by omega)) sp1).of_sp_eq (sp4.trans (sp3.trans sp2))
  obtain ⟨s5, _, _, h5, -, -, -, hflat, c6, lf2⟩ := by
    apply sync_run pf idxLt c.slot c5 hSp4 (Or.inl rfl)
    all_goals simp only [sameMin, hb1, hb2]
    all_goals omega
  obtain ⟨rfl, rfl⟩ := hflat rfl
  obtain ⟨s6, h6⟩ := op17_freeLeg_total _ idx s5
  obtain ⟨w7, z7, -, -, hh7, dd7, mm7⟩ := freeLegIfEmpty_spec pf idx idxLt _ s6 h6
  have hrun : handleClearDeadLeg ACC_MEM_LO S.slots.sPre = .ok () s6 := by
    unfold handleClearDeadLeg
    refine bind_step (dexMarketPortfolio_unpack S.slots rfl rfl rfl) <| checks _ _ <| bind_step (fieldRun
      Market.status pre.rm) <| bind_step (guard ((Bool.or_eq_true _ _).mpr (Or.inl (beq_iff_eq.mpr activeSt)))) <|
      bind_step clock <| scan _ _ <| bind_step (fieldRun Leg.side c0.rl) <| bind_step (fieldRun Leg.rawBasis c0.rl)
      <| bind_step (guard hc) <| bind_step hset ?_
    rw [ite_eq_right (show ¬ ((0 : UInt64) > 0) by decide),
      beq_false_of_ne (show M0.status ≠ STATUS_WINDDOWN from activeSt ▸ by decide)]
    by_cases hb : (L0.side == SIDE_LONG) = true
    all_goals simp only [hb, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
    all_goals exact bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 (bind_step h5 h6))))
  refine ⟨s6, hrun, (route_serialized bounds (by decide)).trans hrun, (epi clk s6 clockFrame (((op17_wall_of_ctx f0
    (cK2.trans cs)).trans_same (op17_wall_of_ctx f0 c6)).trans_same (MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ =>
      Or.inr (Or.inr (Or.inr (by simpa only [List.mem_singleton.mp hg, inFieldSpan, u64_add_0] using hx)))) w7))
    fun d' m' f' eD eM eH eL eO => ?_).1⟩
  refine ⟨eD.trans (dd7.trans c6.rd), by rw [eM, mm7, c6.rm, sameCount], ?_,
    eL.trans (z7 (c6.rl ▸ ⟨target.1, rfl, rfl, rfl, lockRebal_zero_fst _ _ _⟩)), eO⟩
  rw [eH, hh7, c6.rh]
  obtain ⟨g1, g2⟩ := lf2
  simp only [hb1, hb2, u64_add_0, lockRebal_zero_fst, UInt64.toNat_zero] at g1 g2 ⊢
  have := u64_add_toNat_noWrap (a := H0.capital) (b := L0.lockedMm) (by omega)
  have := u64_sub_toNat (x := H0.totalLockedMm) (y := L0.lockedMm) (by omega)
  congr 1
  all_goals exact UInt64.toNat_inj.mp (by omega)
end ActiveDustClear
private abbrev dK (n : UInt64) : Pubkey := ⟨0x44555354, 0, 0, n⟩
private def dMs : List TxAccMeta := [⟨dK 2, true⟩, ⟨dK 3, true⟩, ⟨dK 4, true⟩]
private def dDexPs : List BufPiece :=
  [.word MAGIC_DEX.toUInt64, .zeros 64, .word 1, .word 1, .word 50, .word 50, .zeros 32]
private def dMktPs : List BufPiece := [.word MAGIC_MARKET.toUInt64, .word 1, .pub (dK 2), .zeros 32, .word 1000000,
  .word 100, .zeros 32, .word 1000, .word 500, .zeros 24, .word 1000, .zeros 32, .word 1000, .word 0, .word 2000001,
  .word 0, .word 500, .word ADL_ONE, .word K_ZERO, .word K_ZERO, .zeros 16, .word 1, .word 50, .zeros 160]
private def dPflPs : List BufPiece := [.word (MAGIC_PORTFOLIO.toUInt64 ||| ((1 : UInt64) <<< 32)), .word 1, .word 50,
  .pub (dK 2), .pub (dK 5), .word 0, .word 50, .word 100, .zeros 32, .word ((1 : UInt64) ||| ((1 : UInt64) <<< 8)),
  .word 1, .pub (dK 3), .word 2, .word K_ZERO, .word 0, .word 50, .word 100, .word 100, .word 50, .zeros 728]
private def dSpecs : List SerializedAccSpec := [⟨false, 255, 0, 1, 0, dK 2, dK 1, 1000000, 136⟩,
  ⟨false, 255, 0, 1, 0, dK 3, dK 1, 1000000, 464⟩, ⟨false, 255, 0, 1, 0, dK 4, dK 1, 1000000, 976⟩]
private abbrev dPtr (i : Nat) : Ptr := AccountView.dataPtr (accPtr ACC_MEM_LO dSpecs i)
private def dChain : Chain := mkChain 100 [mkAcct (dK 2) (dK 1) 1000000 (baOfPieces dDexPs),
  mkAcct (dK 3) (dK 1) 1000000 (baOfPieces dMktPs), mkAcct (dK 4) (dK 1) 1000000 (baOfPieces dPflPs)]
private def dPairs := [(dDexPs, 136, dSpecs[0]), (dMktPs, 464, dSpecs[1]), (dPflPs, 976, dSpecs[2])]
private def dPred (_ : Unit) (s : SvmState) : Bool :=
  ((Market.read s (dPtr 1)).oiLong == 1000) && ((Market.read s (dPtr 1)).rawBasisLong == 1999999) &&
  ((Market.read s (dPtr 1)).activeLegs == 0) && ((PortfolioHeader.read s (dPtr 2)).capital == 50) &&
  ((PortfolioHeader.read s (dPtr 2)).totalLockedMm == 0) && ((Leg.read s (dPtr 2 + 144)).active == 0)
private theorem dSpecs_eq : txAccSpecs dChain dMs [] = dSpecs :=
  by simp only [txAccSpecs, dMs, txAccSpecsAux, Chain.acctOrEmpty, dChain, mkChain, mkAcct]
     decide +kernel
/-- Concrete `decide +kernel` non-vacuity witness on an `ACTIVE` market at `oiLong = maxOi = 1000`. -/
theorem dust_clear_active_nonvacuity_witness :
    ∃ sPost, Core.dispatch ACC_MEM_LO (serializeTx dChain dMs [] clearDeadIx (dK 1)) = .ok () sPost ∧
      (Market.read sPost (dPtr 1)).oiLong = 1000 ∧ (Market.read sPost (dPtr 1)).rawBasisLong = 1999999 ∧
      (Market.read sPost (dPtr 1)).activeLegs = 0 ∧ (PortfolioHeader.read sPost (dPtr 2)).capital = 50 ∧
      (PortfolioHeader.read sPost (dPtr 2)).totalLockedMm = 0 ∧ (Leg.read sPost (dPtr 2 + 144)).active = 0 := by
  have hEq : serializeTx dChain dMs [] clearDeadIx (dK 1) = fastSerializeTx dChain dSpecs dPairs 3 32584
      clearDeadIx (dK 1) := by
    refine fastSerializeMem_eq_serializeTx dChain dMs [] clearDeadIx (dK 1) dSpecs dPairs 3 32584
      dSpecs_eq rfl (fun j _ h2 => ?_) rfl (by decide +kernel)
    match j with
    | 0 | 1 | 2 => exact ⟨rfl, rfl, rfl⟩
    | n + 3 => exact absurd h2 (Nat.not_lt.mpr (Nat.le_add_left 3 n))
  obtain ⟨⟨⟩, sPost, hDisp, hPred⟩ := of_stepOkPred (by decide +kernel : stepOkPred
    (Core.dispatch ACC_MEM_LO (fastSerializeTx dChain dSpecs dPairs 3 32584 clearDeadIx (dK 1))) dPred = true)
  simp only [dPred, Bool.and_eq_true, beq_iff_eq] at hPred
  exact ⟨sPost, hEq ▸ hDisp, hPred.1.1.1.1.1, hPred.1.1.1.1.2, hPred.1.1.1.2, hPred.1.1.2, hPred.1.2, hPred.2⟩
end Percolator.Verify.AbstractCoreDustClear
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreDustClear."