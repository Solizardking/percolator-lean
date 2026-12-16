import Percolator.Verify.TypedOp23LpGrowModel
import Percolator.Verify.AbstractOp23SettledSpMeta

/-!
Forward existence primitives for `tradeCore` hand-off modes (`mode = 2/3`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowPrims

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownLosingLeg
open Percolator.Verify.AbstractWindDownTrace (sync_run)
open Percolator.Verify.TypedGeneralLiveness (kSideOf SyncFits)
open Percolator.Verify.AbstractLiqMode1HelpersB
open Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.AbstractOp23SettledCtx
open Percolator.Verify.AbstractOp23SettledRealize Percolator.Verify.AbstractOp23SettledRefresh
open Percolator.Verify.AbstractOp23SettledSpMeta Percolator.Verify.TypedOp23LpGrowModel

theorem checkOracleFresh_exists {m : Ptr} {M : Market} {s : SvmState} (rm : Market.read s m = M)
    (curSlot : UInt64)
    (hFresh : (if curSlot ≥ M.lastOracleSlot then curSlot - M.lastOracleSlot else 0) ≤
      M.maxStaleness) :
    checkOracleFresh m curSlot s = .ok () s := by
  unfold checkOracleFresh
  refine bind_step (fieldRun Market.lastOracleSlot rm)
    (bind_step (fieldRun Market.maxStaleness rm) ?_)
  exact guard (decide_eq_true hFresh)

theorem findOrAllocLegSlot_hit_exists {d m p : Ptr} (pf : PFrame d m p) {k : UInt64}
    (hk : k.toNat < 8) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p k) D M H L) (key : Ptr) (mid : UInt64)
    (hit : findLegLoop p mid 0 s = .ok k s) (mktEq : L.market = readPubkey s key) :
    findOrAllocLegSlot p key mid s = .ok k s := by
  have _ := pf.leg hk
  have hLt : k < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr hk
  have hReq : Leg.require_market (legPtrAt p k) key PErr.marketMismatch s = .ok () s :=
    (Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market c.rl).trans mktEq, rfl⟩
  unfold findOrAllocLegSlot
  refine bind_step hit ?_
  simp only [hLt, ↓reduceIte]
  exact bind_step hReq rfl

/-- Unified `findOrAllocLegSlot` forward existence for `unalloc`, `flat`, and `sameSide`. -/
theorem findOrAllocLegSlot_any_exists {d m p : Ptr} (pf : PFrame d m p) (kind : LpStartKind)
    {k : UInt64} (hk : k.toNat < 8) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p k) D M H L)
    (key : Ptr) (mid : UInt64) (valid : SpanValid key 32) (disj : spansDisjoint key 32 p PflOff.size)
    (hAlloc : kind = .unalloc →
      (∀ j : UInt64, j.toNat < 8 →
        (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).marketId ≠ mid) ∧
      (∀ j : UInt64, j.toNat < k.toNat → (Leg.read s (legPtrAt p j)).active ≠ 0) ∧
      L.active = 0)
    (hHit : kind ≠ .unalloc → findLegLoop p mid 0 s = .ok k s ∧ L.market = readPubkey s key) :
    ∃ t, findOrAllocLegSlot p key mid s = .ok k t ∧
      Ctx s0 t d m p (legPtrAt p k) D M H (lpAfterAlloc kind L mid (readPubkey s key)) ∧
      t.stackSp = s.stackSp ∧ t.slot = s.slot := by
  cases kind with
  | unalloc =>
    obtain ⟨hMiss, hOcc, hFree⟩ := hAlloc rfl
    obtain ⟨t, hRun, cT, hSp⟩ :=
      findOrAllocLegSlot_alloc_exists pf hk c key mid valid disj hMiss hOcc hFree
    exact ⟨t, hRun, cT, hSp, (TypedTradeWire3.findOrAllocLegSlot_pres pf key mid hRun).2.2.2.2.2.2.2⟩
  | flat =>
    obtain ⟨hF, hM⟩ := hHit (by decide)
    exact ⟨s, findOrAllocLegSlot_hit_exists pf hk c key mid hF hM, c, rfl, rfl⟩
  | sameSide =>
    obtain ⟨hF, hM⟩ := hHit (by decide)
    exact ⟨s, findOrAllocLegSlot_hit_exists pf hk c key mid hF hM, c, rfl, rfl⟩

/-- `settleAndRefreshLeg ... false` on a flat leg (`side = SIDE_FLAT`) with arbitrary `posPnl ≥ 0`. -/
theorem settleAndRefreshLeg_flatAny_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 48) (flat : L.side = SIDE_FLAT)
    (hFit : LpSettleFits .flat D M H L) :
    ∃ t, settleAndRefreshLeg d m p i curSlot false s = .ok 0 t ∧ StackStep s t 48 ∧
      Ctx s0 t d m p (legPtrAt p i) (flatSettleD D M L) (flatSettleM M L)
        (flatSettleH M H L) (flatSettleL M H L curSlot) := by
  have f := pf.leg hi
  obtain ⟨hReal, hMm, hIm, hLockLe, hCapL, hCapT⟩ := hFit
  obtain ⟨s1, hR, stR, c1⟩ := realizeWinnerPnl_general_exists f c L.posPnl (room.mono (by omega)) hReal
  obtain ⟨s2, hP, sp2, c2⟩ := ctx_set_leg_pnl f c1 (realizeRemPnl M L.posPnl)
  have room2 : StackRoom s2 40 := (stR.room_after room).of_sp_eq sp2
  have hInv : SettleMktInv (realizeM M L.posPnl) M := by
    unfold realizeM
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact .refl _
  have hRhEq : (realizeH H M L.posPnl).totalMm = H.totalMm ∧
      (realizeH H M L.posPnl).totalIm = H.totalIm ∧
      (realizeH H M L.posPnl).totalLockedMm = H.totalLockedMm := by
    unfold realizeH
    split
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨u, nM, nI, hSync, spU, _, _, hZero, cU, _⟩ := sync_run pf hi curSlot c2 room2
    (Or.inl flat) (by simpa only [hInv.minMm, hRhEq.1] using hMm)
    (by simpa only [hInv.minMm, hRhEq.2.1] using hIm)
    (by simpa only [hRhEq.2.2] using hLockLe) (by simpa only [hRhEq.2.2] using hCapT)
  obtain ⟨rfl, rfl⟩ := hZero flat
  have hStep : StackStep s u 48 := (StackStep.of_sp stR (spU.trans sp2)).mono (by omega)
  refine ⟨u, ?_, hStep, cU⟩
  unfold settleAndRefreshLeg
  refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
    (bind_step (fieldRun Leg.posPnl c.rl) ?_))
  simp only [flat, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact bind_step hR (bind_step hP (bind_step hSync rfl))

/-- Unified `settleAndRefreshLeg ... false` for LP (`unalloc`, `flat`, or `sameSide`). -/
theorem settleAndRefreshLeg_lp_exists {d m p : Ptr} (pf : PFrame d m p) (kind : LpStartKind)
    {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 56)
    (hSide : match kind with
      | .sameSide => L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat
      | .unalloc | .flat => L.side = SIDE_FLAT)
    (hFit : LpSettleFits kind D M H L) :
    ∃ t, settleAndRefreshLeg d m p i curSlot false s = .ok 0 t ∧ StackStep s t 56 ∧
      Ctx s0 t d m p (legPtrAt p i) (lpSettleD kind D M H L) (lpSettleM kind M H L)
        (lpSettleH kind M H L) (lpSettleL kind M H L curSlot) := by
  cases kind with
  | sameSide => exact settleAndRefreshLeg_general_exists pf hi curSlot c room hSide.1 hSide.2 hFit
  | flat =>
    obtain ⟨t, hRun, st, cT⟩ :=
      settleAndRefreshLeg_flatAny_exists pf hi curSlot c (room.mono (by omega)) hSide hFit
    exact ⟨t, hRun, st.mono (by omega), cT⟩
  | unalloc =>
    obtain ⟨t, hRun, st, cT⟩ :=
      settleAndRefreshLeg_flatAny_exists pf hi curSlot c (room.mono (by omega)) hSide hFit
    exact ⟨t, hRun, st.mono (by omega), cT⟩

/-- Forward existence of `computeMarginReq qty markP bps`. -/
theorem computeMarginReq_exists (qty markP bps : UInt64) (s : SvmState) (room : StackRoom s 16)
    (hNot : ceilMulDiv qty.toNat markP.toNat POS_SCALE.toNat < 2 ^ 64)
    (hFee : ceilMulDiv (ceilMulDiv qty.toNat markP.toNat POS_SCALE.toNat) bps.toNat BPS_DEN.toNat <
      2 ^ 64) :
    ∃ t, computeMarginReq qty markP bps s = .ok (hoFeeVal qty markP bps) t ∧
      StackStep s t 16 ∧ MemStackOr s t (fun _ => False) ∧
      AbstractLiqMode1ExistsB.Below s t (fun _ => False) := by
  by_cases h0 : qty = 0
  · subst h0
    refine ⟨s, ?_, StackStep.refl _ _, MemStackOr.refl _ _,
      ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩⟩
    unfold computeMarginReq hoFeeVal hoFeeNat
    simp
  · have hNe : (qty == 0) = false := beq_eq_false_iff_ne.mpr h0
    obtain ⟨notW, s1, h1, hNotEq, -, st1, m1, -⟩ :=
      mulDiv64Ceil_succeeds_full qty markP POS_SCALE s (by decide) hNot (room.mono (by omega))
    have hFee' : ceilMulDiv notW.toNat bps.toNat BPS_DEN.toNat < 2 ^ 64 := by
      rw [hNotEq]
      exact hFee
    obtain ⟨feeW, s2, h2, hFeeEq, -, st2, m2, -⟩ :=
      mulDiv64Ceil_succeeds_full notW bps BPS_DEN s1 (by decide) hFee' (st1.room_after room)
    have hVal : feeW = hoFeeVal qty markP bps := by
      unfold hoFeeVal hoFeeNat
      simp only [h0, ↓reduceIte]
      rw [← hNotEq, ← hFeeEq]
      exact UInt64.ofNat_toNat.symm
    have hM1 : MemStackOr s s1 (fun _ => False) := fun x hx => m1 x fun h => hx (Or.inl h)
    have hM2 : MemStackOr s1 s2 (fun _ => False) := fun x hx => m2 x fun h => hx (Or.inl h)
    have hB1 : AbstractLiqMode1ExistsB.Below s s1 (fun _ => False) :=
      ⟨fun x hx => (Math.mulDiv64Ceil_ok_spec qty markP POS_SCALE notW s s1
        (Nat.le_trans (by decide) room.1) h1).2.2.2 x
        (Or.inr (UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun hl => hx (Or.inl hl)))), st1.2⟩
    have hB2 : AbstractLiqMode1ExistsB.Below s1 s2 (fun _ => False) :=
      ⟨fun x hx => (Math.mulDiv64Ceil_ok_spec notW bps BPS_DEN feeW s1 s2
        (st1.room_after room).1 h2).2.2.2 x
        (Or.inr (UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun hl => hx (Or.inl hl)))), st2.2⟩
    refine ⟨s2, ?_, st1.trans st2, hM1.trans_same hM2, hB1.trans hB2⟩
    unfold computeMarginReq
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    exact bind_step h1 (hVal ▸ h2)

/-- Forward existence of `creditTradeFee d m fee`. -/
theorem creditTradeFee_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (fee : UInt64) (hCap : fee.toNat ≤ D.totalCapital.toNat)
    (hRewM : M.rewardAccrued.toNat + fee.toNat < 2 ^ 64)
    (hRewD : D.totalRewards.toNat + fee.toNat < 2 ^ 64) :
    ∃ t, creditTradeFee d m fee s = .ok () t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p lp
        { D with totalCapital := D.totalCapital - fee, totalRewards := D.totalRewards + fee }
        { M with rewardAccrued := M.rewardAccrued + fee } H L := by
  obtain ⟨r1, s1, h1⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalCapitalOff) (delta := fee) (s := s) (by rwa [← c.rd] at hCap)
  obtain ⟨rd1, -, -, -, w1⟩ := Dex.read_after_sub_totalCapital _ _ _ _ _ _ f.vd h1
  have c1 := c.wD f (by decide) (by decide) (c.rd ▸ rd1) w1
  have sp1 : s1.stackSp = s.stackSp := ((subU64At_ok_iff ..).mp h1).2.2.2 ▸ rfl
  obtain ⟨r2, s2, h2⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.rewardAccruedOff) (delta := fee) (s := s1) (by rwa [← c1.rm] at hRewM)
  obtain ⟨rd2, -, -, -, w2⟩ := Market.read_after_add_rewardAccrued _ _ _ _ _ f.vm h2
  have c2 := c1.wM f (by decide) (by decide) (c1.rm ▸ rd2) w2
  have sp2 : s2.stackSp = s1.stackSp := ((addU64AtErr_ok_iff ..).mp h2).2.2.2 ▸ rfl
  have hRewD2 : (s2.readU64 (d + Dex.totalRewardsOff)).toNat + fee.toNat < 2 ^ 64 := by
    have hEq : s2.readU64 (d + Dex.totalRewardsOff) = D.totalRewards :=
      congrArg Dex.totalRewards c2.rd
    rw [hEq]
    exact hRewD
  obtain ⟨r3, s3, h3⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalRewardsOff) (delta := fee) (s := s2) hRewD2
  obtain ⟨rd3, -, -, -, w3⟩ := Dex.read_after_add_totalRewards _ _ _ _ _ f.vd h3
  have c3 := c2.wD f (by decide) (by decide) (c2.rd ▸ rd3) w3
  have sp3 : s3.stackSp = s2.stackSp := ((addU64AtErr_ok_iff ..).mp h3).2.2.2 ▸ rfl
  refine ⟨s3, ?_, sp3.trans (sp2.trans sp1), c3⟩
  unfold creditTradeFee
  exact bind_step h1 (bind_step h2 (bind_step h3 rfl))

/-- Forward existence of `updatePremiumEwma m qty execPrice markP oiRef`. -/
theorem updatePremiumEwma_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (qty execPrice markP oiRef : UInt64) :
    ∃ t, updatePremiumEwma m qty execPrice markP oiRef s = .ok () t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p lp D (hoUpdateEwmaM M qty execPrice markP oiRef) H L := by
  by_cases hSkip : (execPrice == 0 || markP == 0 || oiRef == 0) = true
  · refine ⟨s, ?_, rfl, ?_⟩
    · unfold updatePremiumEwma
      simp only [hSkip, ↓reduceIte]
      rfl
    · unfold hoUpdateEwmaM
      simp only [hSkip, Bool.true_or, ↓reduceIte]
      exact c
  · have hSkipF : (execPrice == 0 || markP == 0 || oiRef == 0) = false :=
      Bool.eq_false_iff.mpr hSkip
    by_cases hCfg : (M.fundingCfg == 0) = true
    · refine ⟨s, ?_, rfl, ?_⟩
      · unfold updatePremiumEwma
        simp only [hSkipF, Bool.false_eq_true, ↓reduceIte]
        refine bind_step (fieldRun Market.fundingCfg c.rm) ?_
        simp only [hCfg, ↓reduceIte]
        rfl
      · unfold hoUpdateEwmaM
        simp only [hSkipF, hCfg, Bool.false_or, ↓reduceIte]
        exact c
    · have hCfgF : (M.fundingCfg == 0) = false := Bool.eq_false_iff.mpr hCfg
      let diff := if execPrice ≥ markP then execPrice - markP else markP - execPrice
      let raw := diff * POS_SCALE / markP
      let cap := M.maxMoveBps * 100
      let nv := fillPremium (execPrice ≥ markP) M.premiumEwma cap raw (qty * POS_SCALE / oiRef)
      obtain ⟨s1, hSet, sp1, c1⟩ : ∃ s1, Market.set_premiumEwma m nv s = .ok () s1 ∧
          s1.stackSp = s.stackSp ∧
          Ctx s0 s1 d m p lp D { M with premiumEwma := nv } H L := by
        obtain ⟨rd, w⟩ := Market.read_after_set_premiumEwma m nv s _ f.vm rfl
        exact ⟨_, rfl, rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩
      refine ⟨s1, ?_, sp1, ?_⟩
      · unfold updatePremiumEwma
        simp only [hSkipF, Bool.false_eq_true, ↓reduceIte]
        refine bind_step (fieldRun Market.fundingCfg c.rm) ?_
        simp only [hCfgF, Bool.false_eq_true, ↓reduceIte]
        exact bind_step (fieldRun Market.maxMoveBps c.rm)
          (bind_step (fieldRun Market.premiumEwma c.rm) hSet)
      · unfold hoUpdateEwmaM
        simp only [hSkipF, hCfgF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact c1

/-- Crediting an existing same-side leg (`L.side ≠ SIDE_FLAT`) adds `rawAdd` and syncs margins. -/
theorem creditLegRaw_sameSide_exists {d m p : Ptr} (pf : PFrame d m p) {k : UInt64}
    (hk : k.toNat < 8) (curSlot : UInt64) (side : UInt8) (rawAdd : UInt64) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p k) D M H L) (room : StackRoom s 40)
    (hOpen : L.side ≠ SIDE_FLAT) (ovf : L.rawBasis.toNat + rawAdd.toNat < 2 ^ 64)
    (pos : 0 < L.rawBasis.toNat + rawAdd.toNat)
    (fits : SyncFits { L with rawBasis := L.rawBasis + rawAdd } M H) :
    ∃ t nM nI, creditLegRaw m p k side rawAdd curSlot s = .ok () t ∧
      nM.toNat = newMarginNat { L with rawBasis := L.rawBasis + rawAdd } M M.mmBps ∧
      nI.toNat = newMarginNat { L with rawBasis := L.rawBasis + rawAdd } M M.imBps ∧
      Ctx s0 t d m p (legPtrAt p k) D M (syncH H L nM nI)
        (syncL { L with rawBasis := L.rawBasis + rawAdd } M.lastOracleSlot H curSlot nM nI) := by
  have f := pf.leg hk
  have hNf : (L.side == SIDE_FLAT) = false := beq_eq_false_iff_ne.mpr hOpen
  obtain ⟨b, s1, hAdd⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := legPtrAt p k)
    (off := Leg.rawBasisOff) (delta := rawAdd) (s := s)
    (by
      rw [show s.readU64 (legPtrAt p k + Leg.rawBasisOff) = L.rawBasis from congrArg Leg.rawBasis c.rl]
      exact ovf)
  obtain ⟨rd, -, -, -, w⟩ := Leg.read_after_add_rawBasis _ _ _ _ _ f.vl hAdd
  have c1 := c.wL f (by decide) (by decide)
    (rd.trans (congrArg (fun l : Leg => { l with rawBasis := l.rawBasis + rawAdd }) c.rl)) w
  have sp1 : s1.stackSp = s.stackSp := ((addU64AtErr_ok_iff ..).mp hAdd).2.2.2 ▸ rfl
  have room1 : StackRoom s1 40 := room.of_sp_eq sp1
  have hPos : 0 < (L.rawBasis + rawAdd).toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt ovf]
    exact pos
  obtain ⟨t, nM, nI, hSync, hM, hI, cT, -, -⟩ :=
    syncLegMargins_act_exists pf hk curSlot c1 room1 hOpen hPos fits
  refine ⟨t, nM, nI, ?_, hM, hI, cT⟩
  unfold creditLegRaw
  refine bind_step (fieldRun Leg.side c.rl) ?_
  simp only [hNf, Bool.false_eq_true, ↓reduceIte]
  exact bind_step hAdd hSync

end Percolator.Verify.TypedOp23LpGrowPrims

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowPrims."
