import Percolator.Verify.AbstractLiqMode1Exact
import Percolator.Verify.TypedLiqMeta
namespace Percolator.Verify.AbstractLiqMode1HeadlineA
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
  Percolator.Verify.AbstractKernelInvPfl Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractLiqMode1Base
  Percolator.Verify.TypedLiqMeta Percolator.Verify.AbstractCoreExactRules Percolator.Verify.TypedOpenEquityKernels
  Percolator.Verify.TypedOpenSettleEquity Percolator.Verify.AbstractLiqMode1Helpers2
  Percolator.Verify.AbstractLiqMode1Exact
/-- Clean CPI-transfer frame condition for the fee transfer CPI. -/
def FeeCpiFrame (d m v k : Ptr) (u sFee : SvmState) : Prop :=
  MemStackOr u sFee (fun x => ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x ∧
    ¬ inSpan v PflOff.size x ∧ ¬ inSpan k PflOff.size x) ∧
  StackRoom sFee 600
/-- Ceiling effective-qty formula matching `effQtyCeil` on a market side. -/
def sideEffQtyNat (mkt : Market) (side : UInt8) (rawClose : UInt64) : Nat :=
  let oi := if side = SIDE_LONG then mkt.oiLong else mkt.oiShort
  let rb := if side = SIDE_LONG then mkt.rawBasisLong else mkt.rawBasisShort
  if rb = 0 then 0 else if oi ≥ rb then rawClose.toNat
  else (rawClose.toNat * oi.toNat + rb.toNat - 1) / rb.toNat
/-- Full value-level result of a successful mode-1 `handleLiquidate` (partial or full,
arbitrary `reqQty` and arbitrary `liqFeeBps`). -/
structure Mode1LiqSummary (m v k : Ptr) (side : UInt8) (reqQty rawB slotIdx liqFee rawClose : UInt64)
    (s sSettle sPost : SvmState) (keeperSlot : UInt64) (sKSet : SvmState) : Prop where
  slotLt : slotIdx.toNat < 8
  keeperSlotLt : keeperSlot.toNat < 8
  rawCloseDef : rawClose = liqRawClose 0 (PortfolioHeader.read sSettle v).capital
    (Leg.read sSettle (legPtrAt v slotIdx)).lockedMm reqQty rawB
  underMargined : legEquityState sSettle v slotIdx < (Leg.read sSettle (legPtrAt v slotIdx)).cachedMm.toNat
  feeExact : liqFee.toNat = liqFeeExact (sideEffQtyNat (Market.read s m) side rawClose)
    (Market.read s m).markPrice.toNat (Market.read s m).liqFeeBps.toNat
    ((PortfolioHeader.read sSettle v).capital.toNat +
      (Leg.read sSettle (legPtrAt v slotIdx)).lockedMm.toNat)
  victimEntrySettlePort : MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt v slotIdx)) 0
    (portfolioEquityState s v) (portfolioEquityState sSettle v)
  victimEntrySettleLeg : MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt v slotIdx)) 0
    (legEquityState s v slotIdx) (legEquityState sSettle v slotIdx)
  victimPostPortExact : portfolioEquityState sPost v + liqFee.toNat = portfolioEquityState sSettle v
  victimPostLegExact : legEquityState sPost v slotIdx + liqFee.toNat = legEquityState sSettle v slotIdx
  mktOiRawAdlUnchanged : MktTradeFieldsEq (Market.read sPost m) (Market.read s m)
  keeperSide : (Leg.read sPost (legPtrAt k keeperSlot)).side = side
  keeperRawGain : (Leg.read sPost (legPtrAt k keeperSlot)).rawBasis.toNat =
    (if (Leg.read s (legPtrAt k keeperSlot)).active = 0 then 0
     else (Leg.read s (legPtrAt k keeperSlot)).rawBasis.toNat) + rawClose.toNat
  keeperEntryK :
    ((Leg.read s (legPtrAt k keeperSlot)).active = 0 ∨
     (Leg.read s (legPtrAt k keeperSlot)).side = SIDE_FLAT ∨
     (Leg.read s (legPtrAt k keeperSlot)).rawBasis ≠ 0) →
    (Leg.read sPost (legPtrAt k keeperSlot)).entryK =
      if side = SIDE_LONG then (Market.read s m).kLong else (Market.read s m).kShort
  keeperPostSettlePortEq : portfolioEquityState sPost k = portfolioEquityState sKSet k
  keeperPostSettleLegEq : legEquityState sPost k keeperSlot = legEquityState sKSet k keeperSlot
  keeperEntrySettlePort :
    ((Leg.read s (legPtrAt k keeperSlot)).active = 0 →
      portfolioEquityState sPost k + (Leg.read s (legPtrAt k keeperSlot)).posPnl.toNat =
        portfolioEquityState s k) ∧
    ((Leg.read s (legPtrAt k keeperSlot)).active ≠ 0 →
      MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt k keeperSlot)) 0
        (portfolioEquityState s k) (portfolioEquityState sPost k))
  keeperEntrySettleLeg :
    ((Leg.read s (legPtrAt k keeperSlot)).active = 0 →
      legEquityState sPost k keeperSlot = (PortfolioHeader.read s k).capital.toNat) ∧
    ((Leg.read s (legPtrAt k keeperSlot)).active ≠ 0 →
      MarkSettleEquityRule (Market.read s m) (Leg.read s (legPtrAt k keeperSlot)) 0
        (legEquityState s k keeperSlot) (legEquityState sPost k keeperSlot))
theorem wall_disj_keeper {d m v k : Ptr} (fr : Mode1Frame d m v k) {i : UInt64} (hi : i.toNat < 8) :
    ∀ x, inSpan k PflOff.size x → ¬ Wall d m v (legPtrAt v i) x := by
  rintro x hx (hd | hm | hv | hl)
  · exact not_inSpan_of_spansDisjoint fr.pfK.dp hx (inFieldSpans_inSpan fr.pfV.vd (by decide) hd)
  · exact not_inSpan_of_spansDisjoint fr.pfK.mp hx (inFieldSpans_inSpan fr.pfV.vm (by decide) hm)
  · exact not_inSpan_of_spansDisjoint fr.disjVK hx (inFieldSpans_inSpan fr.pfV.vp (by decide) hv)
  · exact not_inSpan_of_spansDisjoint fr.disjVK hx (Specs.legLayout.elemSpan_sub_totalSpan fr.pfV.vp hi
      ((legLayout_ptr v i).symm ▸ inFieldSpans_inSpan (fr.pfV.leg hi).vl (by decide) hl))
theorem markSettle_congr {m1 m2 : Market} {L : Leg} {sf : UInt64} {a b : Nat}
    (hm : MktTradeFieldsEq m1 m2) : MarkSettleEquityRule m1 L sf a b ↔ MarkSettleEquityRule m2 L sf a b := by
  unfold MarkSettleEquityRule
  rw [hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1]
theorem accMemUnchanged_of_pflFoot {d m v acc : Ptr} {s t : SvmState}
    (pf : PFrame d m v) (hLo : STACK_MEM_HI.toNat ≤ acc.toNat)
    (hDisj : ∀ x, inSpanNat acc 88 x → ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x ∧ ¬ inSpan v PflOff.size x)
    (hMem : MemStackOr s t (PflFoot d m v)) : AccMemUnchanged s t acc 88 := by
  intro x hx
  refine (hMem x ?_).symm
  rintro (hStk | hd | hm | hv')
  · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hStk (Nat.le_trans hLo hx.1))
  · exact (hDisj x hx).1 (inFieldSpans_inSpan pf.vd (by decide) hd)
  · exact (hDisj x hx).2.1 (inFieldSpans_inSpan pf.vm (by decide) hm)
  · exact (hDisj x hx).2.2 hv'
theorem nextCursor_of_accMemUnchanged {acc r : Ptr} {s1 s2 : SvmState}
    (hv : SpanValid acc 88) (hUnch : AccMemUnchanged s1 s2 acc 88)
    (h : AccountView.nextCursor acc s2 = .ok r s2) : AccountView.nextCursor acc s1 = .ok r s1 := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h0 : s2.readU8 acc = s1.readU8 acc := (hUnch acc ⟨Nat.le_refl _, by omega⟩).symm
  have h80 : s2.readU64 (acc + ABI.accDataLenOffset) = s1.readU64 (acc + ABI.accDataLenOffset) := by
    have hNw := hv.field_noWrap (by decide : ABI.accDataLenOffset.toNat + 8 ≤ (88 : UInt64).toNat)
    have hOff : ABI.accDataLenOffset.toNat = 80 := rfl
    have hEq80 := hNw.1
    exact readU64_eq_of_mem_agree hNw.2.1 fun x hx =>
      (hUnch x ⟨Nat.le_trans (by omega) hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩).symm
  obtain ⟨_, hRes⟩ := (nextCursor_ok_iff acc r s2 s2).mp h
  rw [h0, h80] at hRes
  exact (nextCursor_ok_iff acc r s1 s1).mpr ⟨rfl, hRes⟩
theorem checkOwnedMagic_magic {acc pid sz : Ptr} {magic : UInt32} {err : UInt64} {s : SvmState}
    (h : checkOwnedMagic acc pid sz magic err s = .ok () s) :
    s.readU32 (AccountView.dataPtr acc) = magic :=
  (PeelFrameAuto.bind_checkOwnedMagic_ok (f := fun _ => pure ())
    ((bind_ok_iff _ _ () s s).mpr ⟨(), s, h, rfl⟩)).1.2.2
private theorem quiet_step {α : Type} {s t u : SvmState} {v : α} {m : SolanaM α}
    (h : MPq s t ∧ t.stackSp = s.stackSp) (hm : SvmMetaPres m) (hp : PrivPres m) (hk : m t = .ok v u)
    (hsp : u.stackSp = t.stackSp) : MPq s u ∧ u.stackSp = s.stackSp :=
  ⟨h.1.trans (MPq.of_pres hm hp hk), hsp.trans h.2⟩
theorem liqFeeBlock_equity_mpq {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cap lock fee : UInt64} {t1 t2 t3 t4 t5 : Ptr} {s t : SvmState} (hCap : (PortfolioHeader.read s p).capital = cap)
    (hLock : (Leg.read s (legPtrAt p i)).lockedMm = lock) (hLe : fee.toNat ≤ cap.toNat + lock.toNat)
    (h : liqFeeBlock d p (legPtrAt p i) cap lock fee t1 t2 t3 t4 t5 s = .ok () t) :
    (fee = 0 ∧ t = s) ∨
    (0 < fee.toNat ∧ ∃ u : SvmState, portfolioEquityState u p + fee.toNat = portfolioEquityState s p ∧
      legEquityState u p i + fee.toNat = legEquityState s p i ∧ Market.read u m = Market.read s m ∧
      MemStackOr s u (Wall d m p (legPtrAt p i)) ∧ MPq s u ∧ u.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 fee (Dex.read s d).decimals
        TAG_DEX_VAULT t5 (Dex.read s d).vaultBump u = .ok () t) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold liqFeeBlock at h
  refine if hp : fee > 0 then Or.inr ⟨UInt64.lt_iff_toNat_lt.mp hp, ?_⟩ else
    Or.inl ⟨u64_eq_zero_of_not_pos hp, ((pure_ok_iff ..).mp (by simpa only [hp, ↓reduceIte] using h)).2⟩
  · have hff := minU_toNat fee cap
    unfold minU at hff
    have hSplit : (feeFreeOf fee cap).toNat + (fee - feeFreeOf fee cap).toNat = fee.toNat := by
      have hle : (feeFreeOf fee cap).toNat ≤ fee.toNat := Nat.le_trans (Nat.le_of_eq hff) (Nat.min_le_left _ _)
      rw [u64_sub_toNat hle]
      omega
    have hCore : ∃ u : SvmState,
        (PortfolioHeader.read u p).capital.toNat + (feeFreeOf fee cap).toNat = cap.toNat ∧
        (PortfolioHeader.read u p).totalLockedMm.toNat + (fee - feeFreeOf fee cap).toNat =
          (PortfolioHeader.read s p).totalLockedMm.toNat ∧
        (Leg.read u (legPtrAt p i)).lockedMm.toNat + (fee - feeFreeOf fee cap).toNat = lock.toNat ∧
        (Leg.read u (legPtrAt p i)).posPnl = (Leg.read s (legPtrAt p i)).posPnl ∧
        Market.read u m = Market.read s m ∧
        (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
        MemStackOr s u (Wall d m p (legPtrAt p i)) ∧ MPq s u ∧ u.stackSp = s.stackSp ∧
        LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 fee (Dex.read s d).decimals
          TAG_DEX_VAULT t5 (Dex.read s d).vaultBump u = .ok () t := by
      have md : MPq s s ∧ s.stackSp = s.stackSp := ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      by_cases hf : (if fee < cap then fee else cap) > 0
      all_goals by_cases hl : fee - (if fee < cap then fee else cap) > 0
      all_goals simp only [hp, hf, hl, ↓reduceIte] at h
      iterate 2
        setH PortfolioHeader.read_after_set_capital
        have md := quiet_step md (SvmMetaPres.st64 _ _ _) (PrivPres.st64 _ _ _) hk (storeU64_sp hk)
        rotate_left
      iterate 2
        setL Leg.read_after_set_lockedMm
        have md := quiet_step md (SvmMetaPres.st64 _ _ _) (PrivPres.st64 _ _ _) hk (storeU64_sp hk)
        sbH PortfolioHeader.read_after_sub_totalLockedMm
        have md := quiet_step md (SvmMetaPres.sub64 _ _ _ _) (PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
        rotate_left 2
      all_goals
        sbD Dex.read_after_sub_totalCapital
        have md := quiet_step md (SvmMetaPres.sub64 _ _ _ _) (PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
        sbD Dex.read_after_sub_vaultBalance
        have md := quiet_step md (SvmMetaPres.sub64 _ _ _ _) (PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
        getD Dex.get_decimals_ok_iff
        getD Dex.get_vaultBump_ok_iff
        refine ⟨_, ?_, ?_, ?_, by rw [c.rl], c.rm, fun j hj ne => Ctx.other_leg pf hi hj ne.symm c,
          c.w, md.1, md.2, h⟩
        all_goals
          first | rw [c.rh] | rw [c.rl]
          unfold feeFreeOf
          u64_arith
    obtain ⟨u, hUC, hUT, hUL, hUP, hUM, hUO, hUW, hUMp, hUSp, hCpi⟩ := hCore
    refine ⟨u, ?_, ?_, hUM, hUW, hUMp, hUSp, hCpi⟩
    · unfold portfolioEquityState
      rw [sumPosPnl_eq_of_legs fun j hj => if hji : j = i then hji ▸ hUP else congrArg Leg.posPnl (hUO j hj hji),
        hCap]
      omega
    · unfold legEquityState
      rw [hCap, hLock, hUP]
      omega
def liqFreshCheck (mkt victim tokProg : AccountView) (pid n curSlot : UInt64) (mode : UInt8) : SolanaM Ptr := do
  let mktArr ← LeanSVM.stackAlloc 8
  LeanSVM.storeU64 mktArr 0 mkt
  let (trailStart, trailCnt) ← if mode == 1 then do
      SolanaM.require (n >= 9) Err.notEnoughAccountKeys
      let lpTmp ← AccountView.nextCursor tokProg
      let loTmp ← AccountView.nextCursor lpTmp
      let tc := if n > 9 then n - 9 else 0
      let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure 0
      pure (ts, tc)
    else do
      let tc := if n > 7 then n - 7 else 0
      let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure 0
      pure (ts, tc)
  let freshCtx ← LeanSVM.stackAlloc 40
  LeanSVM.storeU64 freshCtx 0 pid
  LeanSVM.storeU64 freshCtx 8 mktArr
  LeanSVM.storeU64 freshCtx 16 1
  LeanSVM.storeU64 freshCtx 24 trailStart
  LeanSVM.storeU64 freshCtx 32 trailCnt
  checkAllLegsFreshLoop (AccountView.dataPtr victim) freshCtx curSlot 0 false
  pure freshCtx
def liqFeePrep (mkt : AccountView) (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64)
    (mode side : UInt8) : SolanaM UInt64 := do
  let avail ← checkedAdd64 freeCap legLock
  let eq ← checkedAdd64 avail posPnl
  SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
  SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
  let mark ← Market.get_markPrice (AccountView.dataPtr mkt)
  let closeEff ← sideEffQty (AccountView.dataPtr mkt) side rawClose
  let notional ← mulDiv64Ceil closeEff mark POS_SCALE
  let maxFee ← mulDiv64 notional (← Market.get_liqFeeBps (AccountView.dataPtr mkt)) BPS_DEN
  let fee := if maxFee < avail then maxFee else avail
  if remRaw > 0 then
    let minMm ← Market.get_minMm (AccountView.dataPtr mkt)
    let mmBps ← Market.get_mmBps (AccountView.dataPtr mkt)
    let isLong := side == SIDE_LONG
    let oiSide ← loadU64 (AccountView.dataPtr mkt) (if isLong then Market.oiLongOff else Market.oiShortOff)
    let rawSide ← loadU64 (AccountView.dataPtr mkt) (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
    let remEff ← effQtyCeil remRaw oiSide rawSide
    let remCap ← legCloseCap remRaw oiSide rawSide
    let remMm ← computeMarginWithAdlFloor remEff oiSide rawSide mark mmBps minMm
    let postEq ← checkedAdd64 (avail - fee) posPnl
    SolanaM.require (remCap > 0 && remEff > 0 && avail - fee > 0 && postEq ≥ remMm && remMm ≥ minMm) PErr.invalidParams
  pure fee
end Percolator.Verify.AbstractLiqMode1HeadlineA
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMode1HeadlineA."
