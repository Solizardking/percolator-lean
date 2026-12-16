import Percolator.Verify.TypedOpenSettleEquity

namespace Percolator.Verify.AbstractOpenStepSettleMm
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenEquityKernels
open Percolator.Verify.TypedOpenSettleHelpers

private theorem newMarginNat_congr {L1 L2 : Leg} {M1 M2 : Market}
    (hs : L1.side = L2.side) (hr : L1.rawBasis = L2.rawBasis)
    (hm : MktTradeFieldsEq M1 M2) (hmb : M1.mmBps = M2.mmBps) (hmin : M1.minMm = M2.minMm) :
    newMarginNat L1 M1 M1.mmBps = newMarginNat L2 M2 M2.mmBps := by
  have heff : effNat L1 M1 = effNat L2 M2 := by
    unfold effNat
    rw [hs, hr, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1]
  unfold newMarginNat
  rw [hs, hr, heff, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.2.2.2.2, hmb, hmin]

private theorem tailK_cachedMm {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur pp r0 r : UInt64} {s t : SvmState} (room : StackRoom s 48)
    (h : tailK d m p i cur pp r0 s = .ok r t) :
    r = r0 ∧
    (Leg.read t (legPtrAt p i)).cachedMm.toNat = newMarginNat (Leg.read t (legPtrAt p i)) (Market.read t m)
      (Market.read t m).mmBps := by
  unfold tailK at h
  obtain ⟨ret, s1, hWin, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hRwStep⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i false
  obtain ⟨_, s2, hSet, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hSync, hPure⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hr, rfl⟩ := (pure_ok_iff ..).mp hPure
  obtain ⟨newMm, _, hMmNat, _, cSync, _⟩ := syncLegMargins_spec pf hi cur s2 t rfl rfl rfl rfl
    (StackRoom.of_sp_eq ((hRwStep pp s s1 ret (room.mono (by omega)) hWin).room_after room) (storeU64_sp hSet)) hSync
  refine ⟨hr, ?_⟩
  rw [cSync.rl, cSync.rm]
  exact hMmNat

private theorem finK_cachedMm {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur kS pp r0 r : UInt64} {s t : SvmState} (room : StackRoom s 48)
    (h : finK d m p i cur kS pp r0 s = .ok r t) :
    r = r0 ∧
    (Leg.read t (legPtrAt p i)).cachedMm.toNat = newMarginNat (Leg.read t (legPtrAt p i)) (Market.read t m)
      (Market.read t m).mmBps := by
  unfold finK at h
  obtain ⟨_, s1, hEk, hTail⟩ := (bind_ok_iff ..).mp h
  exact tailK_cachedMm pf hi (StackRoom.of_sp_eq room (storeU64_sp hEk)) hTail

theorem settleAndRefreshLeg_cachedMm {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur : UInt64} {ab : Bool} {rr : UInt64} {s t : SvmState} (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok rr t) :
    (Leg.read t (legPtrAt p i)).cachedMm.toNat = newMarginNat (Leg.read s (legPtrAt p i)) (Market.read s m)
      (Market.read s m).mmBps ∧
    (Market.read t m).liqFeeBps = (Market.read s m).liqFeeBps ∧
    rr.toNat ≤ markLossNat (Market.read s m) (Leg.read s (legPtrAt p i)) := by
  have hFrozen : (Market.read t m).mmBps = (Market.read s m).mmBps ∧
      (Market.read t m).minMm = (Market.read s m).minMm ∧
      (Market.read t m).liqFeeBps = (Market.read s m).liqFeeBps := by
    obtain ⟨hLoss, hWin⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _, _, _, _, _, _, mkt⟩, _⟩ :=
      settleAndRefreshLeg_core pf hi cur ab s t rr rfl rfl rfl rfl room hLoss hWin h
    have hk := mkt.keys
    simp only [settlementKeys, Prod.mk.injEq] at hk
    have hfr := hk.2.2.2.2.2.2.2.2
    rw [ctx.rm]
    exact ⟨congrArg (fun z => z.2.mmBps) hfr, congrArg (fun z => z.2.minMm) hfr,
      congrArg (fun z => z.2.liqFeeBps) hfr⟩
  obtain ⟨hEqRule, _, _, _, hMkt, hSide, hRaw, _⟩ := TypedOpenSettleEquity.settleAndRefreshLeg_equity pf hi room h
  suffices hw : rr.toNat ≤ markLossNat (Market.read s m) (Leg.read s (legPtrAt p i)) ∧
      (Leg.read t (legPtrAt p i)).cachedMm.toNat = newMarginNat (Leg.read t (legPtrAt p i)) (Market.read t m)
        (Market.read t m).mmBps from
    ⟨hw.2.trans (newMarginNat_congr hSide hRaw hMkt hFrozen.1 hFrozen.2.1), hFrozen.2.2, hw.1⟩
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by decide
  unfold settleAndRefreshLeg at h
  ctx_peel h
  by_cases hOpen : ((Leg.read s (legPtrAt p i)).side != SIDE_FLAT &&
      decide ((Leg.read s (legPtrAt p i)).rawBasis > 0)) = true
  · simp only [hOpen, ↓reduceIte] at h
    ctx_peel h
    have hKsEq : s.readU64 (m + if ((Leg.read s (legPtrAt p i)).side == SIDE_LONG) = true
        then Market.kLongOff else Market.kShortOff) =
        if (Leg.read s (legPtrAt p i)).side = SIDE_LONG then (Market.read s m).kLong else (Market.read s m).kShort := by
      by_cases hl : (Leg.read s (legPtrAt p i)).side = SIDE_LONG
      · simp only [hl, beq_self_eq_true, ↓reduceIte]
        rfl
      · simp only [hl, beq_iff_eq, ↓reduceIte]
        rfl
    generalize hks : s.readU64 (m + if ((Leg.read s (legPtrAt p i)).side == SIDE_LONG) = true
      then Market.kLongOff else Market.kShortOff) = kS at h
    rw [hks] at hKsEq
    by_cases hGain : kS > (Leg.read s (legPtrAt p i)).entryK
    · simp only [hGain, ↓reduceIte] at h
      bdn rg sA hk1
      obtain ⟨_, stepA⟩ := mulDiv64Sat_spec hdPos (room.mono (by omega)) hk1
      bdn pn sB hk2
      obtain ⟨_, stB, _, _⟩ := creditSatGain_spec f _ _ _ _ _ rfl rfl rfl rfl hk2
      obtain ⟨rfl, hMm⟩ := finK_cachedMm pf hi
        (StackStep.room_after (need := 48) (room.mono (by omega)) (StackStep.of_sp stepA.1 stB)) h
      exact ⟨Nat.zero_le _, hMm⟩
    · simp only [hGain, ↓reduceIte] at h
      by_cases hLoss : (Leg.read s (legPtrAt p i)).entryK > kS
      · simp only [hLoss, ↓reduceIte] at h
        have hSfLe : rr.toNat ≤ markLossNat (Market.read s m) (Leg.read s (legPtrAt p i)) := by
          unfold MarkSettleEquityRule at hEqRule
          unfold markLossNat
          dsimp only at hEqRule ⊢
          have hL : (if (Leg.read s (legPtrAt p i)).side = SIDE_LONG then (Market.read s m).kLong
              else (Market.read s m).kShort) < (Leg.read s (legPtrAt p i)).entryK := hKsEq ▸ hLoss
          have hNf : ¬ ((Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∨ (Leg.read s (legPtrAt p i)).rawBasis = 0) := by
            rintro (hx | hx)
            all_goals simp [hx] at hOpen
          rw [ite_eq_right fun b => b.elim (hNf ∘ Or.inl) fun b => b.elim (hNf ∘ Or.inr) (· hL)]
          rw [ite_eq_right hNf, ite_eq_right (UInt64.lt_asymm hL), ite_eq_left hL] at hEqRule
          exact hEqRule.1
        bdn loss sA hk1
        obtain ⟨_, stepA⟩ := mulDiv64CeilSat_spec hdPos (room.mono (by omega)) hk1
        bdn x sB hFw
        obtain ⟨hSfSp, _⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab
        have hRoomB : StackRoom sB 48 := StackRoom.of_sp_eq (stepA.1.room_after room) (hSfSp _ _ _ _ _ hFw)
        by_cases hPos : x.snd > 0
        · simp only [hPos, ↓reduceIte] at h
          unfold Market.get_status Market.get_buffer at h
          replace h := SvmPeel.bind_loadU8_ok h
          replace h := SvmPeel.bind_loadU64_ok h
          split at h
          · obtain ⟨_, sC, hSt, hFin⟩ := (bind_ok_iff ..).mp h
            exact ⟨hSfLe, (finK_cachedMm pf hi (StackRoom.of_sp_eq hRoomB (storeU8_sp hSt)) hFin).2⟩
          · exact ⟨hSfLe, (finK_cachedMm pf hi hRoomB h).2⟩
        · simp only [hPos, ↓reduceIte] at h
          exact ⟨hSfLe, (finK_cachedMm pf hi hRoomB h).2⟩
      · simp only [hLoss, ↓reduceIte] at h
        obtain ⟨rfl, hMm⟩ := finK_cachedMm pf hi (room.mono (by omega)) h
        exact ⟨Nat.zero_le _, hMm⟩
  · simp only [hOpen, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, hMm⟩ := tailK_cachedMm pf hi (room.mono (by omega)) h
    exact ⟨Nat.zero_le _, hMm⟩

end Percolator.Verify.AbstractOpenStepSettleMm

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepSettleMm."
