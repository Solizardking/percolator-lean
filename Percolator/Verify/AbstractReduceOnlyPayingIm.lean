import Percolator.Verify.AbstractReduceOnlyBilat

/-! Paying-side `requirePortfolioIm` gates and freed-leg readback. -/

namespace Percolator.Verify.AbstractReduceOnlyPayingIm

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.DoStep LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractCompanionSuite Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractReduceOnlyQuoteSteps Percolator.Verify.AbstractReduceOnlyGuard
open Percolator.Verify.AbstractReduceOnlyEwma Percolator.Verify.AbstractReduceOnlyWriteback
open Percolator.Verify.AbstractReduceOnlyCoreHelpers Percolator.Verify.AbstractReduceOnlySpread
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.AbstractLiqForwardHelpers hiding settledLeg
open Percolator.Verify.AbstractLiqMode1HelpersA Percolator.Verify.AbstractLiqMode1StackFrame
open Percolator.Verify.AbstractLiqMode1ExistsA (foreign_leg hdr_pfl)
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.TypedMultiMarketOutageExit
open Percolator.Verify.AbstractReduceOnlyBilatPrims AbstractReduceOnlyBilat

theorem requirePortfolioIm_full_close_single_exists {d m p : Ptr} (_pf : PFrame d m p)
    {k : UInt64} (_hk : k.toNat < 8) (ctx cur : Ptr) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p k) D M H L)
    (hAll : ∀ j : UInt64, j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT)
    (hIm0 : H.totalIm = 0) (hFit : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    requirePortfolioIm p ctx cur s = .ok () s := by
  have hLoop := checkAllLegsLockedLoop_skip p ctx cur 0 s (fun j _ hj => hAll j hj)
  unfold requirePortfolioIm
  refine bind_step hLoop (bind_step (fieldRun PortfolioHeader.capital c.rh)
    (bind_step (fieldRun PortfolioHeader.totalLockedMm c.rh)
    (bind_step (checkedAdd64_succeeds _ _ s hFit)
    (bind_step (fieldRun PortfolioHeader.totalIm c.rh) (guard ?_)))))
  rw [hIm0]
  simp
structure PayingImGate (d m p : Ptr) (slot : UInt64) (freshCtx curSlot : Ptr) (sAfterSpread : SvmState)
    (H' : PortfolioHeader) (L' : Leg) : Prop where
  otherFlat : ∀ j : UInt64, j.toNat < 8 → j ≠ slot →
    (Leg.read sAfterSpread (legPtrAt p j)).active = 0 ∨
    (Leg.read sAfterSpread (legPtrAt p j)).side = SIDE_FLAT
  fitCap : H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64
  coverOrFull : (L'.side = SIDE_FLAT ∧ H'.totalIm = 0) ∨
    (L'.active ≠ 0 ∧ L'.side ≠ SIDE_FLAT ∧ L'.lastRefreshSlot = curSlot ∧
      L'.bankruptMark = 0 ∧ L'.cachedMm.toNat ≤ L'.lockedMm.toNat ∧
      H'.totalIm.toNat ≤ H'.capital.toNat + H'.totalLockedMm.toNat ∧
      ∃ sup : SuppliedLiveLeg p (legPtrAt p slot) freshCtx curSlot sAfterSpread,
        L'.cachedIm.toNat = newMarginNat L' (Market.read sAfterSpread (AccountView.dataPtr sup.market))
          (Market.read sAfterSpread (AccountView.dataPtr sup.market)).imBps)
theorem requirePortfolioIm_of_payingGate {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    (freshCtx curSlot : Ptr) {s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s s d m p (legPtrAt p slot) D M H L)
    (room : MathSpecs.StackRoom s 40) (hNz : freshCtx ≠ 0)
    (hGate : PayingImGate d m p slot freshCtx curSlot s H L) :
    ∃ t, requirePortfolioIm p freshCtx curSlot s = .ok () t ∧
      StackStep s t 40 ∧ MemStackOr s t (fun _ => False) := by
  rcases hGate.coverOrFull with ⟨hFlat, hIm0⟩ | ⟨hAct, hOpen, hStamp, hBk, hLock, hCover, sup, hImEq⟩
  · have hAll : ∀ j : UInt64, j.toNat < 8 →
        (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT := by
      intro j hj
      by_cases e : j = slot
      · subst e
        exact Or.inr (c.rl ▸ hFlat)
      · exact hGate.otherFlat j hj e
    exact ⟨s, requirePortfolioIm_full_close_single_exists pf hi freshCtx curSlot c hAll hIm0 hGate.fitCap,
      StackStep.refl s 40, MemStackOr.refl s _⟩
  · obtain ⟨u, verify, step⟩ := verifyLegMktFresh_locked_exists sup room (by
      rw [c.rl]
      exact hImEq)
    have f := pf.leg hi
    have cu := c.stackOnly f step.2.1
    have same (j : UInt64) (hj : j.toNat < 8) : Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
      by_cases e : j = slot
      · subst e
        exact cu.rl.trans c.rl.symm
      · exact (Ctx.other_leg pf hi hj (Ne.symm e) cu).trans (Ctx.other_leg pf hi hj (Ne.symm e) c).symm
    have hLoop := checkAllLegsLockedLoop_single p freshCtx curSlot slot 0 hi s u (Nat.zero_le _) hNz
      (fun j _ hj ne => hGate.otherFlat j hj ne) same (c.rl ▸ hAct) (c.rl ▸ hOpen) (c.rl ▸ hStamp)
      (c.rl ▸ hBk) (c.rl ▸ hLock) verify
    refine ⟨u, ?_, step.1, step.2.1⟩
    unfold requirePortfolioIm
    refine bind_step hLoop (bind_step (fieldRun PortfolioHeader.capital cu.rh)
      (bind_step (fieldRun PortfolioHeader.totalLockedMm cu.rh)
      (bind_step (checkedAdd64_succeeds _ _ u hGate.fitCap)
      (bind_step (fieldRun PortfolioHeader.totalIm cu.rh) (guard ?_)))))
    simpa [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt hGate.fitCap] using hCover
theorem findLegLoop_stackOnly {d m p : Ptr} (pf : PFrame d m p) (mid idx : UInt64)
    {s t : SvmState} (hm : MemStackOr s t (fun _ => False)) {r : UInt64}
    (h : findLegLoop p mid idx s = .ok r s) :
    findLegLoop p mid idx t = .ok r t :=
  findLegLoop_of_mem_agree pf mid idx (fun _ hx =>
    hm _ (fun hF => hF.elim (fun hlt => absurd (Nat.le_trans pf.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) h
theorem reducedMkt_fields (M : Market) (LL LS : Leg) (qty : UInt64) :
    (reducedMkt M LL LS qty).markPrice = M.markPrice ∧
    (reducedMkt M LL LS qty).imBps = M.imBps ∧
    (reducedMkt M LL LS qty).mmBps = M.mmBps ∧
    (reducedMkt M LL LS qty).lastOracleSlot = M.lastOracleSlot := by
  have p1 := debitedMkt_preserves (baseRedMkt M qty) LL qty
  have p2 := debitedMkt_preserves (debitedMkt (baseRedMkt M qty) LL qty) LS qty
  exact ⟨p2.2.2.2.1.trans p1.2.2.2.1, p2.2.1.trans p1.2.1, p2.1.trans p1.1, p2.2.2.2.2.1.trans p1.2.2.2.2.1⟩
theorem offMark_payingImStep {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {s5 : SvmState} {D : Dex} {M M_after : Market} {H : PortfolioHeader} {L : Leg}
    {qty execPrice freshCtx curSlot : UInt64}
    (c5 : Ctx s5 s5 d m p (legPtrAt p slot) D M_after
      { reducedHdr (settledHdr H L M) (settledLeg H L M curSlot) M_after qty with
        capital := (reducedHdr (settledHdr H L M) (settledLeg H L M curSlot) M_after qty).capital -
          UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
      (reducedLeg (settledHdr H L M) (settledLeg H L M curSlot) M_after qty curSlot))
    (room5 : MathSpecs.StackRoom s5 40) (hNz : freshCtx ≠ 0) (hAct : L.active ≠ 0) (hOpen : L.side ≠ SIDE_FLAT)
    (hle : qty ≤ L.rawBasis) (hSprBound : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64)
    (hPay : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr H L M) (settledLeg H L M curSlot) M_after qty).capital.toNat)
    (hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slot →
      (Leg.read s5 (legPtrAt p j)).active = 0 ∨ (Leg.read s5 (legPtrAt p j)).side = SIDE_FLAT)
    (hSingleIm : L.rawBasis = qty → H.totalIm ≤ L.cachedIm)
    (hFitFull : L.rawBasis = qty →
      let H' := reducedHdr (settledHdr H L M) (settledLeg H L M curSlot) M_after qty
      (H'.capital.toNat - execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) + H'.totalLockedMm.toNat < 2 ^ 64)
    (hPartial : qty < L.rawBasis →
      let H' := { reducedHdr (settledHdr H L M) (settledLeg H L M curSlot) M_after qty with
        capital := (reducedHdr (settledHdr H L M) (settledLeg H L M curSlot) M_after qty).capital -
          UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
      let L' := reducedLeg (settledHdr H L M) (settledLeg H L M curSlot) M_after qty curSlot
      L'.cachedMm.toNat ≤ L'.lockedMm.toNat ∧
      H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64 ∧
      H'.totalIm.toNat ≤ H'.capital.toNat + H'.totalLockedMm.toNat ∧
      (PortfolioHeader.read s5 p = H' → Leg.read s5 (legPtrAt p slot) = L' → Market.read s5 m = M_after →
        ∃ sup : SuppliedLiveLeg p (legPtrAt p slot) freshCtx curSlot s5,
          L'.cachedIm.toNat = newMarginNat L' (Market.read s5 (AccountView.dataPtr sup.market))
            (Market.read s5 (AccountView.dataPtr sup.market)).imBps)) :
    ∃ s6, requirePortfolioIm p freshCtx curSlot s5 = .ok () s6 ∧ MemStackOr s5 s6 (fun _ => False) := by
  let spr := UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat)
  let H' := reducedHdr (settledHdr H L M) (settledLeg H L M curSlot) M_after qty
  let L' := reducedLeg (settledHdr H L M) (settledLeg H L M curSlot) M_after qty curSlot
  have hPartOf (hNe : qty ≠ L.rawBasis) : qty < L.rawBasis := UInt64.lt_iff_toNat_lt.mpr (by
    have := UInt64.le_iff_toNat_le.mp hle
    have : qty.toNat ≠ L.rawBasis.toNat := fun e => hNe (UInt64.toNat_inj.mp e)
    omega)
  have hGate : PayingImGate d m p slot freshCtx curSlot s5 { H' with capital := H'.capital - spr } L' := by
    refine ⟨hOther, ?_, ?_⟩
    · by_cases hFull : qty = L.rawBasis
      · have hSprNat : spr.toNat = execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat :=
          UInt64.toNat_ofNat_of_lt hSprBound
        have hSub : (H'.capital - spr).toNat =
            H'.capital.toNat - execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat := by
          rw [MathAuto.toNat_sub_eq (hSprNat ▸ hPay), hSprNat]
        dsimp only
        rw [hSub]
        exact hFitFull hFull.symm
      · exact (hPartial (hPartOf hFull)).2.1
    · by_cases hFull : qty = L.rawBasis
      · left
        have hEq : L.rawBasis = qty := hFull.symm
        refine ⟨by simp [L', reducedLeg, debitedLeg, settledLeg, hEq], ?_⟩
        have hImLe := hSingleIm hEq
        have hImSettled : (settledHdr H L M).totalIm = (settledLeg H L M curSlot).cachedIm := by
          unfold settledHdr settledLeg
          have hSub0 : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) = 0 := by
            split
            · exact UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr (by
                rw [MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp ‹_›)]
                have := UInt64.le_iff_toNat_le.mp hImLe
                omega)) UInt64.zero_le
            · rfl
          simp [hSub0]
        have hNm0 : newMarginNat (debitedLeg (settledLeg H L M curSlot) qty) M_after M_after.imBps = 0 := by
          simp [debitedLeg, settledLeg, hEq, newMarginNat, effNat, marginAdlFloorNat, SIDE_FLAT]
        simp [H', reducedHdr, hImSettled, hNm0]
      · right
        have hNe : L.rawBasis ≠ qty := fun e => hFull e.symm
        have hPG := hPartial (hPartOf hFull)
        refine ⟨by simpa [L', reducedLeg, debitedLeg, settledLeg, ite_eq_right hNe] using hAct,
          by simpa [L', reducedLeg, debitedLeg, settledLeg, ite_eq_right hNe] using hOpen,
          rfl, rfl, hPG.1, hPG.2.2.1, hPG.2.2.2 c5.rh c5.rl c5.rm⟩
  obtain ⟨s6, hReqIm, -, hM6⟩ := requirePortfolioIm_of_payingGate pf hi freshCtx curSlot c5 room5 hNz hGate
  exact ⟨s6, hReqIm, hM6⟩
theorem freeLeg_post_read {p : Ptr} {slot : UInt64} {sPre sPost : SvmState}
    {M M_after : Market} {H : PortfolioHeader} {L : Leg} {qty curSlot : UInt64}
    (hPre : Leg.read sPre (legPtrAt p slot) =
      reducedLeg (settledHdr H L M) (settledLeg H L M curSlot) M_after qty curSlot)
    (hZero : (Leg.read sPre (legPtrAt p slot)).active ≠ 0 ∧
      (Leg.read sPre (legPtrAt p slot)).side = SIDE_FLAT ∧
      (Leg.read sPre (legPtrAt p slot)).rawBasis = 0 ∧
      (Leg.read sPre (legPtrAt p slot)).posPnl = 0 ∧
      (Leg.read sPre (legPtrAt p slot)).lockedMm = 0 →
      Leg.read sPost (legPtrAt p slot) = zeroLeg)
    (hKeep : (¬ ((Leg.read sPre (legPtrAt p slot)).active ≠ 0 ∧
        (Leg.read sPre (legPtrAt p slot)).side = SIDE_FLAT ∧
        (Leg.read sPre (legPtrAt p slot)).rawBasis = 0 ∧
        (Leg.read sPre (legPtrAt p slot)).posPnl = 0 ∧
        (Leg.read sPre (legPtrAt p slot)).lockedMm = 0)) → sPost = sPre)
    (hAct : L.active ≠ 0) (hPnl : L.posPnl = 0) (hle : qty ≤ L.rawBasis) :
    (qty = L.rawBasis → Leg.read sPost (legPtrAt p slot) = zeroLeg) ∧
    (qty < L.rawBasis → (Leg.read sPost (legPtrAt p slot)).rawBasis = L.rawBasis - qty) := by
  have hLock0 (oldLock cap tot : UInt64) : (lockRebal oldLock 0 cap tot).1 = 0 := by
    unfold lockRebal
    by_cases hPos : oldLock > 0
    · simp [hPos]
    · have hZero' : oldLock = 0 := UInt64.toNat_inj.mp (by
        have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hPos)
        have hz : (0 : UInt64).toNat = 0 := rfl
        omega)
      simp [hZero']
  constructor
  · intro hEq
    refine hZero ⟨by simp [hPre, reducedLeg, debitedLeg, settledLeg, hEq.symm, hAct],
      by simp [hPre, reducedLeg, debitedLeg, settledLeg, hEq.symm],
      by simp [hPre, reducedLeg, debitedLeg, settledLeg, hEq.symm],
      by simp [hPre, reducedLeg, debitedLeg, settledLeg, hEq.symm, hPnl], ?_⟩
    have hNm0 : UInt64.ofNat (newMarginNat (debitedLeg (settledLeg H L M curSlot) qty)
        M_after M_after.mmBps) = 0 := by
      simp [debitedLeg, settledLeg, hEq.symm, newMarginNat, effNat, marginAdlFloorNat, SIDE_FLAT]
    simp [hPre, reducedLeg, hNm0, hLock0]
  · intro hLt
    have hNe : L.rawBasis ≠ qty := fun e =>
      Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp hLt) (congrArg UInt64.toNat e.symm)
    have hs : sPost = sPre := hKeep fun h => by
      have hrb : (Leg.read sPre (legPtrAt p slot)).rawBasis = L.rawBasis - qty := by
        simp [hPre, reducedLeg, debitedLeg, settledLeg, ite_eq_right hNe]
      rw [h.2.2.1] at hrb
      have : 0 < (L.rawBasis - qty).toNat := by
        rw [MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp hle)]
        have := UInt64.lt_iff_toNat_lt.mp hLt
        omega
      rw [← hrb] at this
      simp at this
    rw [hs, hPre]
    simp [reducedLeg, debitedLeg, settledLeg, ite_eq_right hNe]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyPayingIm."

end Percolator.Verify.AbstractReduceOnlyPayingIm
