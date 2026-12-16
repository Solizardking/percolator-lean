import Percolator.Verify.AbstractReduceOnlyCoreHelpers

/-! Off-mark spread transfer (`execSpreadNat`, `applyExecSpread_exists`). -/

namespace Percolator.Verify.AbstractReduceOnlySpread

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.AbstractWindDownTrace Percolator.Verify.AbstractLiqMode1HelpersA
open Percolator.Verify.AbstractLiqMode1HelpersB Percolator.Verify.AbstractLiqMode1StackFrame
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractReduceOnlyGuard AbstractReduceOnlyCoreHelpers
open Percolator.Verify.AbstractLiqMode1ExistsA (foreign_leg hdr_pfl)

def execSpreadNat (qty execPrice markPrice : Nat) : Nat :=
  if execPrice = 0 ∨ execPrice = markPrice then 0 else ceilMulDiv qty (absDiffNat execPrice markPrice) POS_SCALE.toNat
private theorem applyExecSpread_transfer {d m pP pR : Ptr} (qf : QuadFrame d m pP pR)
    {slotP slotR : UInt64} (hiP : slotP.toNat < 8) (hiR : slotR.toNat < 8) (sprVal : UInt64) {s sS : SvmState}
    {D : Dex} {M : Market} {HP HR : PortfolioHeader} {LP LR : Leg} (cP : Ctx s s d m pP (legPtrAt pP slotP) D M HP LP)
    (cR : Ctx s s d m pR (legPtrAt pR slotR) D M HR LR) (hCumMem : MemStackOr s sS (fun _ => False))
    (hStepTot : StackStep s sS 16) (hPay : sprVal.toNat ≤ HP.capital.toNat)
    (hRecv : HR.capital.toNat + sprVal.toNat < 2 ^ 64) :
    ∃ s2, (do
        let capP ← PortfolioHeader.get_capital pP
        SolanaM.require (capP >= sprVal) PErr.insufficientFunds
        PortfolioHeader.set_capital pP (capP - sprVal)
        let _ ← PortfolioHeader.add_capital pR sprVal : SolanaM Unit) sS = .ok () s2 ∧
      StackStep s s2 16 ∧ MemStackOr s s2 (QuadWall d m pP pR) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read s2 (legPtrAt pP j) = Leg.read s (legPtrAt pP j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read s2 (legPtrAt pR j) = Leg.read s (legPtrAt pR j)) ∧
      Ctx s2 s2 d m pP (legPtrAt pP slotP) D M { HP with capital := HP.capital - sprVal } LP ∧
      Ctx s2 s2 d m pR (legPtrAt pR slotR) D M { HR with capital := HR.capital + sprVal } LR := by
  have fP := qf.pfL.leg hiP
  have fR := qf.pfS.leg hiR
  have cSP := cP.stackOnly fP hCumMem
  have cSR := cR.stackOnly fR hCumMem
  obtain ⟨s1, hs1, sp1, c1P⟩ := ctx_set_PortfolioHeader_capital fP
    (⟨cSP.rd, cSP.rm, cSP.rh, cSP.rl, MemStackOr.refl _ _⟩ : Ctx sS sS ..) (HP.capital - sprVal)
  have c1R := quad_transport_other_pfl qf hiR hiP c1P (⟨cSR.rd, cSR.rm, cSR.rh, cSR.rl, MemStackOr.refl _ _⟩ : Ctx ..)
  obtain ⟨_, s2, hs2, sp2, c2R⟩ := ctx_add_PortfolioHeader_capital fR c1R sprVal hRecv
  have hW01 := (MemStackOr.weaken (fun _ h => h.elim) hCumMem).trans_same (op17_wall_of_ctx fP c1P)
  have hW12 := op17_wall_of_ctx fR c2R
  have c2P := quad_transport_other_pfl qf.swap hiP hiR c2R
    (⟨c1P.rd, c1P.rm, c1P.rh, c1P.rl, MemStackOr.refl _ _⟩ : Ctx ..)
  refine ⟨s2, bind_step (fieldRun PortfolioHeader.capital cSP.rh) (bind_step (guard (decide_eq_true
      (UInt64.le_iff_toNat_le.mpr hPay))) (bind_step hs1 (bind_step hs2 rfl))),
    ⟨(sp2.trans sp1) ▸ hStepTot.1, (sp2.trans sp1) ▸ hStepTot.2⟩,
    (MemStackOr.weaken (fun _ hx => wall_of_triL (hx.elim Or.inl (fun h' => h'.elim (Or.inr ∘ Or.inl)
      (fun h'' => Or.inr (Or.inr (h''.elim hdr_pfl (legPtrAt_inSpan_pfl qf.pfL hiP))))))) hW01).trans_same
      (MemStackOr.weaken (fun _ hx => wall_of_triS (hx.elim Or.inl (fun h' => h'.elim (Or.inr ∘ Or.inl)
        (fun h'' => Or.inr (Or.inr (h''.elim hdr_pfl (legPtrAt_inSpan_pfl qf.pfS hiR))))))) hW12),
    fun j hj => dite (j = slotP) (fun e => e ▸ (c2P.rl.trans cP.rl.symm)) fun e =>
      (foreign_leg qf.swap hiR hj hW12).trans ((Ctx.other_leg qf.pfL hiP hj (Ne.symm e) c1P).trans
        (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hCumMem fun _ _ h => h)),
    fun j hj => dite (j = slotR) (fun e => e ▸ (c2R.rl.trans cR.rl.symm)) fun e =>
      (Ctx.other_leg qf.pfS hiR hj (Ne.symm e) c2R).trans (foreign_leg qf hiP hj hW01),
    c2P, ⟨c2R.rd, c2R.rm, c2R.rh, c2R.rl, MemStackOr.refl _ _⟩⟩
theorem applyExecSpread_exists {d m pA pB : Ptr} (qf : QuadFrame d m pA pB) {slotA slotB : UInt64}
    (hiA : slotA.toNat < 8) (hiB : slotB.toNat < 8) (qty execPrice : UInt64) (clamp : Bool) {s0 s : SvmState}
    {D : Dex} {M : Market} {HA HB : PortfolioHeader} {LA LB : Leg} (cA : Ctx s0 s d m pA (legPtrAt pA slotA) D M HA LA)
    (cB : Ctx s0 s d m pB (legPtrAt pB slotB) D M HB LB) (room : MathSpecs.StackRoom s 16)
    (hClamp : clamp = true → execPrice ≠ 0 → execPrice ≠ M.markPrice → M.mmBps ≤ M.imBps ∧
      floorMulDiv M.markPrice.toNat (M.imBps - M.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
      absDiffNat execPrice.toNat M.markPrice.toNat ≤ coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat)
    (hSprBound : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64)
    (hPayA : execPrice ≠ 0 → execPrice > M.markPrice →
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤ HA.capital.toNat)
    (hRecvB : execPrice ≠ 0 → execPrice > M.markPrice →
      HB.capital.toNat + execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64)
    (hPayB : execPrice ≠ 0 → execPrice < M.markPrice →
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤ HB.capital.toNat)
    (hRecvA : execPrice ≠ 0 → execPrice < M.markPrice →
      HA.capital.toNat + execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64) :
    let sprW := UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat)
    let HA' := if execPrice = 0 ∨ execPrice = M.markPrice then HA else if execPrice > M.markPrice then
      { HA with capital := HA.capital - sprW } else { HA with capital := HA.capital + sprW }
    let HB' := if execPrice = 0 ∨ execPrice = M.markPrice then HB else if execPrice > M.markPrice then
      { HB with capital := HB.capital + sprW } else { HB with capital := HB.capital - sprW }
    ∃ t, applyExecSpread m pA pB qty execPrice clamp s = .ok () t ∧ StackStep s t 16 ∧
      MemStackOr s t (QuadWall d m pA pB) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pA j) = Leg.read s (legPtrAt pA j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pB j) = Leg.read s (legPtrAt pB j)) ∧
      Ctx t t d m pA (legPtrAt pA slotA) D M HA' LA ∧ Ctx t t d m pB (legPtrAt pB slotB) D M HB' LB := by
  have cA0 : Ctx s s d m pA (legPtrAt pA slotA) D M HA LA := ⟨cA.rd, cA.rm, cA.rh, cA.rl, MemStackOr.refl _ _⟩
  have cB0 : Ctx s s d m pB (legPtrAt pB slotB) D M HB LB := ⟨cB.rd, cB.rm, cB.rh, cB.rl, MemStackOr.refl _ _⟩
  by_cases h0 : execPrice = 0
  · exact ⟨s, by simp [applyExecSpread, h0], StackStep.refl s 16, MemStackOr.refl s _, fun _ _ => rfl,
      fun _ _ => rfl, by simpa [h0] using cA0, by simpa [h0] using cB0⟩
  by_cases hm : execPrice = M.markPrice
  · exact ⟨s, (congrFun (ite_eq_right (by simp [h0])) s).trans (bind_step (fieldRun Market.markPrice cA.rm)
      (by simp [beq_iff_eq.mpr hm])), StackStep.refl s 16, MemStackOr.refl s _, fun _ _ => rfl,
      fun _ _ => rfl, by simpa [hm] using cA0, by simpa [hm] using cB0⟩
  have hDiffNat : (if execPrice > M.markPrice then execPrice - M.markPrice else M.markPrice - execPrice).toNat =
      absDiffNat execPrice.toNat M.markPrice.toNat := by
    unfold absDiffNat
    by_cases hgt : execPrice > M.markPrice
    · simpa only [hgt, UInt64.lt_iff_toNat_lt.mp hgt, ↓reduceIte] using
        MathAuto.toNat_sub_eq (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hgt))
    · simpa only [hgt, show ¬ (execPrice.toNat > M.markPrice.toNat) from fun h => hgt (UInt64.lt_iff_toNat_lt.mpr h),
        ↓reduceIte] using MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hgt))
  obtain ⟨sC, hCst, hCmem, hCbind⟩ : ∃ sC, StackStep s sC 8 ∧ MemStackOr s sC (fun _ => False) ∧
      ∀ (K : SolanaM Unit) {t : SvmState}, K sC = .ok () t → (do
        if clamp = true then do
          let imBps ← Market.get_imBps m
          let mmBps ← Market.get_mmBps m
          let maxSlip ← LeanSVM.Math.mulDiv64 M.markPrice (imBps - mmBps) BPS_DEN
          SolanaM.require (decide ((if execPrice > M.markPrice then execPrice - M.markPrice
            else M.markPrice - execPrice) ≤ maxSlip)) PErr.execPriceClamp
        K) s = .ok () t := by
    by_cases hc : clamp = true
    · obtain ⟨hImMm, hSlipBnd, hDiffLe⟩ := hClamp hc h0 hm
      have hSub : (M.imBps - M.mmBps).toNat = M.imBps.toNat - M.mmBps.toNat := UInt64.toNat_sub_of_le _ _ hImMm
      obtain ⟨maxSlip, sC, hMul, hVal, _, hSt, hFr, _⟩ := mulDiv64_succeeds_full M.markPrice
        (M.imBps - M.mmBps) BPS_DEN s (by decide) (hSub ▸ hSlipBnd) (room.mono (by omega))
      exact ⟨sC, hSt, fun x hx => hFr x (fun h => hx (Or.inl h)), fun K t hK => by
        simpa only [hc, ↓reduceIte] using bind_step (fieldRun Market.imBps cA.rm)
          (bind_step (fieldRun Market.mmBps cA.rm) (bind_step hMul (bind_step (guard (by
            rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, hDiffNat, hVal, hSub]
            exact hDiffLe)) hK)))⟩
    · exact ⟨s, StackStep.refl s 8, MemStackOr.refl s _, fun K t hK => by simpa [hc] using hK⟩
  have hSprEq : ceilMulDiv qty.toNat (if execPrice > M.markPrice then execPrice - M.markPrice
      else M.markPrice - execPrice).toNat POS_SCALE.toNat =
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat := by
    simp only [execSpreadNat, show execPrice.toNat ≠ 0 from fun e => h0 (UInt64.toNat_inj.mp e),
      show execPrice.toNat ≠ M.markPrice.toNat from fun e => hm (UInt64.toNat_inj.mp e), or_self, ↓reduceIte, hDiffNat]
  obtain ⟨sprVal, sS, hSprRun, hSprVal, _, hSst, hSfr, _⟩ := mulDiv64Ceil_succeeds_full qty
    (if execPrice > M.markPrice then execPrice - M.markPrice else M.markPrice - execPrice) POS_SCALE sC (by decide)
    (by
      change ceilMulDiv .. < 2 ^ 64
      rwa [hSprEq]) (hCst.room_after (room.mono (by omega)))
  have hCumMem : MemStackOr s sS (fun _ => False) := hCmem.trans_same fun x hx => hSfr x (fun h => hx (Or.inl h))
  have hSpWord : sprVal = UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) :=
    UInt64.toNat_inj.mp ((hSprVal.trans hSprEq).trans (Nat.mod_eq_of_lt hSprBound).symm)
  have hStepTot : StackStep s sS 16 := ⟨Nat.le_trans (Nat.sub_le_sub_left (by omega) _) (hCst.trans hSst).1,
    (hCst.trans hSst).2⟩
  have hWrap {t : SvmState} (hTx : (if sprVal > 0 then if execPrice > M.markPrice then do
        let capP ← PortfolioHeader.get_capital pA
        SolanaM.require (capP >= sprVal) PErr.insufficientFunds
        PortfolioHeader.set_capital pA (capP - sprVal)
        let _ ← PortfolioHeader.add_capital pB sprVal
      else do
        let capP ← PortfolioHeader.get_capital pB
        SolanaM.require (capP >= sprVal) PErr.insufficientFunds
        PortfolioHeader.set_capital pB (capP - sprVal)
        let _ ← PortfolioHeader.add_capital pA sprVal
      else pure ()) sS = .ok () t) : applyExecSpread m pA pB qty execPrice clamp s = .ok () t :=
    (congrFun (ite_eq_right (by simp [h0])) s).trans (bind_step (fieldRun Market.markPrice cA.rm)
      ((congrFun (ite_eq_right (by simp [hm])) s).trans (hCbind _ (bind_step hSprRun hTx))))
  have hSpNat : sprVal.toNat = execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat :=
    hSprVal.trans hSprEq
  by_cases hPosSp : sprVal > 0
  · by_cases hGt : execPrice > M.markPrice
    · obtain ⟨s2, hTx, hStep2, hWall, hLA2, hLB2, c2A, c2B⟩ := applyExecSpread_transfer qf hiA hiB sprVal cA0 cB0
        hCumMem hStepTot (hSpNat ▸ hPayA h0 hGt) (hSpNat ▸ hRecvB h0 hGt)
      refine ⟨s2, hWrap (by simpa only [hPosSp, hGt, ↓reduceIte] using hTx), hStep2, hWall, hLA2, hLB2,
        by simpa only [h0, hm, or_self, ↓reduceIte, hGt, ← hSpWord] using c2A,
        by simpa only [h0, hm, or_self, ↓reduceIte, hGt, ← hSpWord] using c2B⟩
    · have hLt : execPrice < M.markPrice := UInt64.lt_iff_toNat_lt.mpr
        (Nat.lt_of_le_of_ne (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hGt)) fun e => hm (UInt64.toNat_inj.mp e))
      obtain ⟨s2, hTx, hStep2, hWall, hLB2, hLA2, c2B, c2A⟩ := applyExecSpread_transfer qf.swap hiB hiA sprVal cB0 cA0
        hCumMem hStepTot (hSpNat ▸ hPayB h0 hLt) (hSpNat ▸ hRecvA h0 hLt)
      refine ⟨s2, hWrap (by simpa only [hPosSp, hGt, ↓reduceIte] using hTx), hStep2,
        MemStackOr.weaken (fun _ => wall_swap) hWall, hLA2, hLB2,
        by simpa only [h0, hm, or_self, ↓reduceIte, hGt, ← hSpWord] using c2A,
        by simpa only [h0, hm, or_self, ↓reduceIte, hGt, ← hSpWord] using c2B⟩
  · have hsp0 : sprVal = 0 := UInt64.toNat_inj.mp (Nat.le_zero.mp (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hPosSp)))
    have cSA := cA0.stackOnly (qf.pfL.leg hiA) hCumMem
    have cSB := cB0.stackOnly (qf.pfS.leg hiB) hCumMem
    refine ⟨sS, hWrap (by simp [hPosSp]), hStepTot, MemStackOr.weaken (fun _ h => h.elim) hCumMem,
      fun j hj => Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hCumMem fun _ _ h => h,
      fun j hj => Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hCumMem fun _ _ h => h,
      (by simp only [h0, hm, or_self, ↓reduceIte, ← hSpWord, hsp0]
          split
          all_goals exact ⟨cSA.rd, cSA.rm, by simpa using cSA.rh, cSA.rl, MemStackOr.refl _ _⟩),
      (by simp only [h0, hm, or_self, ↓reduceIte, ← hSpWord, hsp0]
          split
          all_goals exact ⟨cSB.rd, cSB.rm, by simpa using cSB.rh, cSB.rl, MemStackOr.refl _ _⟩)⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlySpread."

end Percolator.Verify.AbstractReduceOnlySpread
