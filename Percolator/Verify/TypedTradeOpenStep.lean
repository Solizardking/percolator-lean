import Percolator.Verify.TypedTradeSharedKernels
import LeanSVM.Verify.Hygiene

/-!
Middle phase of `Core.Kernels.tradeCore` (`mode = 0` open on an empty active market):
`computeMarginReq` + optional `fee > 0` debit & `creditTradeFee` & `updatePremiumEwma`,
and the six `Market` OI/rawBasis/ADL writes.
-/

namespace Percolator.Verify.TypedTradeOpenStep

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.AbstractLiqMode1ExistsB
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeOpenCore
open Percolator.Verify.TypedTradeSharedKernels

/-- Sets `PortfolioHeader.capital` on `p1` while preserving `d`, `m`, all legs of `p1`,
and the entire disjoint portfolio `p2`, with `Below s t (QuadWall d m pL pS)`. -/
theorem set_cap_quad {d m pL pS p1 p2 : Ptr} (qf : QuadFrame d m pL pS)
    (hPair : (p1 = pL ∧ p2 = pS) ∨ (p1 = pS ∧ p2 = pL)) {v : UInt64} {s : SvmState} :
    ∃ t, PortfolioHeader.set_capital p1 v s = .ok () t ∧ Below s t (QuadWall d m pL pS) ∧
      t.stackSp = s.stackSp ∧
      Dex.read t d = Dex.read s d ∧ Market.read t m = Market.read s m ∧
      PortfolioHeader.read t p1 = { PortfolioHeader.read s p1 with capital := v } ∧
      PortfolioHeader.read t p2 = PortfolioHeader.read s p2 ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p1 j) = Leg.read s (legPtrAt p1 j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p2 j) = Leg.read s (legPtrAt p2 j)) := by
  have hF : PFrame d m p1 ∧ PFrame d m p2 ∧ spansDisjoint p1 PflOff.size p2 PflOff.size := by
    rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨qf.pfL, qf.pfS, qf.disjLS⟩
    · exact ⟨qf.pfS, qf.pfL, spansDisjoint_symm qf.disjLS⟩
  obtain ⟨pf1, pf2, hDisj12⟩ := hF
  have ⟨vd, vm, vp1, dm, dp1, mp1⟩ := pf1
  have ⟨_, _, vp2, _, dp2, mp2⟩ := pf2
  let t := s.writeU64 (p1 + PortfolioHeader.capitalOff) v
  have hRun : PortfolioHeader.set_capital p1 v s = .ok () t := rfl
  have hSym := hRun
  svm_symexec hSym
  svm_step_compose => writes
  have hQuad : Below s t (QuadWall d m pL pS) := by
    rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨writes.mem.weaken ?_, writes.stack.2⟩
      change ∀ x, _ → QuadWall d m p1 p2 x
      unfold QuadWall
      svm_wall_sub
    · refine ⟨writes.mem.weaken ?_, writes.stack.2⟩
      change ∀ x, _ → QuadWall d m p2 p1 x
      unfold QuadWall
      svm_wall_sub
  refine ⟨t, hRun, hQuad, rfl, by svm_struct_update, by svm_struct_update,
    by svm_struct_update, by svm_struct_update, ?_, ?_⟩
  · intro j hj
    have vl := (pf1.leg hj).vl
    have := legPtrAt_toNat pf1 hj
    svm_struct_update
  · intro j hj
    have vl := (pf2.leg hj).vl
    have := legPtrAt_toNat pf2 hj
    svm_struct_update

/-- Combines a one-armed `if c then a` step with its continuation `k`. -/
theorem ite_seq_step {c : Prop} [Decidable c] {a k : SolanaM Unit} {s s1 s2 : SvmState}
    (h1 : (if c then a else pure ()) s = .ok () s1) (h2 : k s1 = .ok () s2) :
    (if c then (a >>= fun _ => k) else k) s = .ok () s2 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h1 ⊢
    exact bind_step h1 h2
  · rw [ite_eq_right hc] at h1 ⊢
    cases h1
    exact h2

/-- Sets the six OI/rawBasis/ADL fields on `m` for an empty-market open of `qty`. -/
theorem set_mkt_six {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {qty : UInt64} {s : SvmState} {D : Dex} {M : Market} {HL HS : PortfolioHeader}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hHL : PortfolioHeader.read s pL = HL) (hHS : PortfolioHeader.read s pS = HS) :
    ∃ t,
      (∀ {k : SolanaM Unit} {u : SvmState}, k t = .ok () u →
        (do
          Market.set_oiLong m qty
          Market.set_oiShort m qty
          Market.set_rawBasisLong m qty
          Market.set_rawBasisShort m qty
          Market.set_adlLong m ADL_ONE
          Market.set_adlShort m ADL_ONE
          k) s = .ok () u) ∧
      Below s t (QuadWall d m pL pS) ∧ t.stackSp = s.stackSp ∧
      Dex.read t d = D ∧
      Market.read t m =
        { M with
          oiLong := qty, oiShort := qty, rawBasisLong := qty,
          rawBasisShort := qty, adlLong := ADL_ONE, adlShort := ADL_ONE } ∧
      PortfolioHeader.read t pL = HL ∧ PortfolioHeader.read t pS = HS ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) := by
  obtain ⟨vd, vm, vpL, dm, dpL, mpL⟩ := qf.pfL
  obtain ⟨-, -, vpS, -, dpS, mpS⟩ := qf.pfS
  let t := (((((s.writeU64 (m + Market.oiLongOff) qty).writeU64 (m + Market.oiShortOff) qty).writeU64
    (m + Market.rawBasisLongOff) qty).writeU64 (m + Market.rawBasisShortOff) qty).writeU64
    (m + Market.adlLongOff) ADL_ONE).writeU64 (m + Market.adlShortOff) ADL_ONE
  have hSix : (do
      Market.set_oiLong m qty
      Market.set_oiShort m qty
      Market.set_rawBasisLong m qty
      Market.set_rawBasisShort m qty
      Market.set_adlLong m ADL_ONE
      Market.set_adlShort m ADL_ONE) s = .ok () t := rfl
  have hSym := hSix
  svm_symexec hSym
  svm_step_compose => writes
  have hQuad : Below s t (QuadWall d m pL pS) :=
    ⟨writes.mem.weaken (by
      change ∀ x, _ → QuadWall d m pL pS x
      unfold QuadWall
      svm_wall_sub), writes.stack.2⟩
  refine ⟨t, fun hk => bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl hk))))),
    hQuad, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hD]
    svm_struct_update
  · rw [← hM]
    svm_struct_update
  · rw [← hHL]
    svm_struct_update
  · rw [← hHS]
    svm_struct_update
  · intro j hj
    have vl := (qf.pfL.leg hj).vl
    have := legPtrAt_toNat qf.pfL hj
    svm_struct_update
  · intro j hj
    have vl := (qf.pfS.leg hj).vl
    have := legPtrAt_toNat qf.pfS hj
    svm_struct_update

/-- Executes the optional `fee > 0` debit + `creditTradeFee` + `updatePremiumEwma` block in
`tradeCore` (`mode = 0`), returning `(if fee > 0 then ... else pure ()) s = .ok () t`. -/
theorem open_mode0_fee_block {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {qty : UInt64} {s : SvmState} {D : Dex} {M : Market} {HL HS : PortfolioHeader}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hHL : PortfolioHeader.read s pL = HL) (hHS : PortfolioHeader.read s pS = HS)
    (hSlot : UInt64) (data : OpenMode0Data D M HL HS qty hSlot) :
    let fee := UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)
    ∃ t,
      (∀ {k : SolanaM Unit} {u : SvmState}, k t = .ok () u →
        (if fee > 0 then do
          let cL ← PortfolioHeader.get_capital pL
          let cS ← PortfolioHeader.get_capital pS
          SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
          PortfolioHeader.set_capital pL (cL - fee)
          PortfolioHeader.set_capital pS (cS - fee)
          creditTradeFee d m (← checkedAdd64 fee fee)
          updatePremiumEwma m qty M.markPrice M.markPrice qty
          k
        else k) s = .ok () u) ∧
      Below s t (QuadWall d m pL pS) ∧ t.stackSp = s.stackSp ∧
      Dex.read t d = openedDex D fee ∧
      Market.read t m = { M with rewardAccrued := M.rewardAccrued + (fee + fee) } ∧
      PortfolioHeader.read t pL = { HL with capital := HL.capital - fee } ∧
      PortfolioHeader.read t pS = { HS with capital := HS.capital - fee } ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) := by
  dsimp only
  let fee := UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)
  have hFeeNat : fee.toNat = tradeFeeNat qty M.markPrice M.tradeFeeBps := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt data.feeFit]
  have h2FeeFit : fee.toNat + fee.toNat < 2 ^ 64 := by
    rw [hFeeNat]
    have := data.twoFeeFit
    omega
  have h2FeeNat : (fee + fee).toNat = 2 * tradeFeeNat qty M.markPrice M.tradeFeeBps := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt h2FeeFit, hFeeNat]
    omega
  by_cases hPos : fee > 0
  · obtain ⟨sL, hSetL, hbL, hspL, hDL, hML, hHLL, hHSL, hLLL, hLSL⟩ :=
      set_cap_quad qf (Or.inl ⟨rfl, rfl⟩) (v := HL.capital - fee) (s := s)
    obtain ⟨sS, hSetS, hbS, hspS, hDS, hMS, hHSS, hHLS, hLSS, hLLS⟩ :=
      set_cap_quad qf (Or.inr ⟨rfl, rfl⟩) (v := HS.capital - fee) (s := sL)
    obtain ⟨t, hCred, hbC, hspC, hDC, hMC, hHLC, hHSC, hLLC, hLSC⟩ :=
      creditTradeFee_exists qf (hDS.trans (hDL.trans hD)) (hMS.trans (hML.trans hM))
        (h2FeeNat.symm ▸ data.totCapGe2Fee) (h2FeeNat.symm ▸ data.rewFit) (h2FeeNat.symm ▸ data.totRewFit)
    have hUpd := updatePremiumEwma_noFund (qty := qty) (execPrice := M.markPrice)
      (markP := M.markPrice) (oiRef := qty) hMC data.noFund
    have hGe : (HL.capital ≥ fee && HS.capital ≥ fee) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, hFeeNat]
      exact ⟨data.capLGeFee, data.capSGeFee⟩
    refine ⟨t, ?_, (hbL.trans hbS).trans hbC, hspC.trans (hspS.trans hspL), hDC, hMC,
      hHLC.trans (hHLS.trans (hHL ▸ hHLL)), hHSC.trans ((hHSL.trans hHS) ▸ hHSS),
      fun j hj => (hLLC j hj).trans ((hLLS j hj).trans (hLLL j hj)),
      fun j hj => (hLSC j hj).trans ((hLSS j hj).trans (hLSL j hj))⟩
    intro k u hk
    rw [ite_eq_left hPos]
    exact bind_step (fieldRun PortfolioHeader.capital hHL) (bind_step (fieldRun PortfolioHeader.capital hHS)
      (bind_step (guard hGe) (bind_step hSetL (bind_step hSetS
        (bind_step (checkedAdd64_succeeds fee fee sS h2FeeFit) (bind_step hCred (bind_step hUpd hk)))))))
  · have hZ : UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps) = 0 := UInt64.toNat_inj.mp (by
      have : ¬ (0 < (UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)).toNat) :=
        fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h)
      rw [UInt64.toNat_zero]
      omega)
    refine ⟨s, fun hk => by
        rw [ite_eq_right hPos]
        exact hk,
      ⟨fun _ _ => rfl, Nat.le_refl _⟩, rfl,
      by rw [hD, openedDex, hZ, UInt64.add_zero, UInt64.sub_zero, UInt64.add_zero],
      by rw [hM, hZ, UInt64.add_zero, UInt64.add_zero],
      by rw [hHL, hZ, UInt64.sub_zero], by rw [hHS, hZ, UInt64.sub_zero],
      fun _ _ => rfl, fun _ _ => rfl⟩

#print axioms set_cap_quad
#print axioms set_mkt_six
#print axioms open_mode0_fee_block

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeOpenStep."

end Percolator.Verify.TypedTradeOpenStep
