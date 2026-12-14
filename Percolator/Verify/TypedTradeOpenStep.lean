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
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedLiqMode1Exists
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
  have hNw : (p1 + PortfolioHeader.capitalOff).toNat + 8 ≤ 2 ^ 64 := by
    have h2 := pf1.vp.2
    have hOff : PortfolioHeader.capitalOff.toNat + 8 ≤ PflOff.size.toNat := by decide
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hIn : ∀ x, inSpan (p1 + PortfolioHeader.capitalOff) 8 x → QuadWall d m pL pS x := fun x hx => by
    rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl (pf1.vp.inSpan_sub (by decide) hx)))
    · exact Or.inr (Or.inr (Or.inr (pf1.vp.inSpan_sub (by decide) hx)))
  have hB : Below s (s.writeU64 (p1 + PortfolioHeader.capitalOff) v) (QuadWall d m pL pS) :=
    ⟨fun x hx => mem_writeU64_outside_span s _ x v hNw fun hi => hx (Or.inr (hIn x hi)), Nat.le_refl _⟩
  obtain ⟨rh, w⟩ := PortfolioHeader.read_after_set_capital p1 v s _ (pf1.vp.mono (by decide)) rfl
  have hW : MemStackOr s (s.writeU64 (p1 + PortfolioHeader.capitalOff) v)
      (inSpan (p1 + PortfolioHeader.capitalOff) 8) :=
    MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact hx) w
  refine ⟨s.writeU64 (p1 + PortfolioHeader.capitalOff) v, rfl, hB, rfl,
    Dex.read_eq_of_memStackOr qf.pfL.vd hW fun _ hd hc =>
      not_inSpan_of_spansDisjoint pf1.dp (pf1.vp.inSpan_sub (by decide) hc) hd,
    Market.read_eq_of_memStackOr qf.pfL.vm hW fun _ hm hc =>
      not_inSpan_of_spansDisjoint pf1.mp (pf1.vp.inSpan_sub (by decide) hc) hm,
    rh,
    PortfolioHeader.read_eq_of_memStackOr (pf2.vp.mono (by decide)) hW fun _ hp2 hc =>
      not_inSpan_of_spansDisjoint hDisj12 (hdr_pfl hp2) (pf1.vp.inSpan_sub (by decide) hc),
    fun j hj => Leg.read_eq_of_memStackOr (pf1.leg hj).vl hW fun x hl hc => by
      have h2 := pf1.vp.2
      have hT : PflOff.size.toNat = 976 := rfl
      have h144 : (144 : UInt64).toNat = 144 := rfl
      have h104 : (104 : UInt64).toNat = 104 := rfl
      have hOff : PortfolioHeader.capitalOff.toNat + 8 ≤ 144 := by decide
      have hL := u64_add_toNat_noWrap (a := p1) (b := 144) (by omega)
      have hM : (j * 104).toNat = j.toNat * 104 := by
        rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
      have hA : (legPtrAt p1 j).toNat = p1.toNat + 144 + j.toNat * 104 := by
        change (p1 + 144 + j * 104).toNat = _
        rw [u64_add_toNat_noWrap (by omega), hL, hM, h144]
      have hC := u64_add_toNat_noWrap (a := p1) (b := PortfolioHeader.capitalOff) (by omega)
      unfold inSpan at hl hc
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega,
    fun j hj => Leg.read_eq_of_memStackOr (pf2.leg hj).vl hW fun _ hl2 hc =>
      not_inSpan_of_spansDisjoint hDisj12 (legPtrAt_inSpan_pfl pf2 hj hl2) (pf1.vp.inSpan_sub (by decide) hc)⟩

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
  have vm := qf.pfL.vm
  have mkStep (off v : UInt64) (hf : off.toNat + 8 ≤ Market.size.toNat) (u : SvmState) :
      ∃ u', u' = u.writeU64 (m + off) v ∧
        Below u u' (QuadWall d m pL pS) ∧ u'.stackSp = u.stackSp ∧
        MemStackOr u u' (inSpan m Market.size) := by
    have h2 := vm.2
    have hNw : (m + off).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]
      omega
    exact ⟨u.writeU64 (m + off) v, rfl,
      ⟨fun x hx => mem_writeU64_outside_span u (m + off) x v hNw fun hi =>
          hx (Or.inr (Or.inr (Or.inl (vm.inSpan_sub hf hi)))), Nat.le_refl _⟩,
      rfl,
      fun x hx => mem_writeU64_outside_span u (m + off) x v hNw fun hi =>
        hx (Or.inr (vm.inSpan_sub hf hi))⟩
  obtain ⟨s1, hs1, b1, sp1, w1⟩ := mkStep Market.oiLongOff qty (by decide) s
  obtain ⟨s2, hs2, b2, sp2, w2⟩ := mkStep Market.oiShortOff qty (by decide) s1
  obtain ⟨s3, hs3, b3, sp3, w3⟩ := mkStep Market.rawBasisLongOff qty (by decide) s2
  obtain ⟨s4, hs4, b4, sp4, w4⟩ := mkStep Market.rawBasisShortOff qty (by decide) s3
  obtain ⟨s5, hs5, b5, sp5, w5⟩ := mkStep Market.adlLongOff ADL_ONE (by decide) s4
  obtain ⟨t, ht, b6, sp6, w6⟩ := mkStep Market.adlShortOff ADL_ONE (by decide) s5
  have hW : MemStackOr s t (inSpan m Market.size) :=
    ((((w1.trans_same w2).trans_same w3).trans_same w4).trans_same w5).trans_same w6
  have hSet1 : Market.set_oiLong m qty s = .ok () s1 := hs1.symm ▸ rfl
  have hSet2 : Market.set_oiShort m qty s1 = .ok () s2 := hs2.symm ▸ rfl
  have hSet3 : Market.set_rawBasisLong m qty s2 = .ok () s3 := hs3.symm ▸ rfl
  have hSet4 : Market.set_rawBasisShort m qty s3 = .ok () s4 := hs4.symm ▸ rfl
  have hSet5 : Market.set_adlLong m ADL_ONE s4 = .ok () s5 := hs5.symm ▸ rfl
  have hSet6 : Market.set_adlShort m ADL_ONE s5 = .ok () t := ht.symm ▸ rfl
  obtain ⟨r1, -⟩ := Market.read_after_set_oiLong m qty s s1 vm hSet1
  obtain ⟨r2, -⟩ := Market.read_after_set_oiShort m qty s1 s2 vm hSet2
  obtain ⟨r3, -⟩ := Market.read_after_set_rawBasisLong m qty s2 s3 vm hSet3
  obtain ⟨r4, -⟩ := Market.read_after_set_rawBasisShort m qty s3 s4 vm hSet4
  obtain ⟨r5, -⟩ := Market.read_after_set_adlLong m ADL_ONE s4 s5 vm hSet5
  obtain ⟨r6, -⟩ := Market.read_after_set_adlShort m ADL_ONE s5 t vm hSet6
  have hRun : ∀ {k : SolanaM Unit} {u : SvmState}, k t = .ok () u →
      (do
        Market.set_oiLong m qty
        Market.set_oiShort m qty
        Market.set_rawBasisLong m qty
        Market.set_rawBasisShort m qty
        Market.set_adlLong m ADL_ONE
        Market.set_adlShort m ADL_ONE
        k) s = .ok () u := fun hk =>
    bind_step hSet1 (bind_step hSet2 (bind_step hSet3 (bind_step hSet4 (bind_step hSet5 (bind_step hSet6 hk)))))
  refine ⟨t, hRun, ((((b1.trans b2).trans b3).trans b4).trans b5).trans b6,
    sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1)))),
    (Dex.read_eq_of_memStackOr qf.pfL.vd hW fun _ hd hm =>
      not_inSpan_of_spansDisjoint qf.pfL.dm hm hd).trans hD,
    by rw [r6, r5, r4, r3, r2, r1, hM],
    (PortfolioHeader.read_eq_of_memStackOr (qf.pfL.vp.mono (by decide)) hW fun _ hp hm =>
      not_inSpan_of_spansDisjoint qf.pfL.mp (hdr_pfl hp) hm).trans hHL,
    (PortfolioHeader.read_eq_of_memStackOr (qf.pfS.vp.mono (by decide)) hW fun _ hp hm =>
      not_inSpan_of_spansDisjoint qf.pfS.mp (hdr_pfl hp) hm).trans hHS,
    fun j hj => Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hW fun _ hl hm =>
      not_inSpan_of_spansDisjoint qf.pfL.mp (legPtrAt_inSpan_pfl qf.pfL hj hl) hm,
    fun j hj => Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hW fun _ hl hm =>
      not_inSpan_of_spansDisjoint qf.pfS.mp (legPtrAt_inSpan_pfl qf.pfS hj hl) hm⟩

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
