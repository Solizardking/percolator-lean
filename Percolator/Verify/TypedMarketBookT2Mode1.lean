import Percolator.Verify.TypedMarketBookT2Aux

/-! In-memory book preservation for Op 12 (`liquidate`) mode 1 takeover (`mode1Rest_book`). -/

namespace Percolator.Verify.TypedMarketBookT2Mode1

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open TypedChainComposition TypedChainSums TypedTradeWire1 TypedTradeWire2 TypedLiqPhases TypedKernelInvPfl
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedLiqMode1 TypedLiqId TypedLiqEnv4
open TypedMarketSumsTransport TypedMarketSumsT1 TypedMarketSumsT2 TypedPoolBucketT2
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookKernels1 TypedMarketBookKernels2
open TypedMarketBookKernels3 TypedMarketBookT1Aux TypedMarketBookTwoPfl TypedMarketBookT2Aux

/-- Liquidation mode 1 takeover (`mode1Rest`) satisfies `TwoPflBookRel` on `(victim, takeover)`. -/
theorem mode1Rest_book {dex mkt victim takeover : AccountView} {mk : Pubkey}
    (pf : PFrame dex.dataPtr mkt.dataPtr victim.dataPtr) {i : UInt64} (hi : i.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr victim.dataPtr takeover.dataPtr mkt.keyPtr)
    {side : UInt8} {raw cur mid fresh oi : UInt64} {s t : SvmState} (room : StackRoom s 456)
    (hKey : readPubkey s mkt.keyPtr = mk)
    (hMid : (Market.read s mkt.dataPtr).marketId = mid)
    (hVAct : (Leg.read s (legPtrAt victim.dataPtr i)).active ≠ 0)
    (hVMkt : (Leg.read s (legPtrAt victim.dataPtr i)).market = mk)
    (hVMid : (Leg.read s (legPtrAt victim.dataPtr i)).marketId = mid)
    (hVSide : (Leg.read s (legPtrAt victim.dataPtr i)).side = side)
    (hSide : side = SIDE_LONG ∨ side = SIDE_SHORT) (hRawPos : 0 < raw.toNat)
    (hRawLe : raw.toNat ≤ (Leg.read s (legPtrAt victim.dataPtr i)).rawBasis.toNat)
    (h : mode1Rest dex mkt victim takeover side raw cur mid fresh i oi s = .ok () t) :
    TwoPflBookRel dex.dataPtr mkt.dataPtr victim.dataPtr takeover.dataPtr mk s t := by
  obtain ⟨j, s4, find, h⟩ := (bind_ok_iff ..).mp (bind_require_ok h).2
  have fa := findOrAllocLegSlot_book tf.pf tf.keyDisj tf.keyNW find
  have hj := fa.1
  obtain ⟨_, active4, _, _, _, mem4, sp4, _⟩ := TypedTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ find
  have room4 := room.of_sp_eq sp4
  have vEq4 : ∀ k : UInt64, k.toNat < 8 → Leg.read s4 (legPtrAt victim.dataPtr k) =
      Leg.read s (legPtrAt victim.dataPtr k) :=
    legs_disj_pflFoot pf tf.disj ((mem4.to_memStackOr room.2).weaken fun _ hx => Or.inr (Or.inr hx))
  obtain ⟨hSideOk, h⟩ := bind_require_ok (bind_loadU8_ok h)
  have hLiqSide : (Leg.read s4 (legPtrAt takeover.dataPtr j)).side = SIDE_FLAT ∨
      (Leg.read s4 (legPtrAt takeover.dataPtr j)).side = side := by
    change s4.readU8 _ = SIDE_FLAT ∨ s4.readU8 _ = side
    simpa only [Bool.or_eq_true, beq_iff_eq] using hSideOk
  obtain ⟨_, s6, settle, h⟩ := (bind_ok_iff ..).mp h
  have sb := settleAndRefreshLeg_book tf.pf hj (room4.mono (by omega)) settle
  obtain ⟨cert6, step6, _⟩ := o13_settle_cert tf.pf hj (room4.mono (by omega)) active4 settle
  have vEq6 : ∀ k : UInt64, k.toNat < 8 → Leg.read s6 (legPtrAt victim.dataPtr k) =
      Leg.read s4 (legPtrAt victim.dataPtr k) := legs_disj_pflFoot pf tf.disj cert6.1
  have room6 := step6.room_after (need := 400) room4
  obtain ⟨_, s7, cred, h⟩ := (bind_ok_iff ..).mp h
  have cb := creditLegRaw_book tf.pf hj (room6.mono (by omega)) cred
  obtain ⟨_, _, _, _, _, mem7, step7, _⟩ := TypedTradeWire3.creditLegRaw_pres tf.pf hj side raw cur
    ((settleAndRefreshLeg_id tf.pf hj (room4.mono (by omega)) settle).2 ▸ active4)
    (room6.mono (by omega)) cred
  have vEq7 : ∀ k : UInt64, k.toNat < 8 → Leg.read s7 (legPtrAt victim.dataPtr k) =
      Leg.read s6 (legPtrAt victim.dataPtr k) :=
    legs_disj_span pf tf.disj ((mem7.to_memStackOr room6.2).weaken fun _ hx => Or.inr hx)
  have room7 := step7.room_after (need := 360) room6
  obtain ⟨_, s8, im, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨mem8, step8⟩ := requirePortfolioIm_stack _ _ _ (room7.mono (by omega)) im
  have hD8 := Dex.read_eq_of_memStackOr pf.vd mem8 (fun _ _ => id)
  have hM8 := Market.read_eq_of_memStackOr pf.vm mem8 (fun _ _ => id)
  have vEq8 (k : UInt64) (hk : k.toNat < 8) := Leg.read_eq_of_memStackOr (pf.leg hk).vl mem8 (fun _ _ => id)
  have qEq8 (k : UInt64) (hk : k.toNat < 8) := Leg.read_eq_of_memStackOr (tf.pf.leg hk).vl mem8 (fun _ _ => id)
  obtain ⟨_, v, debit, free⟩ := (bind_ok_iff ..).mp h
  have vPre8 (k : UInt64) (hk : k.toNat < 8) : Leg.read s8 (legPtrAt victim.dataPtr k) =
      Leg.read s (legPtrAt victim.dataPtr k) := (vEq8 k hk).trans ((vEq7 k hk).trans ((vEq6 k hk).trans (vEq4 k hk)))
  have r8 : StackRoom s8 40 := step8.room_after (room7.mono (by omega))
  have db := debitLegRaw_book pf hi r8 (vPre8 i hi ▸ hRawLe) debit
  have dFr := (TypedKernelInvPfl.rawLeg_frame (side := none) pf hi r8 debit).to_memStackOr
    (Nat.le_trans step8.2 room7.2)
  have qEqV := legs_disj_span tf.pf (spansDisjoint_symm tf.disj) (dFr.weaken fun _ hx => Or.inr hx)
  have fb := freeLegIfEmpty_book pf hi free
  have fFr := (TypedTradeWire3.freeLegIfEmpty_pres pf hi free).2.2.2.2.2.1.to_memStackOr
    (Nat.le_trans (TypedKernelInvPfl.rawLeg_frame (side := none) pf hi r8 debit).stack.2
      (Nat.le_trans step8.2 room7.2))
  have qEqT := legs_disj_pflFoot tf.pf (spansDisjoint_symm tf.disj) (fFr.weaken fun _ hx => Or.inr (Or.inr hx))
  have qPost7 (k : UInt64) (hk : k.toNat < 8) : Leg.read t (legPtrAt takeover.dataPtr k) =
      Leg.read s7 (legPtrAt takeover.dataPtr k) := (qEqT k hk).trans ((qEqV k hk).trans (qEq8 k hk))
  have hFreeC := slot_contributions_free (mk := mk) fb.2.2.2.1
  have qOth (k : UInt64) (hk : k.toNat < 8) (hne : k ≠ j) :
      Leg.read t (legPtrAt takeover.dataPtr k) = Leg.read s (legPtrAt takeover.dataPtr k) :=
    (qPost7 k hk).trans ((cb.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k hk hne).trans
      ((sb.otherLeg k hk hne).trans (fa.2.2.2.1 k hk hne)))
  have vOth (k : UInt64) (hk : k.toNat < 8) (hne : k ≠ i) :
      Leg.read t (legPtrAt victim.dataPtr k) = Leg.read s (legPtrAt victim.dataPtr k) :=
    (fb.2.2.1 k hk hne).trans ((db.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k hk hne).trans (vPre8 k hk))
  have hQAct : (Leg.read t (legPtrAt takeover.dataPtr j)).active ≠ 0 := by
    rw [qPost7 j hj, cb.2.2.2.2.2.2.2.2.1, sb.legAct]
    exact fa.2.2.2.2.1
  have hQMkt : (Leg.read t (legPtrAt takeover.dataPtr j)).market = mk := by
    rw [qPost7 j hj, cb.2.2.2.2.2.2.2.2.2.1, sb.legMkt, fa.2.2.2.2.2.2.1, hKey]
  have hQMid : (Leg.read t (legPtrAt takeover.dataPtr j)).marketId = (Market.read s mkt.dataPtr).marketId := by
    rw [qPost7 j hj, cb.2.2.2.2.2.2.2.2.2.2.1, sb.legMid, fa.2.2.2.2.2.1, hMid]
  have hQSide : (Leg.read t (legPtrAt takeover.dataPtr j)).side = side := by
    rw [qPost7 j hj, cb.2.2.2.2.2.2.2.2.2.2.2.2.1, sb.legSide]
    rcases hLiqSide with hfl | hEq
    · rw [ite_eq_left hfl]
    · by_cases hfl : (Leg.read s4 (legPtrAt takeover.dataPtr j)).side = SIDE_FLAT
      · rw [ite_eq_left hfl]
      · rw [ite_eq_right hfl, hEq]
  have hQRaw : (Leg.read t (legPtrAt takeover.dataPtr j)).rawBasis.toNat =
      (Leg.read s4 (legPtrAt takeover.dataPtr j)).rawBasis.toNat + raw.toNat := by
    rw [qPost7 j hj, cb.2.2.2.2.2.2.2.2.2.2.2.2.2.1, sb.legRaw]
  have hS4Slot : slotLong mk (Leg.read s4 (legPtrAt takeover.dataPtr j)) =
      slotLong mk (Leg.read s (legPtrAt takeover.dataPtr j)) ∧
      slotShort mk (Leg.read s4 (legPtrAt takeover.dataPtr j)) =
      slotShort mk (Leg.read s (legPtrAt takeover.dataPtr j)) ∧
      slotActive mk (Leg.read s4 (legPtrAt takeover.dataPtr j)) =
      slotActive mk (Leg.read s (legPtrAt takeover.dataPtr j)) ∧
      slotPosPnl mk (Leg.read s4 (legPtrAt takeover.dataPtr j)) =
      slotPosPnl mk (Leg.read s (legPtrAt takeover.dataPtr j)) := by
    rcases fa.2.2.2.2.2.2.2 with ⟨rfl, _⟩ | ⟨_, h0, hf, hr, hp, _⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · simp [slotLong, slotShort, slotActive, slotPosPnl, h0, hf, hr, hp]
  have hQSum := svmPfl_single_slot (mk := mk) hj qOth
  have hVSum := svmPfl_single_slot (mk := mk) hi vOth
  have hRes : ResidualDelta s t dex.dataPtr mkt.dataPtr :=
    ((ResidualDelta.of_reads fa.2.1 fa.2.2.1).trans sb.res).trans (by
      unfold ResidualDelta
      rw [fb.1, db.1, hD8, cb.1, fb.2.1, db.2.2.2.1, hM8, cb.2.2.2.1])
  have hNext : (Dex.read t dex.dataPtr).nextMarketId = (Dex.read s dex.dataPtr).nextMarketId :=
    (congrArg Dex.nextMarketId (fb.1.trans (db.1.trans (hD8.trans cb.1)))).trans
      (sb.nextId.trans (congrArg Dex.nextMarketId fa.2.1))
  have hMidEq : (Market.read t mkt.dataPtr).marketId = (Market.read s mkt.dataPtr).marketId :=
    (congrArg Market.marketId fb.2.1).trans (db.2.1.trans ((congrArg Market.marketId hM8).trans
      (cb.2.1.trans (sb.mid.trans (congrArg Market.marketId fa.2.2.1)))))
  refine ⟨hRes, hNext, hMidEq,
    fun hnr => by
      rw [fb.2.1, db.2.2.1, hM8, cb.2.2.1]
      exact sb.notRes (fa.2.2.1 ▸ hnr),
    fun wv => svmPflWf_single_slot hi wv vOth (fb.2.2.2.2 fun _ => by
      by_cases hEq : (Leg.read s8 (legPtrAt victim.dataPtr i)).rawBasis = raw
      · exact Or.inr ⟨db.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (ite_eq_left hEq),
          UInt64.toNat_inj.mp (db.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by
            rw [hEq, Nat.sub_self]
            rfl)),
          db.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hEq⟩
      · refine Or.inl ⟨?_, ?_⟩
        · rw [db.2.2.2.2.2.2.2.2.2.2.2.2.1, ite_eq_right hEq, vPre8 i hi, hVSide]
          exact hSide
        · rw [db.2.2.2.2.2.2.2.2.2.2.2.2.2.1, vPre8 i hi]
          have hNe : (Leg.read s (legPtrAt victim.dataPtr i)).rawBasis.toNat ≠ raw.toNat := fun hN =>
            hEq (vPre8 i hi ▸ UInt64.toNat_inj.mp hN)
          omega)
      (by
        rcases fb.2.2.2.1 with hEq | ⟨hZ, _⟩
        · rw [hEq]
          exact Or.inr (Or.inl ⟨hVAct, db.2.2.2.2.2.2.2.2.2.2.1.trans (congrArg Leg.marketId (vPre8 i hi))⟩)
        · rw [hZ]
          exact Or.inl rfl),
    fun wq => svmPflWf_single_slot hj wq qOth (fun _ => Or.inl ⟨hQSide ▸ hSide, by omega⟩) (by
      rcases fa.2.2.2.2.2.2.2 with ⟨hEqS, hAct0⟩ | ⟨hNone, _⟩
      · have hId4 : (Leg.read s (legPtrAt takeover.dataPtr j)).marketId = mid := hEqS ▸ fa.2.2.2.2.2.1
        exact Or.inr (Or.inl ⟨hAct0, hQMid.trans (hMid.trans hId4.symm)⟩)
      · exact Or.inr (Or.inr fun k hk _ => (hNone k hk).imp id fun hne => by
          rw [hQMid, hMid]
          exact hne)),
    fun k hk => if he : k = i then he ▸ (by
      rcases fb.2.2.2.1 with hEq | ⟨hZ, _⟩
      · rw [hEq]
        exact Or.inr (Or.inr ⟨db.2.2.2.2.2.2.2.2.2.1.trans (vPre8 i hi ▸ hVMkt),
          db.2.2.2.2.2.2.2.2.2.2.1.trans ((congrArg Leg.marketId (vPre8 i hi)).trans (hVMid.trans hMid.symm))⟩)
      · rw [hZ]
        exact Or.inr (Or.inl rfl)) else Or.inl (vOth k hk he),
    fun k hk => if he : k = j then he ▸ Or.inr (Or.inr ⟨hQMkt, hQMid⟩) else Or.inl (qOth k hk he),
    fun mk' hne => by
      have hS := svmPfl_single_slot (mk := mk') hi vOth
      have hFC := slot_contributions_free (mk := mk') fb.2.2.2.1
      have hL1 : (Leg.read v (legPtrAt victim.dataPtr i)).market = mk :=
        db.2.2.2.2.2.2.2.2.2.1.trans (vPre8 i hi ▸ hVMkt)
      rw [hFC.1, hFC.2.1, hFC.2.2.1, hFC.2.2.2] at hS
      simp only [slotLong, slotShort, slotActive, slotPosPnl, hVMkt, hL1, Ne.symm hne,
        and_false, false_and, ↓reduceIte, Nat.add_zero] at hS
      exact hS,
    fun mk' hne => by
      have hS := svmPfl_single_slot (mk := mk') hj qOth
      have hZ : (Leg.read s (legPtrAt takeover.dataPtr j)).active = 0 ∨
          (Leg.read s (legPtrAt takeover.dataPtr j)).market = mk := by
        rcases fa.2.2.2.2.2.2.2 with ⟨hEqS, _⟩ | ⟨_, h0, _⟩
        · exact Or.inr ((congrArg Leg.market (congrFun (congrArg Leg.read hEqS) _)).symm.trans
            (fa.2.2.2.2.2.2.1.trans hKey))
        · exact Or.inl h0
      rcases hZ with h0 | hM0
      · simp only [slotLong, slotShort, slotActive, slotPosPnl, h0, hQMkt, Ne.symm hne,
          ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, Nat.add_zero] at hS
        exact hS
      · simp only [slotLong, slotShort, slotActive, slotPosPnl, hM0, hQMkt, Ne.symm hne,
          and_false, false_and, ↓reduceIte, Nat.add_zero] at hS
        exact hS,
    fun _ wq => by
      have hFlat0 : (Leg.read s4 (legPtrAt takeover.dataPtr j)).side = SIDE_FLAT →
          (Leg.read s4 (legPtrAt takeover.dataPtr j)).rawBasis = 0 := fun hfl => by
        rcases fa.2.2.2.2.2.2.2 with ⟨hEqS, hAct0⟩ | ⟨_, _, _, hr0, _, _⟩
        · rcases wq.1 j hj hAct0 with ⟨hO, _⟩ | ⟨_, hr0, _, _⟩
          · rw [← hEqS] at hO
            rcases hO with h1 | h2
            · exact absurd (hfl.symm.trans h1) (by decide)
            · exact absurd (hfl.symm.trans h2) (by decide)
          · exact hEqS.symm ▸ hr0
        · exact hr0
      have hM : (Market.read t mkt.dataPtr).rawBasisLong = (Market.read s mkt.dataPtr).rawBasisLong := by
        rw [fb.2.1, db.2.2.2.2.1, hM8, cb.2.2.2.2.1, sb.rawL, fa.2.2.1]
      have hVL := hVSum.1
      have hQL := hQSum.1
      rw [hFreeC.1] at hVL
      have h4L := hS4Slot.1
      simp only [slotLong, hVAct, hVMkt, hVSide, hQAct, hQMkt, hQSide, hQRaw,
        db.2.2.2.2.2.2.2.2.1, db.2.2.2.2.2.2.2.2.2.1, db.2.2.2.2.2.2.2.2.2.2.2.2.1,
        db.2.2.2.2.2.2.2.2.2.2.2.2.2.1, vPre8 i hi, fa.2.2.2.2.1, fa.2.2.2.2.2.2.1, hKey,
        ne_eq, not_false_eq_true] at hVL hQL h4L
      by_cases hEq : (Leg.read s (legPtrAt victim.dataPtr i)).rawBasis = raw
      all_goals rcases hSide with rfl | rfl
      all_goals rcases hLiqSide with hQ | hQ
      all_goals
        try have hR0 := hFlat0 hQ
        try rw [hR0, UInt64.toNat_zero] at hQL
        simp only [hEq, hQ, ↓reduceIte, show SIDE_FLAT ≠ SIDE_LONG by decide,
          show SIDE_SHORT ≠ SIDE_LONG by decide, and_true, and_false] at hVL hQL h4L
        rw [hM]
        omega,
    fun _ wq => by
      have hFlat0 : (Leg.read s4 (legPtrAt takeover.dataPtr j)).side = SIDE_FLAT →
          (Leg.read s4 (legPtrAt takeover.dataPtr j)).rawBasis = 0 := fun hfl => by
        rcases fa.2.2.2.2.2.2.2 with ⟨hEqS, hAct0⟩ | ⟨_, _, _, hr0, _, _⟩
        · rcases wq.1 j hj hAct0 with ⟨hO, _⟩ | ⟨_, hr0, _, _⟩
          · rw [← hEqS] at hO
            rcases hO with h1 | h2
            · exact absurd (hfl.symm.trans h1) (by decide)
            · exact absurd (hfl.symm.trans h2) (by decide)
          · exact hEqS.symm ▸ hr0
        · exact hr0
      have hM : (Market.read t mkt.dataPtr).rawBasisShort = (Market.read s mkt.dataPtr).rawBasisShort := by
        rw [fb.2.1, db.2.2.2.2.2.1, hM8, cb.2.2.2.2.2.1, sb.rawS, fa.2.2.1]
      have hVS := hVSum.2.1
      have hQS := hQSum.2.1
      rw [hFreeC.2.1] at hVS
      have h4S := hS4Slot.2.1
      simp only [slotShort, hVAct, hVMkt, hVSide, hQAct, hQMkt, hQSide, hQRaw,
        db.2.2.2.2.2.2.2.2.1, db.2.2.2.2.2.2.2.2.2.1, db.2.2.2.2.2.2.2.2.2.2.2.2.1,
        db.2.2.2.2.2.2.2.2.2.2.2.2.2.1, vPre8 i hi, fa.2.2.2.2.1, fa.2.2.2.2.2.2.1, hKey,
        ne_eq, not_false_eq_true] at hVS hQS h4S
      by_cases hEq : (Leg.read s (legPtrAt victim.dataPtr i)).rawBasis = raw
      all_goals rcases hSide with rfl | rfl
      all_goals rcases hLiqSide with hQ | hQ
      all_goals
        try have hR0 := hFlat0 hQ
        try rw [hR0, UInt64.toNat_zero] at hQS
        simp only [hEq, hQ, ↓reduceIte, show SIDE_FLAT ≠ SIDE_SHORT by decide,
          show SIDE_LONG ≠ SIDE_SHORT by decide, and_true, and_false] at hVS hQS h4S
        rw [hM]
        omega,
    fun _ _ => by
      have hMA : (Market.read t mkt.dataPtr).activeLegs.toNat +
          (if (Leg.read s (legPtrAt victim.dataPtr i)).rawBasis = raw then 1 else 0) =
          (Market.read s mkt.dataPtr).activeLegs.toNat +
          (if (Leg.read s4 (legPtrAt takeover.dataPtr j)).side = SIDE_FLAT then 1 else 0) := by
        have h1 := db.2.2.2.2.2.2.2.1
        rw [← fb.2.1, hM8, vPre8 i hi] at h1
        have h2 := cb.2.2.2.2.2.2.2.1
        rw [sb.actL, fa.2.2.1, sb.legSide] at h2
        omega
      have hVA := hVSum.2.2.1
      have hQA := hQSum.2.2.1
      rw [hFreeC.2.2.1] at hVA
      have h4A := hS4Slot.2.2.1
      simp only [slotActive, hVAct, hVMkt, hVSide, hQAct, hQMkt, hQSide,
        db.2.2.2.2.2.2.2.2.1, db.2.2.2.2.2.2.2.2.2.1, db.2.2.2.2.2.2.2.2.2.2.2.2.1,
        vPre8 i hi, fa.2.2.2.2.1, fa.2.2.2.2.2.2.1, hKey,
        ne_eq, not_false_eq_true] at hVA hQA h4A
      by_cases hEq : (Leg.read s (legPtrAt victim.dataPtr i)).rawBasis = raw
      all_goals rcases hSide with rfl | rfl
      all_goals rcases hLiqSide with hQ | hQ
      all_goals simp only [hEq, hQ, ↓reduceIte, show SIDE_LONG ≠ SIDE_FLAT by decide,
        show SIDE_SHORT ≠ SIDE_FLAT by decide, and_true, and_false,
        not_true_eq_false, not_false_eq_true] at hMA hVA hQA h4A
      all_goals omega,
    fun _ _ => by
      have hMP : (Market.read t mkt.dataPtr).totalPosPnl.toNat +
          (Leg.read s4 (legPtrAt takeover.dataPtr j)).posPnl.toNat =
          (Market.read s mkt.dataPtr).totalPosPnl.toNat +
          (Leg.read t (legPtrAt takeover.dataPtr j)).posPnl.toNat := by
        rw [fb.2.1, db.2.2.2.2.2.2.1, hM8, cb.2.2.2.2.2.2.1, qPost7 j hj, cb.2.2.2.2.2.2.2.2.2.2.2.1]
        have := fa.2.2.1 ▸ sb.pnl
        omega
      have ⟨hVP, hQP, h4P⟩ := And.intro hVSum.2.2.2 (And.intro hQSum.2.2.2 hS4Slot.2.2.2)
      rw [hFreeC.2.2.2] at hVP
      simp only [slotPosPnl, hVAct, hVMkt, hQAct, hQMkt, db.2.2.2.2.2.2.2.2.1,
        db.2.2.2.2.2.2.2.2.2.1, db.2.2.2.2.2.2.2.2.2.2.2.1, vPre8 i hi,
        fa.2.2.2.2.1, fa.2.2.2.2.2.2.1, hKey, and_self, ne_eq, not_false_eq_true, ↓reduceIte] at hVP hQP h4P
      omega⟩

end Percolator.Verify.TypedMarketBookT2Mode1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT2Mode1."
