import Percolator.Verify.TypedResolveDebtKernelsA
import LeanSVM.Verify.Hygiene
/-! Split helper for `TypedResolveDebtKernels` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtKernels0
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt TypedResolveDebtBase
open TypedResolveDebtKernelsA
theorem uncovered_zero_of_loss_zero {M : Market} {H : PortfolioHeader} {L : Leg}
    {ab : Bool} (hLoss0 : legLossNat M L = 0) :
    uncovered (0 : UInt64).toNat M.buffer.toNat = (if ab then legUncoveredDebt M H L else 0) := by
  cases ab
  · simp [uncovered]
  · simp [uncovered, legUncoveredDebt, hLoss0]

/-- Master kernel lemma for `settleAndRefreshLeg`: exact deterministic uncovered debt,
    exact `MktDebtOk` preservation, settled post-state, and full frame preservation. -/
theorem settleAndRefreshLeg_debt_step {d m p : Ptr} {idx slot ret : UInt64} {ab : Bool}
    {s t : SvmState} {xs ys : List Leg} {U : Nat} (pf : PFrame d m p) (hi : idx.toNat < 8)
    (room : StackRoom s 56)
    (validSide : (Leg.read s (legPtrAt p idx)).side = SIDE_LONG ∨
      (Leg.read s (legPtrAt p idx)).side = SIDE_SHORT ∨ (Leg.read s (legPtrAt p idx)).side = SIDE_FLAT)
    (h : settleAndRefreshLeg d m p idx slot ab s = .ok ret t)
    (ok : MktDebtOk (Market.read s m) (xs ++ [Leg.read s (legPtrAt p idx)] ++ ys) U) :
    let M := Market.read s m
    let H := PortfolioHeader.read s p
    let L := Leg.read s (legPtrAt p idx)
    let uDelta := if ab then legUncoveredDebt M H L else 0
    uncovered ret.toNat M.buffer.toNat = uDelta ∧
    MktDebtOk (Market.read t m) (xs ++ [Leg.read t (legPtrAt p idx)] ++ ys)
      (U + uDelta + refreshSatExcess M L) ∧
    MktPosFieldsEq M (Market.read t m) ∧
    ((Market.read t m).status = STATUS_ACTIVE → M.status = STATUS_ACTIVE) ∧
    LegPosFieldsEq L (Leg.read t (legPtrAt p idx)) ∧
    ((Leg.read t (legPtrAt p idx)).side ≠ SIDE_FLAT → 0 < (Leg.read t (legPtrAt p idx)).rawBasis.toNat →
      (Leg.read t (legPtrAt p idx)).entryK.toNat =
        TypedChainComposition.kSideOf (Market.read t m) (Leg.read t (legPtrAt p idx)).side) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ idx → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨firewall, winner⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p idx ab
  have hOther := (settleAndRefreshLeg_spec pf hi slot ab s t ret rfl rfl rfl rfl room firewall winner h).2.2
  have hDebt := compiled_settleAndRefreshLeg_preserves_debt pf hi room firewall winner validSide h ok.1
  let M := Market.read s m
  let H := PortfolioHeader.read s p
  let L := Leg.read s (legPtrAt p idx)
  have hCov : uncovered ret.toNat M.buffer.toNat = (if ab then legUncoveredDebt M H L else 0) ∧
      PotMutex (Market.read t m) ∧ ResolvedOk (Market.read t m) ∧
      ((Market.read t m).status = STATUS_ACTIVE → (Market.read s m).status = STATUS_ACTIVE) ∧
      MktPosFieldsEq M (Market.read t m) ∧ LegPosFieldsEq L (Leg.read t (legPtrAt p idx)) ∧
      ((Leg.read t (legPtrAt p idx)).side ≠ SIDE_FLAT → 0 < (Leg.read t (legPtrAt p idx)).rawBasis.toNat →
        (Leg.read t (legPtrAt p idx)).entryK.toNat =
          TypedChainComposition.kSideOf (Market.read t m) (Leg.read t (legPtrAt p idx)).side) := by
    have f := pf.leg hi
    have c : Ctx s s d m p (legPtrAt p idx) (Dex.read s d) M H L := Ctx.init
    have hOrig := h
    unfold settleAndRefreshLeg at h
    ctx_peel h
    by_cases hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
    · simp only [hc, ↓reduceIte] at h
      ctx_peel h
      generalize hks : s.readU64
        (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) = ks at h
      have mark : ks.toNat = TypedChainComposition.kSideOf M L.side := by
        rw [← hks, debt_kSide_read]
        exact debt_kSide_nat _ _
      by_cases hg : ks > L.entryK
      · simp only [hg, ↓reduceIte] at h
        have hlt := UInt64.lt_iff_toNat_lt.mp hg
        bdn rg sA hk1
        obtain ⟨_, hstep⟩ := mulDiv64Sat_spec (by decide) (room.mono (by decide)) hk1
        have c := c.stackOnly f hstep.2.1
        bdn pn sB hk2
        obtain ⟨_, hspB, _, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
        have pmB : PotMutex (Market.read sB m) := by
          unfold PotMutex
          rw [cB.rm]
          exact ok.2.1
        have resB : ResolvedOk (Market.read sB m) := by
          intro hst
          rw [cB.rm] at hst ⊢
          exact ok.2.2.1 hst
        have fin := finK_fields pf hi ((StackStep.of_sp hstep.1 hspB).room_after (room.mono (by decide)))
          winner h pmB resB
        have hPosB : MktPosFieldsEq M (Market.read t m) := by
          have h1 : MktPosFieldsEq M (Market.read sB m) := by
            unfold MktPosFieldsEq
            rw [cB.rm]
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact h1.trans fin.2.2.2.1
        have hStB : (Market.read t m).status = STATUS_ACTIVE → M.status = STATUS_ACTIVE := by
          intro hst
          have h1 := fin.2.2.2.2.1 ▸ hst
          rw [cB.rm] at h1
          exact h1
        have hLegB : LegPosFieldsEq L (Leg.read t (legPtrAt p idx)) := by
          have h1 : LegPosFieldsEq L (Leg.read sB (legPtrAt p idx)) := by
            rw [cB.rl]
            exact LegPosFieldsEq.refl _
          exact h1.trans fin.2.2.2.2.2.1
        refine ⟨?_, fin.2.1, fin.2.2.1, hStB, hPosB, hLegB, ?_⟩
        · have hLoss0 : legLossNat M L = 0 := by
            unfold legLossNat
            exact ite_eq_left (Or.inr (Or.inr (by omega)))
          rw [fin.1]
          exact uncovered_zero_of_loss_zero hLoss0
        · intro _ _
          rw [fin.2.2.2.2.2.2, mark, hLegB.2.2.2.1]
          simp only [TypedChainComposition.kSideOf, hPosB.2.2.2.1, hPosB.2.2.2.2.1]
      · simp only [hg, ↓reduceIte] at h
        by_cases hl : L.entryK > ks
        · simp only [hl, ↓reduceIte] at h
          have hgt := UInt64.lt_iff_toNat_lt.mp hl
          bdn loss sA hk1
          obtain ⟨hVal, hstep⟩ := mulDiv64CeilSat_spec (by decide) (room.mono (by decide)) hk1
          have c := c.stackOnly f hstep.2.1
          bdn x sB hk2
          have fw := firewall_shortfall_and_inv f hk2 (c.rm ▸ ok.2.1) (c.rm ▸ ok.2.2.1)
          rw [c.rm, c.rh, c.rl] at fw
          have roomB : StackRoom sB 48 :=
            (StackStep.of_sp hstep.1 (firewall _ _ _ _ _ hk2)).room_after (room.mono (by decide))
          have hDiff : (L.entryK - ks).toNat = L.entryK.toNat - TypedChainComposition.kSideOf M L.side := by
            rw [u64_sub_toNat (by omega), mark]
          have hLossEq : loss.toNat = legLossNat M L := by
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
            have hActive : ¬ (L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨
                L.entryK.toNat ≤ TypedChainComposition.kSideOf M L.side) := by
              intro hBad
              rcases hBad with h1 | h2 | h3
              · exact hc.1 h1
              · exact (UInt64.pos_iff_ne_zero.mp hc.2) h2
              · omega
            unfold legLossNat
            rw [ite_eq_right hActive, hVal, hDiff]
            rfl
          have close {sa : SvmState} (spa : StackRoom sa 48)
              (pmA : PotMutex (Market.read sa m)) (resA : ResolvedOk (Market.read sa m))
              (actA : (Market.read sa m).status = STATUS_ACTIVE → M.status = STATUS_ACTIVE)
              (posA : MktPosFieldsEq M (Market.read sa m))
              (legA : LegPosFieldsEq L (Leg.read sa (legPtrAt p idx)))
              (ha : finK d m p idx slot ks x.1 x.2 sa = .ok ret t) :
              uncovered ret.toNat M.buffer.toNat = (if ab then legUncoveredDebt M H L else 0) ∧
              PotMutex (Market.read t m) ∧ ResolvedOk (Market.read t m) ∧
              ((Market.read t m).status = STATUS_ACTIVE → M.status = STATUS_ACTIVE) ∧
              MktPosFieldsEq M (Market.read t m) ∧ LegPosFieldsEq L (Leg.read t (legPtrAt p idx)) ∧
              ((Leg.read t (legPtrAt p idx)).side ≠ SIDE_FLAT →
                0 < (Leg.read t (legPtrAt p idx)).rawBasis.toNat →
                (Leg.read t (legPtrAt p idx)).entryK.toNat =
                  TypedChainComposition.kSideOf (Market.read t m) (Leg.read t (legPtrAt p idx)).side) := by
            have fin := finK_fields pf hi spa winner ha pmA resA
            have hPos := posA.trans fin.2.2.2.1
            have hLeg := legA.trans fin.2.2.2.2.2.1
            refine ⟨?_, fin.2.1, fin.2.2.1, fun hst => actA (fin.2.2.2.2.1 ▸ hst), hPos, hLeg, ?_⟩
            · cases ab
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hZero : ret = 0 := by
                  by_cases hz : ret = 0
                  · exact hz
                  · have hImp := (settleAndRefreshLeg_spec pf hi slot false s t ret rfl rfl rfl rfl
                      room firewall winner hOrig).2.1 hz
                    cases hImp
                simp [uncovered, hZero]
              · simp only [↓reduceIte, uncovered, legUncoveredDebt, fin.1, fw.1, ← hLossEq]
                omega
            · intro _ _
              rw [fin.2.2.2.2.2.2, mark, hLeg.2.2.2.1]
              simp only [TypedChainComposition.kSideOf, hPos.2.2.2.1, hPos.2.2.2.2.1]
          by_cases hs : x.2 > 0
          · simp only [hs, ↓reduceIte] at h
            have c := (Ctx.init : Ctx sB sB d m p (legPtrAt p idx) _ _ _ _)
            ctx_peel h
            split at h
            · bdn _ sC hk
              obtain ⟨rSt, wSt⟩ := Market.read_after_set_status _ _ _ _ f.vm hk
              have c := c.wM f (by decide) (by decide) rSt wSt
              have hPmB : PotMutex (Market.read sC m) := by
                unfold PotMutex
                rw [c.rm]
                exact fw.2.1
              have hResB : ResolvedOk (Market.read sC m) := by
                intro hst
                rw [c.rm] at hst
                dsimp only at hst
                exact absurd hst (by decide)
              have hActB : (Market.read sC m).status = STATUS_ACTIVE → M.status = STATUS_ACTIVE := by
                intro hst
                rw [c.rm] at hst
                dsimp only at hst
                exact absurd hst (by decide)
              have hPosB : MktPosFieldsEq M (Market.read sC m) := by
                unfold MktPosFieldsEq
                rw [c.rm]
                exact fw.2.2.2.1
              have hLegB : LegPosFieldsEq L (Leg.read sC (legPtrAt p idx)) := by
                rw [c.rl]
                exact fw.2.2.2.2.2.1
              exact close (StackRoom.of_sp_eq roomB (storeU8_sp hk)) hPmB hResB hActB hPosB hLegB h
            · exact close roomB fw.2.1 fw.2.2.1 (fun hst => fw.2.2.2.2.1 ▸ hst)
                fw.2.2.2.1 fw.2.2.2.2.2.1 h
          · simp only [hs, ↓reduceIte] at h
            exact close roomB fw.2.1 fw.2.2.1 (fun hst => fw.2.2.2.2.1 ▸ hst)
              fw.2.2.2.1 fw.2.2.2.2.2.1 h
        · simp only [hl, ↓reduceIte] at h
          have hEq : ks = L.entryK := by
            apply UInt64.toNat_inj.mp
            have ng : ¬ L.entryK.toNat < ks.toNat := fun hh => hg (UInt64.lt_iff_toNat_lt.mpr hh)
            have nl : ¬ ks.toNat < L.entryK.toNat := fun hh => hl (UInt64.lt_iff_toNat_lt.mpr hh)
            omega
          have fin := finK_fields pf hi (room.mono (by decide)) winner h ok.2.1 ok.2.2.1
          refine ⟨?_, fin.2.1, fin.2.2.1, fun hst => fin.2.2.2.2.1 ▸ hst, fin.2.2.2.1, fin.2.2.2.2.2.1, ?_⟩
          · have hLoss0 : legLossNat M L = 0 := by
              unfold legLossNat
              have hLe : L.entryK.toNat ≤ TypedChainComposition.kSideOf M L.side := by
                rw [← mark, hEq]
                exact Nat.le_refl _
              exact ite_eq_left (Or.inr (Or.inr hLe))
            rw [fin.1]
            exact uncovered_zero_of_loss_zero hLoss0
          · intro _ _
            rw [fin.2.2.2.2.2.2, mark, fin.2.2.2.2.2.1.2.2.2.1]
            simp only [TypedChainComposition.kSideOf, fin.2.2.2.1.2.2.2.1, fin.2.2.2.1.2.2.2.2.1]
            rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      change tailK d m p idx slot L.posPnl 0 s = .ok ret t at h
      have fin := tailK_fields pf hi (room.mono (by decide)) winner h ok.2.1 ok.2.2.1
      have hFlat : L.side = SIDE_FLAT ∨ L.rawBasis = 0 := by
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
        by_cases hf : L.side = SIDE_FLAT
        · exact Or.inl hf
        · exact Or.inr (u64_eq_zero_of_not_pos fun hp => hc ⟨hf, hp⟩)
      refine ⟨?_, fin.2.1, fin.2.2.1, fun hst => fin.2.2.2.2.1 ▸ hst, fin.2.2.2.1, fin.2.2.2.2.2.1, ?_⟩
      · have hLoss0 : legLossNat M L = 0 := by
          unfold legLossNat
          rcases hFlat with hf | hr
          · exact ite_eq_left (Or.inl hf)
          · exact ite_eq_left (Or.inr (Or.inl hr))
        rw [fin.1]
        exact uncovered_zero_of_loss_zero hLoss0
      · intro hSide hRaw
        rw [fin.2.2.2.2.2.1.2.2.2.1] at hSide
        rw [fin.2.2.2.2.2.1.2.2.2.2] at hRaw
        rcases hFlat with hf | hr
        · exact (hSide hf).elim
        · change 0 < L.rawBasis.toNat at hRaw
          rw [hr] at hRaw
          exact absurd hRaw (by decide)
  have hSideEq (sd : UInt8) : sideRaw sd [Leg.read t (legPtrAt p idx)] = sideRaw sd [L] := by
    simp only [sideRaw, PureChainInvariants.sumBy, List.filter_cons, List.filter_nil,
      hCov.2.2.2.2.2.1.2.2.2.1]
    split
    · simp [hCov.2.2.2.2.2.1.2.2.2.2]
    · rfl
  have hRawL : (Market.read t m).rawBasisLong.toNat =
      sideRaw SIDE_LONG (xs ++ [Leg.read t (legPtrAt p idx)] ++ ys) := by
    rw [hCov.2.2.2.2.1.2.2.2.2.2.2.2.1, ok.2.2.2.2.2.2.1]
    simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
    have e := hSideEq SIDE_LONG
    unfold sideRaw PureChainInvariants.sumBy at e
    rw [e]
  have hRawS : (Market.read t m).rawBasisShort.toNat =
      sideRaw SIDE_SHORT (xs ++ [Leg.read t (legPtrAt p idx)] ++ ys) := by
    rw [hCov.2.2.2.2.1.2.2.2.2.2.2.2.2, ok.2.2.2.2.2.2.2]
    simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
    have e := hSideEq SIDE_SHORT
    unfold sideRaw PureChainInvariants.sumBy at e
    rw [e]
  refine ⟨hCov.1, ⟨hCov.1 ▸ hDebt, hCov.2.1, hCov.2.2.1,
    fun hst => by
      rw [hCov.2.2.2.2.1.2.2.2.2.2.1, hCov.2.2.2.2.1.2.2.2.2.2.2.1]
      exact ok.2.2.2.1 (hCov.2.2.2.1 hst),
    by
      rw [hCov.2.2.2.2.1.2.2.2.2.2.1, hCov.2.2.2.2.1.2.2.2.2.2.2.2.1]
      exact ok.2.2.2.2.1,
    by
      rw [hCov.2.2.2.2.1.2.2.2.2.2.2.1, hCov.2.2.2.2.1.2.2.2.2.2.2.2.2]
      exact ok.2.2.2.2.2.1,
    hRawL, hRawS⟩, hCov.2.2.2.2.1, hCov.2.2.2.1, hCov.2.2.2.2.2.1, hCov.2.2.2.2.2.2, hOther⟩

#print axioms settleAndRefreshLeg_debt_step
end Percolator.Verify.TypedResolveDebtKernels0
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtKernels0."
