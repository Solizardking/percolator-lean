import Percolator.Verify.AbstractResolveDebtBase
import Percolator.Verify.AbstractResolveDebtSettleNet
import LeanSVM.Verify.Hygiene
/-!
# `MktDebtOk` through `settleAndRefreshLeg`, derived from the exact Core spec (Issues #158, #171)

Every conjunct (`FrontedDebtInv`, `PotMutex`, `ResolvedOk`, frozen position fields, `entryK` resync,
exact uncovered debt) is pure algebra over `settleQ` / `settleRet` / `settleNet`. The compiled kernel
is consulted exactly once, through `settleAndRefreshLeg_exact`.
-/
namespace Percolator.Verify.AbstractResolveDebtSettle
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt AbstractResolveDebtBase
open AbstractExactCoreSpecSettleModel AbstractExactCoreSpecSettle AbstractExactCoreSpecSettleFrame
open AbstractResolveDebtSettleNet
export AbstractExactCoreSpecSettleFrame (MktPosFieldsEq LegPosFieldsEq)

/-- Resolved markets carry a sane payout ratio, no fronted debt, and no open basis. -/
def ResolvedOk (m : Market) : Prop :=
  m.status = STATUS_RESOLVED → m.resolvedNum.toNat ≤ m.resolvedDen.toNat ∧ m.insFronted = 0 ∧
    m.rawBasisLong = 0 ∧ m.rawBasisShort = 0

/-- `minU` against zero. -/
theorem minU_zero_right (c : UInt64) : minU c 0 = 0 := by
  apply UInt64.toNat_inj.mp
  rw [minU_toNat]
  exact Nat.min_zero _

/-- `PotMutex` survives the loser credit. -/
theorem creditMkt_potMutex {M : Market} (c : UInt64) (h : PotMutex M) : PotMutex (creditMkt M c) := by
  unfold PotMutex creditMkt
  dsimp only
  rcases h with h | h
  · unfold minU
    split
    · exact Or.inl (by rw [h, UInt64.sub_self, UInt64.add_zero])
    · exact Or.inr (UInt64.sub_self _)
  · exact Or.inr (by rw [h, minU_zero_right, UInt64.sub_zero])

/-- Loser credit keeps a zero `insFronted` at zero. -/
theorem creditMkt_insFronted_zero {M : Market} (c : UInt64) (h : M.insFronted = 0) :
    (creditMkt M c).insFronted = 0 := by
  show M.insFronted - minU c M.insFronted = 0
  rw [h, minU_zero_right, UInt64.sub_zero]

/-- `PotMutex` survives the firewall waterfall, and a zero `insFronted` stays zero. -/
theorem firewallQ_pot (q : Quad) (pp loss : UInt64) :
    (PotMutex q.mkt → PotMutex (firewallQ q pp loss).mkt) ∧
    (q.mkt.insFronted = 0 → (firewallQ q pp loss).mkt.insFronted = 0) := by
  exact ⟨fun h => creditMkt_potMutex _ (creditMkt_potMutex (M := { q.mkt with
      totalPosPnl := q.mkt.totalPosPnl - fwBurn pp loss,
      buffer := q.mkt.buffer - minU (fwShortfall q pp loss) q.mkt.buffer,
      cumBadDebtPaid := q.mkt.cumBadDebtPaid + minU (fwShortfall q pp loss) q.mkt.buffer }) _ h),
   fun h => creditMkt_insFronted_zero _ (creditMkt_insFronted_zero (M := { q.mkt with
      totalPosPnl := q.mkt.totalPosPnl - fwBurn pp loss,
      buffer := q.mkt.buffer - minU (fwShortfall q pp loss) q.mkt.buffer,
      cumBadDebtPaid := q.mkt.cumBadDebtPaid + minU (fwShortfall q pp loss) q.mkt.buffer }) _ h)⟩

/-- `PotMutex` survives winner realization, and off `ACTIVE` the market is untouched. -/
theorem winnerQ_pot (q : Quad) (pp : UInt64) :
    (PotMutex q.mkt → PotMutex (winnerQ q pp).mkt) ∧
    (q.mkt.status ≠ STATUS_ACTIVE → (winnerQ q pp).mkt = q.mkt) := by
  have hp0 : q.mkt.status ≠ STATUS_ACTIVE → winnerPath q.mkt pp = 0 := fun hne => by
    unfold winnerPath
    rw [ite_eq_left (Or.inr hne)]
  refine ⟨fun h => ?_, fun hne => ?_⟩
  · unfold winnerQ
    split
    · rename_i h1
      have hc : q.mkt.totalPosPnl.toNat ≤ q.mkt.realizedPool.toNat ∧ 0 < q.mkt.totalPosPnl.toNat := by
        unfold winnerPath at h1
        split at h1
        · exact absurd h1 (by decide)
        · split at h1
          · assumption
          · split at h1
            · exact absurd h1 (by decide)
            · exact absurd h1 (by decide)
      rcases h with h | h
      · rw [h] at hc
        exact absurd hc.1 (by
          have := hc.2
          simp only [UInt64.toNat_zero]
          omega)
      · exact Or.inr h
    · split
      · unfold PotMutex
        dsimp only
        unfold minU
        split
        · rename_i hlt
          rcases h with h | h
          · rw [h] at hlt
            exact absurd hlt UInt64.not_lt_zero
          · exact Or.inr (by rw [h, UInt64.sub_self, UInt64.add_zero])
        · exact Or.inl (UInt64.sub_self _)
      · exact h
  · unfold winnerQ
    rw [hp0 hne]
    rfl

/-- The pre-tail market keeps `PotMutex` and a zero `insFronted`. -/
theorem settlePre_pot (q : Quad) :
    (PotMutex q.mkt → PotMutex (settlePre q).1.mkt) ∧
    (q.mkt.insFronted = 0 → (settlePre q).1.mkt.insFronted = 0) := by
  refine settlePre_cases q (fun r => (PotMutex q.mkt → PotMutex r.1.mkt) ∧
      (q.mkt.insFronted = 0 → r.1.mkt.insFronted = 0)) (fun _ _ => ?_) (fun _ _ => ?_) (fun _ _ => ?_)
    (fun _ => ⟨id, id⟩)
  · have g := preGain_frame q (Specs.kSideOf q.mkt q.leg.side) (gainAt q (Specs.kSideOf q.mkt q.leg.side))
    unfold PotMutex
    rw [g.2.2.2.2.1, g.2.2.2.2.2]
    exact ⟨id, id⟩
  · have fl := flipMkt_mkt (fwShortfall q q.leg.posPnl (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side)))
      (firewallQ q q.leg.posPnl (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side))).mkt
    have fp := firewallQ_pot q q.leg.posPnl (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side))
    unfold PotMutex at fp ⊢
    rw [(preLoss_frame q _ _).1, fl.2.1, fl.2.2]
    exact fp
  · rw [(preFlat_frame q (Specs.kSideOf q.mkt q.leg.side)).1]
    exact ⟨id, id⟩

/-- `PotMutex` survives the full settlement. -/
theorem settleQ_potMutex (q : Quad) (cs : UInt64) (h : PotMutex q.mkt) : PotMutex (settleQ q cs).mkt := by
  exact (winnerQ_pot _ _).1 ((settlePre_pot q).1 h)

/-- A resolved market stays `ResolvedOk` through settlement. -/
theorem settleQ_resolvedOk (q : Quad) (cs : UInt64) (h : ResolvedOk q.mkt) : ResolvedOk (settleQ q cs).mkt := by
  intro hres
  have hpre := (settleQ_status q cs).2 hres
  obtain ⟨hnd, hins, hrl, hrs⟩ := h hpre
  have st := settleQ_mkt q cs
  have pre := settlePre_mkt q
  have hne : (settlePre q).1.mkt.status ≠ STATUS_ACTIVE := by
    rcases pre.2.1 with e | ⟨e, _⟩
    · rw [e, hpre]
      decide
    · rw [e]
      decide
  have hw : (settleQ q cs).mkt = (settlePre q).1.mkt := (winnerQ_pot _ _).2 hne
  refine ⟨?_, hw ▸ (settlePre_pot q).2 hins, st.1.2.2.2.2.2.2.2.1.trans hrl, st.1.2.2.2.2.2.2.2.2.trans hrs⟩
  rw [st.2.2.1, st.2.2.2]
  exact hnd

/-- A leg with zero closed-form loss has no uncovered debt. -/
theorem uncovered_zero_of_loss_zero {M : Market} {H : PortfolioHeader} {L : Leg}
    {ab : Bool} (hLoss0 : legLossNat M L = 0) :
    uncovered (0 : UInt64).toNat M.buffer.toNat = (if ab then legUncoveredDebt M H L else 0) := by
  cases ab
  · simp [uncovered]
  · simp [uncovered, legUncoveredDebt, hLoss0]

/-- The returned shortfall is exactly the deterministic uncovered debt (zero unless bankruptcy is allowed). -/
theorem settleRet_uncovered (q : Quad) {ab : Bool} (hab : settleRet q ≠ 0 → ab = true) :
    uncovered (settleRet q).toNat q.mkt.buffer.toNat =
      (if ab then legUncoveredDebt q.mkt q.hdr q.leg else 0) := by
  unfold settleRet at hab ⊢
  revert hab
  refine settlePre_cases q (fun r => (r.2.2 ≠ 0 → ab = true) →
    uncovered r.2.2.toNat q.mkt.buffer.toNat = (if ab then legUncoveredDebt q.mkt q.hdr q.leg else 0))
    (fun hc hg _ => ?_) (fun hc hl hab => ?_) (fun hc he _ => ?_) (fun hc _ => ?_)
  · rw [(preGain_frame q _ _).2.2.2.1]
    refine uncovered_zero_of_loss_zero ?_
    have hlt := UInt64.lt_iff_toNat_lt.mp hg
    have hk := kSideOf_toNat q.mkt q.leg.side
    unfold legLossNat
    exact ite_eq_left (Or.inr (Or.inr (by omega)))
  · rw [(preLoss_frame q _ _).2.2.2] at hab ⊢
    have hsf := fwShortfall_toNat q q.leg.posPnl (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side))
    rw [lossOf_toNat q hc hl] at hsf
    cases ab
    · have hz : fwShortfall q q.leg.posPnl (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side)) = 0 :=
        Classical.byContradiction fun hne => absurd (hab hne) (by decide)
      rw [hz]
      simp [uncovered]
    · simp only [↓reduceIte]
      unfold uncovered legUncoveredDebt
      omega
  · rw [(preFlat_frame q _).2.2.2]
    refine uncovered_zero_of_loss_zero ?_
    have hk := kSideOf_toNat q.mkt q.leg.side
    unfold legLossNat
    exact ite_eq_left (Or.inr (Or.inr (by
      rw [he]
      omega)))
  · refine uncovered_zero_of_loss_zero ?_
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and] at hc
    unfold legLossNat
    by_cases hf : q.leg.side = SIDE_FLAT
    · exact ite_eq_left (Or.inl hf)
    · exact ite_eq_left (Or.inr (Or.inl (u64_eq_zero_of_not_pos (hc hf))))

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
  intro M H L uDelta
  obtain ⟨hret, hab, c, hOther, hnet⟩ := settleAndRefreshLeg_exact pf hi slot ab ret rfl rfl rfl rfl room h
  have hU : uncovered ret.toNat M.buffer.toNat = uDelta :=
    hret ▸ settleRet_uncovered ⟨Dex.read s d, M, H, L⟩ (hret ▸ hab)
  have hDebt := settleQ_frontedDebt ⟨Dex.read s d, M, H, L⟩ slot validSide hnet ok.1
  rw [← hret, hU] at hDebt
  rw [c.rm, c.rl]
  have st := settleQ_mkt ⟨Dex.read s d, M, H, L⟩ slot
  have lp := settleQ_legPos ⟨Dex.read s d, M, H, L⟩ slot
  have mp := st.1
  have hSideEq (sd : UInt8) : sideRaw sd [(settleQ ⟨Dex.read s d, M, H, L⟩ slot).leg] = sideRaw sd [L] := by
    simp only [sideRaw, PureChainInvariants.sumBy, List.filter_cons, List.filter_nil, lp.2.2.2.1]
    split
    · simp [lp.2.2.2.2]
    · rfl
  have hApp (sd : UInt8) : sideRaw sd (xs ++ [(settleQ ⟨Dex.read s d, M, H, L⟩ slot).leg] ++ ys) =
      sideRaw sd (xs ++ [L] ++ ys) := by
    have e := hSideEq sd
    simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append] at e ⊢
    rw [e]
  refine ⟨hU, ⟨hDebt, settleQ_potMutex _ slot ok.2.1, settleQ_resolvedOk _ slot ok.2.2.1, fun hst => ?_, ?_, ?_,
    ?_, ?_⟩, mp, (settleQ_status _ slot).1, lp, settleQ_entryK _ slot, hOther⟩
  · rw [mp.2.2.2.2.2.1, mp.2.2.2.2.2.2.1]
    exact ok.2.2.2.1 ((settleQ_status _ slot).1 hst)
  · rw [mp.2.2.2.2.2.1, mp.2.2.2.2.2.2.2.1]
    exact ok.2.2.2.2.1
  · rw [mp.2.2.2.2.2.2.1, mp.2.2.2.2.2.2.2.2]
    exact ok.2.2.2.2.2.1
  · rw [mp.2.2.2.2.2.2.2.1, hApp]
    exact ok.2.2.2.2.2.2.1
  · rw [mp.2.2.2.2.2.2.2.2, hApp]
    exact ok.2.2.2.2.2.2.2

end Percolator.Verify.AbstractResolveDebtSettle

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtSettle."
