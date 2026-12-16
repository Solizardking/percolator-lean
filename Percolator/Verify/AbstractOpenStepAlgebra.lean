import Percolator.Verify.AbstractOpenStepDefs
import Percolator.Verify.AbstractExactCoreSpecTradeModesNat

/-!
# Equity algebra of the exact `Trade` record primitives

`SideTail` is the per-portfolio equity summary of a `tradeCore` tail (everything after the two
settles): an exec-spread `SpreadDelta`, a fee, and conservation of capital plus locked margin across
the margin sync. This leaf proves it for the record primitives (spread, fee blocks, credit, debit and
`freeLegIfEmpty`) together with the leg field summaries `Credited` / `Debited`. No `SvmState` appears.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOpenStepAlgebra

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.AbstractOpenStepDefs
open Percolator.Verify.AbstractOpenOwnerMatcherDefs
open Percolator.Verify.AbstractExactCoreSpecTradeLeg Percolator.Verify.AbstractExactCoreSpecTradeState
open Percolator.Verify.AbstractExactCoreSpecTradeModel Percolator.Verify.AbstractExactCoreSpecTradeAlgebra
open Percolator.Verify.AbstractExactCoreSpecTradePrims Percolator.Verify.AbstractExactCoreSpecTradeFee
open Percolator.Verify.AbstractExactCoreSpecTradeOpen Percolator.Verify.AbstractExactCoreSpecTradeModesAlgebra
open Percolator.Verify.AbstractExactCoreSpecTradeModesNat
open Percolator.Verify.AbstractReduceOnlyCoreHelpers (debitedLeg debitedMkt)

/-- The compiled spread clamp as `applyExecSpread_clamp_band` exports it. -/
def Band (M : Market) (px : UInt64) : Prop :=
  px = 0 ∨ px = M.markPrice ∨
    (if px > M.markPrice then px - M.markPrice else M.markPrice - px).toNat ≤
      M.markPrice.toNat * (M.imBps - M.mmBps).toNat / BPS_DEN.toNat

/-- Equity summary of a trade tail on one portfolio `(H, L) → (H', L')`: up to the paid `fee`, both
    `capital + totalLockedMm` and `capital + lockedMm` move by one exec-spread `SpreadDelta`, and the
    traded leg keeps its `posPnl`. -/
def SideTail (M : Market) (qty px : UInt64) (cl : Bool) (fee : Nat) (H H' : PortfolioHeader)
    (L L' : Leg) : Prop :=
  L'.posPnl = L.posPnl ∧
  SpreadDelta M qty px cl (H.capital.toNat + H.totalLockedMm.toNat)
    (H'.capital.toNat + H'.totalLockedMm.toNat + fee) ∧
  SpreadDelta M qty px cl (H.capital.toNat + L.lockedMm.toNat) (H'.capital.toNat + L'.lockedMm.toNat + fee)

/-- Stage form of `SideTail`: a sync to capital `c`, a spread `c → c'`, then fee and sync. -/
theorem SideTail.intro {M : Market} {qty px : UInt64} {cl : Bool} {fee c c' tP tL : Nat}
    {H H' : PortfolioHeader} {L L' : Leg} (pnl : L'.posPnl = L.posPnl)
    (spr : ∀ X, SpreadDelta M qty px cl (c + X) (c' + X))
    (preP : c + tP = H.capital.toNat + H.totalLockedMm.toNat)
    (preL : c + tL = H.capital.toNat + L.lockedMm.toNat)
    (postP : H'.capital.toNat + H'.totalLockedMm.toNat + fee = c' + tP)
    (postL : H'.capital.toNat + L'.lockedMm.toNat + fee = c' + tL) : SideTail M qty px cl fee H H' L L' :=
  ⟨pnl, preP ▸ postP ▸ spr tP, preL ▸ postL ▸ spr tL⟩

theorem SpreadDelta.add {M : Market} {qty px : UInt64} {cl : Bool} {a b : Nat}
    (h : SpreadDelta M qty px cl a b) (X : Nat) : SpreadDelta M qty px cl (a + X) (b + X) :=
  ⟨fun e => by rw [h.1 e], fun ne => ⟨(h.2 ne).1, (h.2 ne).2.elim (fun e => Or.inl (by omega))
    fun e => Or.inr (by omega)⟩⟩

theorem dist_eq (px mark : UInt64) :
    (if px > mark then px - mark else mark - px).toNat = priceDistance px mark := by
  unfold priceDistance
  by_cases h : px > mark
  · have lt := UInt64.lt_iff_toNat_lt.mp h
    rw [ite_eq_left h, ite_eq_right (by omega), u64_sub_toNat (by omega)]
  · have le : px.toNat ≤ mark.toNat := Nat.le_of_not_lt fun c => h (UInt64.lt_iff_toNat_lt.mpr c)
    rw [ite_eq_right h, ite_eq_left le, u64_sub_toNat le]

/-- The spread moves exactly `spreadNat` between the two capitals, in one of the two directions. -/
theorem spread_caps {T : TradeState} {qty px : UInt64} (ok : SpreadOk T qty px) :
    ((spreadModel T qty px).hdrL.capital.toNat + spreadNat T.mkt qty px = T.hdrL.capital.toNat ∧
      (spreadModel T qty px).hdrS.capital.toNat = T.hdrS.capital.toNat + spreadNat T.mkt qty px) ∨
    ((spreadModel T qty px).hdrL.capital.toNat = T.hdrL.capital.toNat + spreadNat T.mkt qty px ∧
      (spreadModel T qty px).hdrS.capital.toNat + spreadNat T.mkt qty px = T.hdrS.capital.toNat) := by
  unfold SpreadOk at ok
  obtain ⟨amt, ok⟩ := ok
  rw [← amt]
  unfold spreadModel payLS paySL
  generalize spreadAmt T.mkt qty px = a at ok ⊢
  by_cases hgt : px > T.mkt.markPrice
  · simp only [hgt, ↓reduceIte] at ok ⊢
    by_cases hz : a = 0
    · simp only [hz, ↓reduceIte]
      exact Or.inl ⟨rfl, rfl⟩
    · simp only [hz, ↓reduceIte]
      have le := UInt64.le_iff_toNat_le.mp ok.1
      rw [u64_sub_toNat le, u64_add_toNat ok.2]
      exact Or.inl ⟨by omega, rfl⟩
  · simp only [hgt, ↓reduceIte] at ok ⊢
    by_cases hz : a = 0
    · simp only [hz, ↓reduceIte]
      exact Or.inl ⟨rfl, rfl⟩
    · simp only [hz, ↓reduceIte]
      have le := UInt64.le_iff_toNat_le.mp ok.1
      rw [u64_sub_toNat le, u64_add_toNat ok.2]
      exact Or.inr ⟨rfl, by omega⟩

/-- The exec spread as a `SpreadDelta` on both capitals (plus any untouched summand `X`). -/
theorem spread_delta {T : TradeState} {qty px : UInt64} {cl : Bool} (ok : SpreadOk T qty px)
    (band : cl = true → Band T.mkt px) (X : Nat) :
    SpreadDelta T.mkt qty px cl (T.hdrL.capital.toNat + X) ((spreadModel T qty px).hdrL.capital.toNat + X) ∧
    SpreadDelta T.mkt qty px cl (T.hdrS.capital.toNat + X) ((spreadModel T qty px).hdrS.capital.toNat + X) := by
  have caps := spread_caps ok
  have bnd : px ≠ 0 ∧ px ≠ T.mkt.markPrice → cl = true → priceDistance px T.mkt.markPrice ≤
      T.mkt.markPrice.toNat * (T.mkt.imBps - T.mkt.mmBps).toNat / BPS_DEN.toNat := fun ne c => by
    rw [← dist_eq]
    exact (band c).elim (fun e => absurd e ne.1) fun r => r.elim (fun e => absurd e ne.2) id
  have z0 : px = 0 ∨ px = T.mkt.markPrice → spreadNat T.mkt qty px = 0 := fun e => by
    unfold spreadNat
    rw [ite_eq_left e]
  have z1 : px ≠ 0 ∧ px ≠ T.mkt.markPrice → spreadNat T.mkt qty px =
      (qty.toNat * priceDistance px T.mkt.markPrice + POS_SCALE.toNat - 1) / POS_SCALE.toNat := fun ne => by
    unfold spreadNat
    rw [ite_eq_right (not_or.mpr ne), dist_eq]
  unfold SpreadDelta
  refine ⟨⟨fun e => ?_, fun ne => ⟨bnd ne, ?_⟩⟩, fun e => ?_, fun ne => ⟨bnd ne, ?_⟩⟩
  · have z := z0 e
    omega
  · dsimp only
    rw [← z1 ne]
    omega
  · have z := z0 e
    omega
  · dsimp only
    rw [← z1 ne]
    omega

/-- The spread touches only the two capitals. -/
theorem spread_locked (T : TradeState) (qty px : UInt64) :
    (spreadModel T qty px).hdrL.totalLockedMm = T.hdrL.totalLockedMm ∧
    (spreadModel T qty px).hdrS.totalLockedMm = T.hdrS.totalLockedMm := by
  unfold spreadModel payLS paySL
  split
  all_goals
    split
    all_goals exact ⟨rfl, rfl⟩

theorem feeVal_toNat {M : Market} {qty : UInt64}
    (e : (feeVal M qty).toNat = marginReqNat qty.toNat M.markPrice.toNat M.tradeFeeBps.toNat) :
    (feeVal M qty).toNat = tradeFeeNat qty M.markPrice M.tradeFeeBps := by
  rw [e]
  unfold marginReqNat tradeFeeNat
  by_cases q : qty = 0
  · subst q
    rfl
  · have q' : qty.toNat ≠ 0 := fun c => q (UInt64.toNat_inj.mp c)
    rw [ite_eq_right q, ite_eq_right q']
    rfl

/-- The mode 0 fee block debits `feeVal` from both capitals and nothing else on the headers. -/
theorem feeBoth_hdr (T : TradeState) (fee qty px oiRef : UInt64)
    (ok : fee > 0 → fee ≤ T.hdrL.capital ∧ fee ≤ T.hdrS.capital) :
    (feeBoth T fee qty px oiRef).hdrL.capital.toNat + fee.toNat = T.hdrL.capital.toNat ∧
    (feeBoth T fee qty px oiRef).hdrS.capital.toNat + fee.toNat = T.hdrS.capital.toNat ∧
    (feeBoth T fee qty px oiRef).hdrL.totalLockedMm = T.hdrL.totalLockedMm ∧
    (feeBoth T fee qty px oiRef).hdrS.totalLockedMm = T.hdrS.totalLockedMm := by
  unfold feeBoth feeCredited
  by_cases h : fee > 0
  · obtain ⟨a, b⟩ := ok h
    rw [ite_eq_left h]
    refine ⟨?_, ?_, rfl, rfl⟩
    · show (T.hdrL.capital - fee).toNat + fee.toNat = _
      rw [u64_sub_toNat (UInt64.le_iff_toNat_le.mp a)]
      exact Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp a)
    · show (T.hdrS.capital - fee).toNat + fee.toNat = _
      rw [u64_sub_toNat (UInt64.le_iff_toNat_le.mp b)]
      exact Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp b)
  · rw [ite_eq_right h]
    have z : fee.toNat = 0 := Nat.eq_zero_of_not_pos fun c => h (UInt64.lt_iff_toNat_lt.mpr c)
    rw [z]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The mode 2 / 3 fee block debits the fee from the buyer capital and nothing else on its header. -/
theorem feeBuyer_hdr (T : TradeState) (fee qty px oiRef : UInt64) (ok : fee > 0 → fee ≤ T.hdrS.capital) :
    (feeBuyer T fee qty px oiRef).hdrS.capital.toNat + fee.toNat = T.hdrS.capital.toNat ∧
    (feeBuyer T fee qty px oiRef).hdrS.totalLockedMm = T.hdrS.totalLockedMm := by
  unfold feeBuyer feeCredited
  by_cases h : fee > 0
  · have a := UInt64.le_iff_toNat_le.mp (ok h)
    rw [ite_eq_left h]
    refine ⟨?_, rfl⟩
    show (T.hdrS.capital - fee).toNat + fee.toNat = _
    rw [u64_sub_toNat a]
    exact Nat.sub_add_cancel a
  · rw [ite_eq_right h]
    have z : fee.toNat = 0 := Nat.eq_zero_of_not_pos fun c => h (UInt64.lt_iff_toNat_lt.mpr c)
    rw [z]
    exact ⟨rfl, rfl⟩

/-- The two equity sums a margin sync conserves. -/
theorem sync_sums {M : Market} {H : PortfolioHeader} {L : Leg} (cur : UInt64) (lock : SyncLock M H L) :
    (syncHdr M H L).capital.toNat + (syncHdr M H L).totalLockedMm.toNat =
      H.capital.toNat + H.totalLockedMm.toNat ∧
    (syncHdr M H L).capital.toNat + (syncLeg M H L cur).lockedMm.toNat =
      H.capital.toNat + L.lockedMm.toNat := by
  obtain ⟨a, b⟩ := syncHdr_capital_conserved M H L cur lock
  omega

/-- Spread `H0 → H1`, fee `H1 → H2`, then the margin sync of a credit of leg `L = L0`. -/
theorem SideTail.credit {M M' Mc : Market} {qty px raw : UInt64} {cl : Bool} {fee : Nat} {side : UInt8}
    {H0 H1 H2 : PortfolioHeader} {L0 L : Leg} (cur : UInt64) (e : L = L0)
    (spr : ∀ X, SpreadDelta M qty px cl (H0.capital.toNat + X) (H1.capital.toNat + X))
    (t1 : H1.totalLockedMm = H0.totalLockedMm) (pay : H2.capital.toNat + fee = H1.capital.toNat)
    (t2 : H2.totalLockedMm = H1.totalLockedMm) (lock : SyncLock M' H2 (creditedRaw Mc L side raw)) :
    SideTail M qty px cl fee H0 (syncHdr M' H2 (creditedRaw Mc L side raw)) L0
      (syncLeg M' H2 (creditedRaw Mc L side raw) cur) := by
  subst e
  obtain ⟨a, b⟩ := sync_sums cur lock
  have c := creditedRaw_frame Mc L side raw
  rw [c.2.2.2.2.1] at b
  rw [t2, t1] at a
  exact SideTail.intro c.1 spr rfl rfl (by omega) (by omega)

/-- Field summary of a credited leg `L → L'` against the `K` indices of market `K`. -/
def Credited (K : Market) (L L' : Leg) (side : UInt8) : Prop :=
  L'.active = L.active ∧ L'.marketId = L.marketId ∧
  (L.side = SIDE_FLAT → L'.side = side ∧ L'.entryK = if side = SIDE_LONG then K.kLong else K.kShort) ∧
  (L.side ≠ SIDE_FLAT → L'.side = L.side ∧ L'.entryK = L.entryK) ∧ (L'.rawBasis = 0 → L'.side = SIDE_FLAT)

theorem credited_of {K M M' : Market} {H : PortfolioHeader} {L0 L : Leg} {side : UInt8} {r : UInt64}
    (cur : UInt64) (e : L = L0) (kL : M.kLong = K.kLong) (kS : M.kShort = K.kShort)
    (hside : side ≠ SIDE_FLAT) (hne : L.rawBasis + r ≠ 0) :
    Credited K L0 (syncLeg M' H (creditedRaw M L side r) cur) side := by
  subst e
  have fr := syncLeg_frame M' H (creditedRaw M L side r) cur
  have cf := creditedRaw_frame M L side r
  refine ⟨fr.2.2.2.2.1.trans cf.2.1, fr.2.2.2.2.2.2.trans cf.2.2.2.1, fun fl => ?_, fun nf => ?_,
    (credited_side_wf M M' H L side r cur hside hne).mpr⟩
  · rw [fr.1, fr.2.2.1, creditedRaw_side, creditedRaw_entryK, ite_eq_left fl, ite_eq_left fl, kL, kS]
    exact ⟨rfl, rfl⟩
  · rw [fr.1, fr.2.2.1, creditedRaw_side, creditedRaw_entryK, ite_eq_right nf, ite_eq_right nf]
    exact ⟨rfl, rfl⟩

/-- `freeLegIfEmpty` only clears a leg whose `posPnl` and `lockedMm` are already zero. -/
theorem freedLeg_money (L : Leg) : (freedLeg L).posPnl = L.posPnl ∧ (freedLeg L).lockedMm = L.lockedMm := by
  unfold freedLeg
  split
  next c => exact ⟨c.2.2.2.1.symm, c.2.2.2.2.symm⟩
  next c => exact ⟨rfl, rfl⟩

/-- The margin sync of a debit of `L0` by `r`, a spread `→ H2`, then `freeLegIfEmpty`. -/
theorem SideTail.debit {M M' : Market} {qty px r : UInt64} {cl : Bool} {H0 H2 : PortfolioHeader}
    {L0 L' : Leg} (cur : UInt64) (lock : SyncLock M' H0 (debitedLeg L0 r))
    (spr : ∀ X, SpreadDelta M qty px cl ((syncHdr M' H0 (debitedLeg L0 r)).capital.toNat + X)
      (H2.capital.toNat + X))
    (t2 : H2.totalLockedMm = (syncHdr M' H0 (debitedLeg L0 r)).totalLockedMm)
    (e : L' = freedLeg (syncLeg M' H0 (debitedLeg L0 r) cur)) : SideTail M qty px cl 0 H0 H2 L0 L' := by
  subst e
  obtain ⟨a, b⟩ := sync_sums cur lock
  have c := debitedLeg_frame L0 r
  obtain ⟨p, l⟩ := freedLeg_money (syncLeg M' H0 (debitedLeg L0 r) cur)
  rw [c.2.2.2.2.2.1] at b
  refine SideTail.intro (p.trans c.2.1) spr a b ?_ ?_
  · rw [t2]
    rfl
  · rw [l]
    rfl

/-- Field summary of a debited, possibly freed leg `L → L'`. -/
def Debited (L L' : Leg) : Prop :=
  L' = zeroLeg ∨ (L'.active = L.active ∧ L'.marketId = L.marketId ∧ L'.entryK = L.entryK ∧
    (L'.rawBasis ≠ 0 → L'.side = L.side) ∧ (L'.rawBasis = 0 → L'.side = SIDE_FLAT))

theorem debited_of (M : Market) (H : PortfolioHeader) (L : Leg) (r cur : UInt64) :
    Debited L (freedLeg (syncLeg M H (debitedLeg L r) cur)) := by
  have c := debitedLeg_frame L r
  rcases freedLeg_cases (syncLeg M H (debitedLeg L r) cur) with e | ⟨e, -, -⟩
  · rw [e]
    refine Or.inr ⟨c.2.2.1, c.2.2.2.2.1, c.1, fun nz => ?_, fun z => ?_⟩
    · have hne : L.rawBasis ≠ r := fun eq => nz ((debitedLeg_rawBasis L r).trans (sub_zero_iff.mpr eq))
      exact (debitedLeg_side L r).trans (ite_eq_right hne)
    · have he : L.rawBasis = r := sub_zero_iff.mp ((debitedLeg_rawBasis L r).symm.trans z)
      exact (debitedLeg_side L r).trans (ite_eq_left he)
  · exact Or.inl e

theorem Band.congr {M M' : Market} {px : UInt64} (e : MktPriceBpsKEq M' M) (b : Band M px) : Band M' px := by
  unfold Band at b ⊢
  rw [e.1, e.2.1, e.2.2.1]
  exact b

end Percolator.Verify.AbstractOpenStepAlgebra

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepAlgebra."
