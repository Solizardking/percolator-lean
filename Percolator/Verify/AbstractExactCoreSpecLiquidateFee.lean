import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.AbstractExactCoreSpecSettleModel
import LeanSVM.Verify.Hygiene
/-!
# Exact spec of the liquidation fee block `liqFeeBlock` (Op 12) (Issue #171, keystone)

`liqFeeBlock_exact` steps the fee writes of `handleLiquidate` ONCE. A zero fee is a no-op. A
positive fee `fee` splits into `ff = min fee freeCap` taken from portfolio capital and
`fl = fee - ff` taken from the victim leg's locked margin. The typed records after the direct writes
are exactly `feeQ`, the checked subtractions never wrap, the writes keep the stack pointer and the
SVM metadata, and what remains is the single SPL `tokenTransferCheckedSigned` CPI call with exact
arguments.
-/
namespace Percolator.Verify.AbstractExactCoreSpecLiquidateFee
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedLiqPhases TypedLiqMeta AbstractExactCoreSpecSettleModel

/-- Records after the direct fee writes: `fee` leaves the dex capital and vault balance, `ff` leaves
    portfolio capital, `fl` leaves the leg's locked margin and the portfolio's locked total. -/
def feeQ (q : Quad) (fee ff fl : UInt64) : Quad :=
  { dex := feeDex q.dex fee, mkt := q.mkt,
    hdr := { q.hdr with capital := q.hdr.capital - ff, totalLockedMm := q.hdr.totalLockedMm - fl },
    leg := { q.leg with lockedMm := q.leg.lockedMm - fl } }

/-- One quiet write keeps the SVM metadata and the stack pointer. -/
private theorem quiet {α : Type} {op : SolanaM α} {s t u : SvmState} {a : α}
    (md : MPq s t ∧ t.stackSp = s.stackSp) (pres : SvmMetaPres op) (priv : PrivPres op)
    (run : op t = .ok a u) (same : u.stackSp = t.stackSp) : MPq s u ∧ u.stackSp = s.stackSp :=
  ⟨md.1.trans (.of_pres pres priv run), same.trans md.2⟩

/-- The typed records the fee block starts from, read at `s`. -/
def preQ (d m p lp : Ptr) (s : SvmState) : Quad :=
  ⟨Dex.read s d, Market.read s m, PortfolioHeader.read s p, Leg.read s lp⟩

/-- Records after the direct fee writes for arbitrary written values: capital is overwritten with
    `freeCap - ff` only when `ff > 0`, the leg lock with `legLock - fl` only when `fl > 0`. -/
def feeRawQ (q : Quad) (fee freeCap legLock ff fl : UInt64) : Quad :=
  { dex := feeDex q.dex fee, mkt := q.mkt,
    hdr := { q.hdr with capital := if ff > 0 then freeCap - ff else q.hdr.capital,
                        totalLockedMm := q.hdr.totalLockedMm - fl },
    leg := { q.leg with lockedMm := if fl > 0 then legLock - fl else q.leg.lockedMm } }

/-- When the handler's cached `freeCap` / `legLock` are the current record values, the raw
    post-write records are `feeQ`. -/
theorem feeRawQ_eq (q : Quad) (fee ff fl : UInt64) {freeCap legLock : UInt64}
    (hH : q.hdr.capital = freeCap) (hL : q.leg.lockedMm = legLock) :
    feeRawQ q fee freeCap legLock ff fl = feeQ q fee ff fl := by
  subst hH hL
  unfold feeRawQ feeQ
  by_cases hf : ff > 0
  all_goals by_cases hl : fl > 0
  all_goals
    try obtain rfl := u64_eq_zero_of_not_pos hf
    try obtain rfl := u64_eq_zero_of_not_pos hl
    simp only [hf, hl, ↓reduceIte, UInt64.sub_zero]

/-- The fee block of `handleLiquidate`, stepped once with no assumption on the cached values:
    exact records `feeRawQ`, the checked-subtraction guards, quietness, and the CPI call. -/
theorem liqFeeBlock_raw {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ sD : SvmState,
      Ctx s sD d m p (legPtrAt p slotIdx)
        (feeRawQ (preQ d m p (legPtrAt p slotIdx) s) liqFee freeCap legLock (feeFreeOf liqFee freeCap)
          (liqFee - feeFreeOf liqFee freeCap)).dex
        (feeRawQ (preQ d m p (legPtrAt p slotIdx) s) liqFee freeCap legLock (feeFreeOf liqFee freeCap)
          (liqFee - feeFreeOf liqFee freeCap)).mkt
        (feeRawQ (preQ d m p (legPtrAt p slotIdx) s) liqFee freeCap legLock (feeFreeOf liqFee freeCap)
          (liqFee - feeFreeOf liqFee freeCap)).hdr
        (feeRawQ (preQ d m p (legPtrAt p slotIdx) s) liqFee freeCap legLock (feeFreeOf liqFee freeCap)
          (liqFee - feeFreeOf liqFee freeCap)).leg ∧
      ((liqFee - feeFreeOf liqFee freeCap).toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat ∧
        liqFee.toNat ≤ (Dex.read s d).totalCapital.toNat ∧ liqFee.toNat ≤ (Dex.read s d).vaultBalance.toNat) ∧
      MPq s sD ∧ sD.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) := by
  have f := pf.leg hi
  have c := Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := legPtrAt p slotIdx)
  unfold liqFeeBlock at h
  by_cases hp : liqFee > 0
  case neg => exact Or.inl ⟨u64_eq_zero_of_not_pos hp, ((pure_ok_iff ..).mp (by simpa only [hp, ↓reduceIte] using h)).2⟩
  refine Or.inr ⟨UInt64.lt_iff_toNat_lt.mp hp, ?_⟩
  simp only [hp, ↓reduceIte] at h
  rw [show (if liqFee < freeCap then liqFee else freeCap) = feeFreeOf liqFee freeCap from rfl] at h
  generalize feeFreeOf liqFee freeCap = ff at h ⊢
  generalize liqFee - ff = fl at h ⊢
  have md : MPq s s ∧ s.stackSp = s.stackSp := ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  by_cases hf : ff > 0
  all_goals by_cases hl : fl > 0
  all_goals simp only [hf, hl, ↓reduceIte] at h
  iterate 2
    setH PortfolioHeader.read_after_set_capital
    have md := quiet md (SvmMetaPres.st64 _ _ _) (PrivPres.st64 _ _ _) hk (storeU64_sp hk)
    rotate_left
  iterate 2
    setL Leg.read_after_set_lockedMm
    have md := quiet md (SvmMetaPres.st64 _ _ _) (PrivPres.st64 _ _ _) hk (storeU64_sp hk)
    sbH PortfolioHeader.read_after_sub_totalLockedMm
    have md := quiet md (SvmMetaPres.sub64 _ _ _ _) (PrivPres.sub64 _ _ _ _) hk (kSubU64At_sp hk)
    rotate_left 2
  all_goals
    sbD Dex.read_after_sub_totalCapital
    have md := quiet md (SvmMetaPres.sub64 _ _ _ _) (PrivPres.sub64 _ _ _ _) hk (kSubU64At_sp hk)
    sbD Dex.read_after_sub_vaultBalance
    have md := quiet md (SvmMetaPres.sub64 _ _ _ _) (PrivPres.sub64 _ _ _ _) hk (kSubU64At_sp hk)
    getD Dex.get_decimals_ok_iff
    getD Dex.get_vaultBump_ok_iff
    try obtain rfl := u64_eq_zero_of_not_pos hl
    refine ⟨_, ?_, ⟨?_, ?_, ?_⟩, md.1, md.2, h⟩
    · simp only [feeRawQ, preQ, hf, hl, ↓reduceIte, UInt64.sub_zero]
      exact c
    all_goals first
      | assumption
      | exact Nat.zero_le _

/-- The fee block of `handleLiquidate` when the cached `freeCap` / `legLock` are current and the
    fee is within them: exact records `feeQ`, no-wrap guards, quietness, and the CPI call. -/
theorem liqFeeBlock_exact {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap)
    (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ sD : SvmState,
      Ctx s sD d m p (legPtrAt p slotIdx)
        (feeQ (preQ d m p (legPtrAt p slotIdx) s) liqFee (feeFreeOf liqFee freeCap)
          (liqFee - feeFreeOf liqFee freeCap)).dex
        (feeQ (preQ d m p (legPtrAt p slotIdx) s) liqFee (feeFreeOf liqFee freeCap)
          (liqFee - feeFreeOf liqFee freeCap)).mkt
        (feeQ (preQ d m p (legPtrAt p slotIdx) s) liqFee (feeFreeOf liqFee freeCap)
          (liqFee - feeFreeOf liqFee freeCap)).hdr
        (feeQ (preQ d m p (legPtrAt p slotIdx) s) liqFee (feeFreeOf liqFee freeCap)
          (liqFee - feeFreeOf liqFee freeCap)).leg ∧
      ((feeFreeOf liqFee freeCap).toNat ≤ freeCap.toNat ∧
        (liqFee - feeFreeOf liqFee freeCap).toNat ≤ legLock.toNat ∧
        (feeFreeOf liqFee freeCap).toNat + (liqFee - feeFreeOf liqFee freeCap).toNat = liqFee.toNat ∧
        (liqFee - feeFreeOf liqFee freeCap).toNat ≤ (PortfolioHeader.read s p).totalLockedMm.toNat ∧
        liqFee.toNat ≤ (Dex.read s d).totalCapital.toNat ∧ liqFee.toNat ≤ (Dex.read s d).vaultBalance.toNat) ∧
      MPq s sD ∧ sD.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) := by
  have hff : (feeFreeOf liqFee freeCap).toNat = min liqFee.toNat freeCap.toNat := minU_toNat liqFee freeCap
  have g1 : (feeFreeOf liqFee freeCap).toNat ≤ freeCap.toNat := hff ▸ Nat.min_le_right _ _
  have hsub : (liqFee - feeFreeOf liqFee freeCap).toNat = liqFee.toNat - (feeFreeOf liqFee freeCap).toNat :=
    MathAuto.toNat_sub_eq (hff ▸ Nat.min_le_left _ _)
  have g2 : (liqFee - feeFreeOf liqFee freeCap).toNat ≤ legLock.toNat := by omega
  have g3 : (feeFreeOf liqFee freeCap).toNat + (liqFee - feeFreeOf liqFee freeCap).toNat = liqFee.toNat := by omega
  rcases liqFeeBlock_raw (m := m) pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 h with z | ⟨pos, sD, c, g, md, hsp, cpi⟩
  · exact Or.inl z
  · rw [feeRawQ_eq (preQ d m p (legPtrAt p slotIdx) s) liqFee _ _ hH hL] at c
    exact Or.inr ⟨pos, sD, c, ⟨g1, g2, g3, g.1, g.2.1, g.2.2⟩, md, hsp, cpi⟩

end Percolator.Verify.AbstractExactCoreSpecLiquidateFee

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLiquidateFee."
