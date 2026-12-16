import Percolator.Verify.AbstractLiqMode1Base
import LeanSVM.Verify.Hygiene
/-!
# Exact factorization of the mode-1 liquidation tail (Op 12 takeover) (Issue #171, keystone)

`liqTail_mode1_exact` steps the takeover tail of `handleLiquidate` ONCE up to `mode1Rest` (account
count, the two cursor reads, the taker guards) and pins the open-interest value handed to
`mode1Rest`. `mode1Rest_split` then lists the kernel calls of `mode1Rest` in source order with exact
arguments and intermediate states: `findOrAllocLegSlot`, the taker-side guard, the taker
`settleAndRefreshLeg ... false`, `creditLegRaw`, `requirePortfolioIm`, the victim `debitLegRaw` and
`freeLegIfEmpty`. No stack facts are exported for these links.
-/
namespace Percolator.Verify.AbstractExactCoreSpecLiquidateMode1
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedLiqPhases AbstractLiqMode1Base

/-- Kernel calls of `mode1Rest` from `s` to `t`: taker slot `j`, taker settle result `ret`. -/
structure Mode1Run (dex mkt pfl lq : AccountView) (side : UInt8) (raw cur mid fresh i oi : UInt64)
    (s t : SvmState) (j ret : UInt64) (s4 s6 s7 s8 v : SvmState) : Prop where
  oiPos : 0 < oi.toNat
  find : findOrAllocLegSlot (AccountView.dataPtr lq) (AccountView.keyPtr mkt) mid s = .ok j s4
  sideOk : (Leg.read s4 (legPtrAt (AccountView.dataPtr lq) j)).side = SIDE_FLAT ∨
    (Leg.read s4 (legPtrAt (AccountView.dataPtr lq) j)).side = side
  settle : settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr lq)
    j cur false s4 = .ok ret s6
  credit : creditLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr lq) j side raw cur s6 = .ok () s7
  im : requirePortfolioIm (AccountView.dataPtr lq) fresh cur s7 = .ok () s8
  debit : debitLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) i raw cur s8 = .ok () v
  free : freeLegIfEmpty (AccountView.dataPtr pfl) i v = .ok () t

/-- `mode1Rest`, stepped once: every successful run factors as a `Mode1Run`. -/
theorem mode1Rest_split {dex mkt pfl lq : AccountView} {side : UInt8} {raw cur mid fresh i oi : UInt64}
    {s t : SvmState} (h : mode1Rest dex mkt pfl lq side raw cur mid fresh i oi s = .ok () t) :
    ∃ (j ret : UInt64) (s4 s6 s7 s8 v : SvmState),
      Mode1Run dex mkt pfl lq side raw cur mid fresh i oi s t j ret s4 s6 s7 s8 v := by
  obtain ⟨hOi, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨j, s4, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hSideReq, h⟩ := SvmPeel.bind_require_ok (bind_loadU8_ok h)
  obtain ⟨ret, s6, settle, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s7, cr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s8, im, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, v, debit, free⟩ := (bind_ok_iff ..).mp h
  simp only [Bool.or_eq_true, beq_iff_eq] at hSideReq
  exact ⟨j, ret, s4, s6, s7, s8, v, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hOi), find, hSideReq, settle, cr,
    im, debit, free⟩

/-- The takeover tail of `handleLiquidate`, stepped once up to `mode1Rest`: nine accounts, the
    taker portfolio and owner cursors, the taker guards, and the exact open interest passed on. -/
theorem liqTail_mode1_exact (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64)
    (side : UInt8) (rawClose curSlot mid freshCtx slotIdx : UInt64) {sFee sPost : SvmState}
    (h : liqTail dex mkt pfl tokProg progId n shortfall 1 side rawClose curSlot mid freshCtx slotIdx sFee =
      .ok () sPost) :
    shortfall = 0 ∧ n ≥ 9 ∧ ∃ lq lo : AccountView, AccountView.nextCursor tokProg sFee = .ok lq sFee ∧
      AccountView.nextCursor lq sFee = .ok lo sFee ∧ TakerGuards dex pfl lq lo progId sFee ∧
      mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx
        (if side == SIDE_LONG then (Market.read sFee (AccountView.dataPtr mkt)).oiLong
          else (Market.read sFee (AccountView.dataPtr mkt)).oiShort) sFee = .ok () sPost := by
  unfold liqTail at h
  simp only [beq_self_eq_true, ↓reduceIte] at h
  svm_peel_body h
  iterate 6 obtain ⟨⟨⟩, guard, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨dexGuard, h⟩ := bind_pureM_unit_ok (requireDexP_pure _ _ _) h
  obtain ⟨owner, h⟩ := bind_pureM_unit_ok (PureM.requireKeyEq _ _ _) h
  refine ⟨hreq, hreq_1, _, _, hcursor, hcursor_1, ⟨by assumption, by assumption, by assumption,
    by assumption, by assumption, by assumption, dexGuard, owner⟩, ?_⟩
  by_cases hl : (side == SIDE_LONG) = true
  all_goals simp only [hl, ↓reduceIte] at h ⊢
  all_goals exact SvmPeel.bind_loadU64_ok h

end Percolator.Verify.AbstractExactCoreSpecLiquidateMode1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLiquidateMode1."
