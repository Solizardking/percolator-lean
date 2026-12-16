import Percolator.Verify.AbstractExactCoreSpecBilateral
import LeanSVM.Verify.Hygiene
/-!
# Inline OI / raw-basis / ADL computation of `tradeCore` mode 0 (Issue #171, keystone)

`calcTail` is the compiled suffix of mode 0 after `applyExecSpread`, and `feeTail` its suffix from the
fee block on. `calcTail_run` steps the stack-only computation ONCE: every computed value is pinned as
an explicit function of the market record read at entry (`nOiL`, `addL`, `nRawL`, `adlOf`, `feeOf`
and their short twins), every `require` and no-wrap guard is exported as `OpenGuards`, and the run
continues as `feeTail` at those exact arguments.
-/
namespace Percolator.Verify.AbstractExactCoreSpecTradeOpenCalc
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecSettleModel Percolator.Verify.AbstractExactCoreSpecSettle
open Percolator.Verify.AbstractExactCoreSpecLegRaw Percolator.Verify.AbstractTradeWire3
open Percolator.Verify.AbstractExactCoreSpecDuo Percolator.Verify.AbstractExactCoreSpecBilateral

/-- Compiled suffix of `tradeCore` mode 0 from the fee block on. -/
def feeTail (d m pL pS : Ptr) (slotL slotS qty px fc cur oiL oiS rL rS adlL adlS rawAddL rawAddS markP
    oiRef fee : UInt64) : SolanaM Unit := do
  if fee > 0 then
    let cL ← PortfolioHeader.get_capital pL
    let cS ← PortfolioHeader.get_capital pS
    SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
    PortfolioHeader.set_capital pL (cL - fee)
    PortfolioHeader.set_capital pS (cS - fee)
    creditTradeFee d m (← checkedAdd64 fee fee)
    updatePremiumEwma m qty px markP oiRef
  Market.set_oiLong m oiL
  Market.set_oiShort m oiS
  Market.set_rawBasisLong m rL
  Market.set_rawBasisShort m rS
  Market.set_adlLong m adlL
  Market.set_adlShort m adlS
  creditLegRaw m pL slotL SIDE_LONG rawAddL cur
  creditLegRaw m pS slotS SIDE_SHORT rawAddS cur
  requirePortfolioIm pL fc cur
  requirePortfolioIm pS fc cur

/-- Compiled suffix of `tradeCore` mode 0 after `applyExecSpread`. -/
def calcTail (d m pL pS : Ptr) (slotL slotS qty px fc cur : UInt64) : SolanaM Unit := do
  let oiL ← Market.get_oiLong m
  let oiS ← Market.get_oiShort m
  let rL ← Market.get_rawBasisLong m
  let rS ← Market.get_rawBasisShort m
  let maxOi ← Market.get_maxOi m
  let oiL' ← checkedAdd64 oiL qty
  let oiS' ← checkedAdd64 oiS qty
  SolanaM.require (oiL' <= maxOi && oiS' <= maxOi) PErr.oiLimitExceeded
  let markP ← Market.get_markPrice m
  let maxOi' := if oiL' > oiS' then oiL' else oiS'
  let openNot ← mulDiv64Ceil maxOi' markP POS_SCALE
  SolanaM.require (openNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
  let rawAddL ← postAdlRawAddU64 qty oiL rL
  let rawAddS ← postAdlRawAddU64 qty oiS rS
  let rL' ← checkedAdd64 rL rawAddL
  let rS' ← checkedAdd64 rS rawAddS
  SolanaM.require (rL' <= MAX_RAW && rS' <= MAX_RAW && oiL' <= rL' && oiS' <= rS') PErr.oiLimitExceeded
  let adlL' ← deriveAdlU64 oiL' rL'
  let adlS' ← deriveAdlU64 oiS' rS'
  let newRawL ← checkedAdd64 (← Leg.get_rawBasis (legPtrAt pL slotL)) rawAddL
  let newRawS ← checkedAdd64 (← Leg.get_rawBasis (legPtrAt pS slotS)) rawAddS
  SolanaM.require ((← legCloseCap newRawL oiL' rL') > 0 &&
                   (← legCloseCap newRawS oiS' rS') > 0) PErr.invalidParams
  let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps m)
  feeTail d m pL pS slotL slotS qty px fc cur oiL' oiS' rL' rS' adlL' adlS' rawAddL rawAddS markP maxOi' fee

/-- Post-ADL raw-basis increment for opening `qty` on a side with open interest `oi` and raw basis
    `r` (the value of `postAdlRawAddU64`). -/
def rawAddNat (qty oi r : UInt64) : Nat :=
  if r = 0 then qty.toNat else if oi = r then qty.toNat else max qty.toNat (qty.toNat * r.toNat / oi.toNat)

/-- `rawAddNat` as the machine word the kernel computes. -/
def rawAdd (qty oi r : UInt64) : UInt64 := UInt64.ofNat (rawAddNat qty oi r)

/-- Derived ADL factor as the machine word the kernel computes. -/
def adlOf (oi r : UInt64) : UInt64 := UInt64.ofNat (adlNat oi r)

/-- Trade fee as the machine word `computeMarginReq` returns. -/
def feeOf (qty mark bps : UInt64) : UInt64 := UInt64.ofNat (marginReqNat qty.toNat mark.toNat bps.toNat)

/-- New long open interest. -/
def nOiL (M : Market) (qty : UInt64) : UInt64 := M.oiLong + qty
/-- New short open interest. -/
def nOiS (M : Market) (qty : UInt64) : UInt64 := M.oiShort + qty
/-- Long raw-basis increment. -/
def addL (M : Market) (qty : UInt64) : UInt64 := rawAdd qty M.oiLong M.rawBasisLong
/-- Short raw-basis increment. -/
def addS (M : Market) (qty : UInt64) : UInt64 := rawAdd qty M.oiShort M.rawBasisShort
/-- New long market raw basis. -/
def nRawL (M : Market) (qty : UInt64) : UInt64 := M.rawBasisLong + addL M qty
/-- New short market raw basis. -/
def nRawS (M : Market) (qty : UInt64) : UInt64 := M.rawBasisShort + addS M qty
/-- Larger of the two new open interests (the notional and premium reference). -/
def oiRef (M : Market) (qty : UInt64) : UInt64 := if nOiL M qty > nOiS M qty then nOiL M qty else nOiS M qty

/-- Every success guard of the mode-0 computation, as facts about the market record `M` and the two
    leg raw bases read at entry. -/
structure OpenGuards (M : Market) (rawLL rawLS qty : UInt64) : Prop where
  oiL : M.oiLong.toNat + qty.toNat < 2 ^ 64
  oiS : M.oiShort.toNat + qty.toNat < 2 ^ 64
  capL : nOiL M qty ≤ M.maxOi
  capS : nOiS M qty ≤ M.maxOi
  notional : ((oiRef M qty).toNat * M.markPrice.toNat + 1000000 - 1) / 1000000 ≤ MAX_MKT_NOTIONAL.toNat
  addLv : (addL M qty).toNat = rawAddNat qty M.oiLong M.rawBasisLong
  addSv : (addS M qty).toNat = rawAddNat qty M.oiShort M.rawBasisShort
  liveL : M.rawBasisLong ≠ 0 → 0 < M.oiLong.toNat ∧ M.oiLong.toNat ≤ M.rawBasisLong.toNat
  liveS : M.rawBasisShort ≠ 0 → 0 < M.oiShort.toNat ∧ M.oiShort.toNat ≤ M.rawBasisShort.toNat
  rawL : M.rawBasisLong.toNat + (addL M qty).toNat < 2 ^ 64
  rawS : M.rawBasisShort.toNat + (addS M qty).toNat < 2 ^ 64
  maxRawL : nRawL M qty ≤ MAX_RAW
  maxRawS : nRawS M qty ≤ MAX_RAW
  oiLeL : nOiL M qty ≤ nRawL M qty
  oiLeS : nOiS M qty ≤ nRawS M qty
  adlLv : (adlOf (nOiL M qty) (nRawL M qty)).toNat = adlNat (nOiL M qty) (nRawL M qty)
  adlSv : (adlOf (nOiS M qty) (nRawS M qty)).toNat = adlNat (nOiS M qty) (nRawS M qty)
  legL : rawLL.toNat + (addL M qty).toNat < 2 ^ 64
  legS : rawLS.toNat + (addS M qty).toNat < 2 ^ 64
  closeL : 0 < closeCapNat (rawLL + addL M qty) (nOiL M qty) (nRawL M qty)
  closeS : 0 < closeCapNat (rawLS + addS M qty) (nOiS M qty) (nRawS M qty)
  feeV : (feeOf qty M.markPrice M.tradeFeeBps).toNat =
    marginReqNat qty.toNat M.markPrice.toNat M.tradeFeeBps.toNat

/-- The mode-0 computation, stepped once: a stack-only step from `s` to `u` (at most 72 bytes), all
    guards, and the continuation `feeTail` at the pinned values. -/
theorem calcTail_run {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {slotL slotS : UInt64}
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8) (qty px fc cur : UInt64) {s t : SvmState}
    {M : Market} {LL LS : Leg} (hM : Market.read s m = M) (hLL : Leg.read s (legPtrAt pL slotL) = LL)
    (hLS : Leg.read s (legPtrAt pS slotS) = LS) (room : StackRoom s 72)
    (h : calcTail d m pL pS slotL slotS qty px fc cur s = .ok () t) :
    ∃ u, StepOK s u 72 ∧ OpenGuards M LL.rawBasis LS.rawBasis qty ∧
      feeTail d m pL pS slotL slotS qty px fc cur (nOiL M qty) (nOiS M qty) (nRawL M qty) (nRawS M qty)
        (adlOf (nOiL M qty) (nRawL M qty)) (adlOf (nOiS M qty) (nRawS M qty)) (addL M qty) (addS M qty)
        M.markPrice (oiRef M qty) (feeOf qty M.markPrice M.tradeFeeBps) u = .ok () t := by
  have f := qf.pfL.leg hiL
  have c : Ctx s s d m pL (legPtrAt pL slotL) (Dex.read s d) M (PortfolioHeader.read s pL) LL :=
    ⟨rfl, hM, rfl, hLL, MemStackOr.refl _ _⟩
  unfold calcTail at h
  ctx_peel_step h
  ctx_peel_step h
  ctx_peel_step h
  ctx_peel_step h
  ctx_peel_step h
  ctx_peel_step h
  have n1 := hn
  ctx_peel_step h
  have n2 := hn
  ctx_peel_step h
  have g1 := hg
  ctx_peel_step h
  bdn openNot s1 hk1
  obtain ⟨-, hNot, st1⟩ := mulDiv64Ceil_step (room.mono (by decide)) hk1
  ctx_peel_step h
  have g2 := hg
  bdn rawAddL s2 hk2
  obtain ⟨hAL, liveL, st2⟩ := postAdlRawAddU64_spec (st1.1.room_after (need := 8) (room.mono (by decide))) hk2
  have st12 := st1.trans st2
  bdn rawAddS s3 hk3
  obtain ⟨hAS, liveS, st3⟩ := postAdlRawAddU64_spec (st12.1.room_after (need := 8) (room.mono (by decide))) hk3
  have st13 := st12.trans st3
  have eAL := hAL
  have eAS := hAS
  obtain rfl := u64_eq_ofNat (n := rawAddNat qty M.oiLong M.rawBasisLong) hAL
  obtain rfl := u64_eq_ofNat (n := rawAddNat qty M.oiShort M.rawBasisShort) hAS
  ctx_peel_step h
  have n3 := hn
  ctx_peel_step h
  have n4 := hn
  ctx_peel_step h
  have g3 := hg
  bdn adlL s4 hk4
  obtain ⟨hDL, -, st4⟩ := deriveAdlU64_spec (st13.1.room_after (need := 8) (room.mono (by decide))) hk4
  have st14 := st13.trans st4
  bdn adlS s5 hk5
  obtain ⟨hDS, -, st5⟩ := deriveAdlU64_spec (st14.1.room_after (need := 8) (room.mono (by decide))) hk5
  have st15 := st14.trans st5
  have eDL := hDL
  have eDS := hDS
  obtain rfl := u64_eq_ofNat (n := adlNat _ _) hDL
  obtain rfl := u64_eq_ofNat (n := adlNat _ _) hDS
  have c := c.stackOnly f st15.2.1
  ctx_peel_step h
  ctx_peel_step h
  have n5 := hn
  replace h := HandlerStepAuto.step_get (Leg.get_rawBasis_ok_iff _) h
  rw [(Leg.read_eq_of_memStackOr (qf.pfS.leg hiS).vl st15.2.1 fun _ _ hF => hF.elim).trans hLS] at h
  ctx_peel_step h
  have n6 := hn
  bdn capL s6 hk6
  obtain ⟨hCL, st6⟩ := legCloseCap_spec (st15.1.room_after (need := 8) (room.mono (by decide))) hk6
  have st16 := st15.trans st6
  bdn capS s7 hk7
  obtain ⟨hCS, st7⟩ := legCloseCap_spec (st16.1.room_after (need := 8) (room.mono (by decide))) hk7
  have st17 := st16.trans st7
  ctx_peel_step h
  have g4 := hg
  have c := c.stackOnly f (st6.trans st7).2.1
  ctx_peel_step h
  bdn fee s8 hk8
  obtain ⟨hFee, st8⟩ := computeMarginReq_spec (st17.1.room_after (need := 16) (room.mono (by decide))) hk8
  have eFee := hFee
  obtain rfl := u64_eq_ofNat (n := marginReqNat _ _ _) hFee
  refine ⟨s8, (st17.trans st8).mono (by decide), ?_, h⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g1 g2 g3 g4
  rw [c_pos_scale] at hNot
  have cL : 0 < closeCapNat _ _ _ := (show capL.toNat = closeCapNat _ _ _ from hCL) ▸ u64_pos_iff.mp g4.1
  have cS : 0 < closeCapNat _ _ _ := (show capS.toNat = closeCapNat _ _ _ from hCS) ▸ u64_pos_iff.mp g4.2
  exact ⟨n1, n2, g1.1, g1.2, hNot ▸ UInt64.le_iff_toNat_le.mp g2, eAL, eAS, liveL, liveS, n3, n4, g3.1.1.1,
    g3.1.1.2, g3.1.2, g3.2, eDL, eDS, n5, n6, cL, cS, eFee⟩

end Percolator.Verify.AbstractExactCoreSpecTradeOpenCalc

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeOpenCalc."
