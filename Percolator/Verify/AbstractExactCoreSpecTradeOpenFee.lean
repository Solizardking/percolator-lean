import Percolator.Verify.AbstractExactCoreSpecTradeOpenCalc
import Percolator.Verify.AbstractExactCoreSpecSpread
import Percolator.Verify.AbstractPoolBucketTrace
import Percolator.Verify.AbstractLiqMode1Base
import LeanSVM.Verify.Hygiene
/-!
# Fee block and position writes of `tradeCore` mode 0 (Issue #171, keystone)

`feeBlock_run` steps the conditional fee block of `feeTail` ONCE: both capital debits as exact header
updates with their guards, then the `creditTradeFee` and `updatePremiumEwma` kernel calls.
`writeTail_run` steps the six market position writes ONCE as the exact record update `bilatMkt` with a
full frame, and returns the `creditLegRaw` and `requirePortfolioIm` calls with their stack room.
-/
namespace Percolator.Verify.AbstractExactCoreSpecTradeOpenFee
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecSettleModel Percolator.Verify.AbstractTradeWire3
open Percolator.Verify.AbstractExactCoreSpecDuo Percolator.Verify.AbstractExactCoreSpecSpread
open Percolator.Verify.AbstractExactCoreSpecTradeOpenCalc
open Percolator.Verify.AbstractPoolBucketTradeRules (setCap_sf fee_rule premium_rule)

/-- Compiled suffix of `tradeCore` mode 0 from the six market position writes on. -/
def writeTail (m pL pS : Ptr) (slotL slotS fc cur oiL oiS rL rS adlL adlS rawAddL rawAddS : UInt64) :
    SolanaM Unit := do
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

/-- Header with `fee` debited from capital. -/
def feeHdr (H : PortfolioHeader) (fee : UInt64) : PortfolioHeader := { H with capital := H.capital - fee }

/-- Effect of the mode-0 fee block from `s` to `sG`: nothing when the fee is zero, else both capital
    debits (exact headers at `s1`, guards) followed by the two fee kernels. -/
def FeeBlock (d m pL pS : Ptr) (qty px markP oiRef fee : UInt64) (s sG : SvmState) : Prop :=
  (fee = 0 ∧ sG = s) ∨
  (0 < fee.toNat ∧ ∃ s1 s2 : SvmState,
    HdrStep s s1 d m pL pS (feeHdr (PortfolioHeader.read s pL) fee) (feeHdr (PortfolioHeader.read s pS) fee) ∧
    s1.stackSp = s.stackSp ∧
    fee.toNat ≤ (PortfolioHeader.read s pL).capital.toNat ∧
    fee.toNat ≤ (PortfolioHeader.read s pS).capital.toNat ∧ fee.toNat + fee.toNat < 2 ^ 64 ∧
    creditTradeFee d m (fee + fee) s1 = .ok () s2 ∧ updatePremiumEwma m qty px markP oiRef s2 = .ok () sG)

/-- The fee block of mode 0, stepped once (the stack pointer does not move). -/
theorem feeBlock_run {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {slotL slotS qty px fc cur oiL oiS rL rS adlL adlS rawAddL rawAddS markP oiRef fee : UInt64}
    {s t : SvmState}
    (h : feeTail d m pL pS slotL slotS qty px fc cur oiL oiS rL rS adlL adlS rawAddL rawAddS markP oiRef fee
      s = .ok () t) :
    ∃ sG, FeeBlock d m pL pS qty px markP oiRef fee s sG ∧ StackStep s sG 0 ∧
      writeTail m pL pS slotL slotS fc cur oiL oiS rL rS adlL adlS rawAddL rawAddS sG = .ok () t := by
  have z8 : (0 : UInt64).toNat < 8 := by decide
  unfold feeTail at h
  by_cases hpos : fee > 0
  · simp only [hpos, ↓reduceIte] at h
    have f := qf.pfL.leg z8
    have c : Ctx s s d m pL (legPtrAt pL 0) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s pL)
        (Leg.read s (legPtrAt pL 0)) := ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
    ctx_peel_step h
    replace h := HandlerStepAuto.step_get (PortfolioHeader.get_capital_ok_iff _) h
    ctx_peel_step h
    have g := hg
    ctx_peel_step h
    rename_i s1
    have k1 := hk
    have c1 := c
    obtain ⟨hB1, lB1⟩ := other_pfl_frame qf z8 c1
    have f := qf.pfS.leg z8
    have c : Ctx s1 s1 d m pS (legPtrAt pS 0) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s pS)
        (Leg.read s1 (legPtrAt pS 0)) := ⟨c1.rd, c1.rm, hB1, rfl, MemStackOr.refl _ _⟩
    rw [← hB1] at h
    ctx_peel_step h
    rename_i s2
    have k2 := hk
    ctx_peel_step h
    bdn _ s3 hFee
    bdn _ sG hPrem
    obtain ⟨hA2, lA2⟩ := other_pfl_frame qf.swap z8 c
    have st1 := (setCap_sf (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := true) qf k1).2
    have st2 := (setCap_sf (Q := ⟨d, m, fun b => cond b pL pS⟩) (b := false) qf k2).2
    have st3 := (fee_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) qf hFee).1
    have st4 := (premium_rule (Q := ⟨d, m, fun b => cond b pL pS⟩) qf hPrem).1
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le] at g
    refine ⟨sG, Or.inr ⟨u64_pos_iff.mp hpos, s2, s3, ⟨c.rd, c.rm, hA2.trans c1.rh, c.rh,
        fun j hj => (lA2 j hj).trans ?_, fun j hj => Eq.trans ?_ (lB1 j hj),
        (ctx_foot qf z8 c1).trans_same ((ctx_foot qf.swap z8 c).weaken fun _ => Or.symm)⟩,
        ?_, g.1, g.2, hn, hFee, hPrem⟩,
      KernelSpecs.stackStep_mono (((st1.trans st2).trans st3).trans st4) (by decide), h⟩
    · by_cases e : j = 0
      · subst e
        exact c1.rl
      · exact Ctx.other_leg qf.pfL z8 hj (Ne.symm e) c1
    · by_cases e : j = 0
      · subst e
        exact c.rl
      · exact Ctx.other_leg qf.pfS z8 hj (Ne.symm e) c
    · simp only [PortfolioHeader.set_capital] at k1 k2
      grind only [→ storeU64_sp]
  · simp only [hpos, ↓reduceIte] at h
    exact ⟨s, Or.inl ⟨u64_eq_zero_of_not_pos hpos, rfl⟩, MathSpecs.StackStep.refl s 0, h⟩

/-- Factorization of `writeTail` from `s` to `t` through the states after the six writes (`sH`), the
    two credits (`sI`, `sJ`) and the long margin check (`sK`). -/
structure WriteRun (d m pL pS : Ptr) (slotL slotS fc cur oiL oiS rL rS adlL adlS rawAddL rawAddS : UInt64)
    (s t sH sI sJ sK : SvmState) : Prop where
  mkt : Market.read sH m = bilatMkt (Market.read s m) oiL oiS rL rS adlL adlS
  dex : Dex.read sH d = Dex.read s d
  hdrL : PortfolioHeader.read sH pL = PortfolioHeader.read s pL
  hdrS : PortfolioHeader.read sH pS = PortfolioHeader.read s pS
  legsL : ∀ j : UInt64, j.toNat < 8 → Leg.read sH (legPtrAt pL j) = Leg.read s (legPtrAt pL j)
  legsS : ∀ j : UInt64, j.toNat < 8 → Leg.read sH (legPtrAt pS j) = Leg.read s (legPtrAt pS j)
  mem : MemStackOr s sH (DuoFoot d m pL pS)
  spH : sH.stackSp = s.stackSp
  roomH : StackRoom sH 720
  creditL : creditLegRaw m pL slotL SIDE_LONG rawAddL cur sH = .ok () sI
  roomI : StackRoom sI 680
  creditS : creditLegRaw m pS slotS SIDE_SHORT rawAddS cur sI = .ok () sJ
  roomJ : StackRoom sJ 640
  imL : requirePortfolioIm pL fc cur sJ = .ok () sK
  roomK : StackRoom sK 320
  imS : requirePortfolioIm pS fc cur sK = .ok () t
  stack : StackStep s t 720

/-- The six position writes and the kernel calls after them, stepped once. -/
theorem writeTail_run {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {slotL slotS : UInt64}
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8) {fc cur oiL oiS rL rS adlL adlS rawAddL rawAddS : UInt64}
    {s t : SvmState} (room : StackRoom s 720)
    (h : writeTail m pL pS slotL slotS fc cur oiL oiS rL rS adlL adlS rawAddL rawAddS s = .ok () t) :
    ∃ sH sI sJ sK,
      WriteRun d m pL pS slotL slotS fc cur oiL oiS rL rS adlL adlS rawAddL rawAddS s t sH sI sJ sK := by
  have z8 : (0 : UInt64).toNat < 8 := by decide
  have f := qf.pfL.leg z8
  have c : Ctx s s d m pL (legPtrAt pL 0) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s pL)
      (Leg.read s (legPtrAt pL 0)) := ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  unfold writeTail at h
  ctx_peel_step h
  ctx_peel_step h
  ctx_peel_step h
  ctx_peel_step h
  ctx_peel_step h
  ctx_peel_step h
  rename_i sH
  have spH : sH.stackSp = s.stackSp := by
    simp only [Market.set_oiLong, Market.set_oiShort, Market.set_rawBasisLong, Market.set_rawBasisShort,
      Market.set_adlLong, Market.set_adlShort] at *
    grind only [→ storeU64_sp]
  have roomH : StackRoom sH 720 := StackRoom.of_sp_eq room spH
  bdn _ sI hCL
  bdn _ sJ hCS
  bdn _ sK hIL
  have stI := AbstractKernelInvPfl.creditLegRaw_stack qf.pfL hiL sH sI (roomH.mono (by decide)) hCL
  have roomI := MathSpecs.StackStep.room_after (need := 680) (k := 40) roomH stI
  have stJ := AbstractKernelInvPfl.creditLegRaw_stack qf.pfS hiS sI sJ (roomI.mono (by decide)) hCS
  have roomJ := MathSpecs.StackStep.room_after (need := 640) (k := 40) roomI stJ
  have stK := (AbstractLiqMode1Base.requirePortfolioIm_stack pL fc cur (roomJ.mono (by decide)) hIL).2
  have roomK := MathSpecs.StackStep.room_after (need := 320) (k := 320) roomJ stK
  have stT := (AbstractLiqMode1Base.requirePortfolioIm_stack pS fc cur roomK h).2
  obtain ⟨hS, lS⟩ := other_pfl_frame qf z8 c
  refine ⟨sH, sI, sJ, sK, c.rm, c.rd, c.rh, hS, fun j hj => ?_, lS, ctx_foot qf z8 c, spH, roomH, hCL, roomI, hCS,
    roomJ, hIL, roomK, h, ?_⟩
  · by_cases e : j = 0
    · subst e
      exact c.rl
    · exact Ctx.other_leg qf.pfL z8 hj (Ne.symm e) c
  · exact KernelSpecs.stackStep_mono
      (((((PeelFrameAuto.StackStep.of_sp_eq 0 spH).trans stI).trans stJ).trans stK).trans stT) (by decide)

end Percolator.Verify.AbstractExactCoreSpecTradeOpenFee

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeOpenFee."
