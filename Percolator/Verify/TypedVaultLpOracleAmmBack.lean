import Percolator.Verify.TypedVaultLpOracleAmmStep2
import Percolator.Verify.TypedOp23BatchDispatch

/-!
Back-half setup helpers (`ammWin0_false`, `amm_backSetup_ok`, `amm_findLeg0`, and closed
pre-state arithmetic facts `wFacts_dec`) for Phase 3 (`TypedVaultLpOracleAmmStep3`) of the
closed compiled `VaultLpStep.coreOracleAmmFill` witness (Issues #131, #150, Astra 6.3 P0 fix).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpOracleAmmBack

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedGeneralLiveness (kSideOf SyncFits)
open Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedReduceOnlyOffMark Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedAdlTradeHyps
open Percolator.Verify.TypedVaultLpOracleAmmFixture Percolator.Verify.TypedVaultLpOracleAmmStep1
open Percolator.Verify.TypedVaultLpOracleAmmCpiCongr Percolator.Verify.TypedVaultLpOracleAmmCpiAux

def ammOffer : MatcherOffer :=
  ⟨1, 17179956328, 12884901784, 17179923048, 12884900976, 17179935152, 1, 1, 100000, 990000⟩

def wDex : Dex := Dex.read ammS0Fast ammF.dData
def wMkt : Market := Market.read ammS0Fast 17179935240
def wHL : PortfolioHeader := PortfolioHeader.read ammS0Fast ammF.takerData
def wHS : PortfolioHeader := PortfolioHeader.read ammS0Fast ammF.lpData
def wLL : Leg := Leg.read ammS0Fast (legPtrAt ammF.takerData 0)
def wLS : Leg := Leg.read ammS0Fast (legPtrAt ammF.lpData 0)

private theorem u64_sub_ge {x a b : UInt64} (hx : x.toNat < a.toNat ∨ a.toNat + b.toNat ≤ x.toNat)
    (ha : a.toNat + b.toNat < 2 ^ 64) : decide (x - a < b) = false := by
  apply decide_eq_false
  rw [UInt64.lt_iff_toNat_lt]
  by_cases hGe : a.toNat ≤ x.toNat
  · rw [UInt64.toNat_sub_of_le x a (UInt64.le_iff_toNat_le.mpr hGe)]
    omega
  · rw [UInt64.toNat_sub]
    have hX := x.toNat_lt
    omega

theorem ammWin0_false {x : Ptr} (hHi : STACK_MEM_HI.toNat ≤ x.toNat)
    (hOut : x.toNat < 17179923000 ∨ 17179924904 ≤ x.toNat) : ammWin0.contains x = false := by
  have h1 : decide (x - 17179923032 < 8) = false := u64_sub_ge (by
    change x.toNat < 17179923032 ∨ 17179923032 + 8 ≤ x.toNat
    omega) (by decide)
  have h2 : decide (x - 17179923000 < 32) = false := u64_sub_ge (by
    change x.toNat < 17179923000 ∨ 17179923000 + 32 ≤ x.toNat
    omega) (by decide)
  have h3 : decide (x - (12884901144 + 16) < 8) = false := u64_sub_ge (by
    change x.toNat < 12884901160 ∨ 12884901160 + 8 ≤ x.toNat
    have hS : STACK_MEM_HI.toNat = 12884901888 := rfl
    omega) (by decide)
  have h4 : decide (x - (17179923032 + 8) < 8) = false := u64_sub_ge (by
    change x.toNat < 17179923040 ∨ 17179923040 + 8 ≤ x.toNat
    omega) (by decide)
  have h5 : decide (x - 17179923048 < 1856) = false := u64_sub_ge (by
    change x.toNat < 17179923048 ∨ 17179923048 + 1856 ≤ x.toNat
    omega) (by decide)
  unfold CpiWriteWindow.contains ammWin0
  simp only [h1, h2, h3, h4, h5, Bool.and_false, Bool.or_self]

theorem amm_backSetup_ok {sC : SvmState} (hSp : sC.stackSp = 12884901056) (hSl : sC.slot = 10) :
    ∃ sB, matcherBackSetup ammF sC = .ok () sB ∧ sB.stackSp = 12884900976 ∧ sB.slot = 10 ∧
      HandlerAuto.MemBelowBoundOr 12884901352 sC sB (fun _ => False) ∧
      sB.readU64 (ammF.ctxBuf + 0) = 17179956328 ∧ sB.readU64 (ammF.ctxBuf + 8) = 12884901784 ∧
      sB.readU64 (ammF.ctxBuf + 16) = 17179923048 ∧ sB.readU64 (ammF.ctxBuf + 24) = 1 ∧
      sB.readU64 (ammF.ctxBuf + 32) = 12884900976 ∧ sB.readU64 (12884900976 + 32) = 12884901016 := by
  have hAlloc1 : stackAlloc 40 sC = .ok 12884901016 { sC with stackSp := 12884901016 } := by
    unfold stackAlloc rawStackAlloc
    rw [hSp]
    rfl
  let s1 := (((((({ sC with stackSp := 12884901016 }).writeU64 (12884901016 + 0) ammF.progId).writeU64
    (12884901016 + 8) ammF.mktArr).writeU64 (12884901016 + 16) ammF.k).writeU64
    (12884901016 + 24) ammF.afterMkts).writeU64 (12884901016 + 32) 1)
  have hAlloc2 : stackAlloc 40 s1 = .ok 12884900976 { s1 with stackSp := 12884900976 } := by
    unfold stackAlloc rawStackAlloc
    have hSp1 : s1.stackSp = 12884901016 := rfl
    rw [hSp1]
    rfl
  let sA := ({ s1 with stackSp := 12884900976 }).writeU64 (12884900976 + 32) 12884901016
  let sB := (((((sA.writeU64 (ammF.ctxBuf + 0) ammF.ixPtr).writeU64
    (ammF.ctxBuf + 8) ammF.mktArr).writeU64 (ammF.ctxBuf + 16) ammF.mcData).writeU64
    (ammF.ctxBuf + 24) ammF.k).writeU64 (ammF.ctxBuf + 32) 12884900976)
  have hRun : matcherBackSetup ammF sC = .ok () sB := by
    unfold matcherBackSetup
    have hT : (if ammF.n > 6 + ammF.k then ammF.n - (6 + ammF.k) else 0) = 1 := by decide
    rw [hT]
    refine bind_step hAlloc1 ?_
    iterate 5 refine bind_step rfl ?_
    refine bind_step hAlloc2 ?_
    iterate 5 refine bind_step rfl ?_
    rfl
  have hRoom80 : StackRoom sC 80 := by
    unfold StackRoom
    rw [hSp]
    exact ⟨by decide, by decide⟩
  have hAbove : sC.stackSp.toNat ≤ ammF.ctxBuf.toNat := by
    rw [hSp]
    decide
  have hFresh := matcherBackSetup_fresh hRoom80 hAbove (by decide) hRun
  rw [hSp] at hFresh
  have hMem : HandlerAuto.MemBelowBoundOr 12884901352 sC sB (fun _ => False) := by
    have wStep (s : SvmState) (a c v : UInt64) (hc : c.toNat + 8 ≤ 40)
        (hf : a.toNat + 40 ≤ 12884901352) (hnw : a.toNat + 40 ≤ 2 ^ 64) :
        HandlerAuto.MemBelowBoundOr 12884901352 s (s.writeU64 (a + c) v) (fun _ => False) :=
      below_writeU64_at hc hf hnw
    have m0 : HandlerAuto.MemBelowBoundOr 12884901352 sC
        { sC with stackSp := 12884901016 } (fun _ => False) := MemBelowBoundOr.refl _ _ _
    have m1 : HandlerAuto.MemBelowBoundOr 12884901352 sC s1 (fun _ => False) :=
      ((((m0.trans_same (wStep _ 12884901016 0 ammF.progId (by decide) (by decide) (by decide))).trans_same
        (wStep _ 12884901016 8 ammF.mktArr (by decide) (by decide) (by decide))).trans_same
        (wStep _ 12884901016 16 ammF.k (by decide) (by decide) (by decide))).trans_same
        (wStep _ 12884901016 24 ammF.afterMkts (by decide) (by decide) (by decide))).trans_same
        (wStep _ 12884901016 32 1 (by decide) (by decide) (by decide))
    have m2 : HandlerAuto.MemBelowBoundOr 12884901352 s1
        { s1 with stackSp := 12884900976 } (fun _ => False) := MemBelowBoundOr.refl _ _ _
    have m3 : HandlerAuto.MemBelowBoundOr 12884901352 sC sA (fun _ => False) :=
      (m1.trans_same m2).trans_same
        (wStep _ 12884900976 32 12884901016 (by decide) (by decide) (by decide))
    exact ((((m3.trans_same (wStep _ ammF.ctxBuf 0 ammF.ixPtr (by decide) (by decide) (by decide))).trans_same
      (wStep _ ammF.ctxBuf 8 ammF.mktArr (by decide) (by decide) (by decide))).trans_same
      (wStep _ ammF.ctxBuf 16 ammF.mcData (by decide) (by decide) (by decide))).trans_same
      (wStep _ ammF.ctxBuf 24 ammF.k (by decide) (by decide) (by decide))).trans_same
      (wStep _ ammF.ctxBuf 32 12884900976 (by decide) (by decide) (by decide))
  refine ⟨sB, hRun, rfl, hSl, hMem, ?_, ?_, ?_, ?_, ?_, hFresh⟩
  · rw [readU64_writeU64_field_disj _ ammF.ctxBuf 0 32 _ (by decide) (by decide) (by decide),
      readU64_writeU64_field_disj _ ammF.ctxBuf 0 24 _ (by decide) (by decide) (by decide),
      readU64_writeU64_field_disj _ ammF.ctxBuf 0 16 _ (by decide) (by decide) (by decide),
      readU64_writeU64_field_disj _ ammF.ctxBuf 0 8 _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · rw [readU64_writeU64_field_disj _ ammF.ctxBuf 8 32 _ (by decide) (by decide) (by decide),
      readU64_writeU64_field_disj _ ammF.ctxBuf 8 24 _ (by decide) (by decide) (by decide),
      readU64_writeU64_field_disj _ ammF.ctxBuf 8 16 _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · rw [readU64_writeU64_field_disj _ ammF.ctxBuf 16 32 _ (by decide) (by decide) (by decide),
      readU64_writeU64_field_disj _ ammF.ctxBuf 16 24 _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · rw [readU64_writeU64_field_disj _ ammF.ctxBuf 24 32 _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _

theorem amm_findLeg0 {p : Ptr} {s : SvmState}
    (hA : (Leg.read s (legPtrAt p 0)).active = 1)
    (hM : (Leg.read s (legPtrAt p 0)).marketId = 1) :
    findLegLoop p 1 0 s = .ok 0 s := by
  rw [findLegLoop]
  simp only [show ¬ ((0 : UInt64) ≥ MAX_LEGS) from by decide, ↓reduceDIte]
  have h1 : Leg.get_active (legPtrAt p 0) s = .ok 1 s := by
    unfold Leg.get_active loadU8 rawLoadU8
    exact congrArg (fun v => SvmStep.ok v s) hA
  have h2 : Leg.get_marketId (legPtrAt p 0) s = .ok 1 s := by
    unfold Leg.get_marketId loadU64 rawLoadU64
    exact congrArg (fun v => SvmStep.ok v s) hM
  refine bind_step h1 ?_
  simp only [show ((1 : UInt8) != 0) = true from rfl, ↓reduceIte]
  refine bind_step h2 ?_
  simp only [beq_self_eq_true, ↓reduceIte]
  rfl

theorem wFacts_dec :
    let rL := sideRedVal wMkt.oiLong wMkt.rawBasisLong wLL.rawBasis 100000
    let rS := sideRedVal wMkt.oiShort wMkt.rawBasisShort wLS.rawBasis 100000
    (wMkt.status = STATUS_ACTIVE) ∧ (wMkt.marketId = 1) ∧ (wMkt.markPrice = 1000000) ∧
    (wLL.market = readPubkey ammS0Fast 17179935160) ∧ (wLS.market = readPubkey ammS0Fast 17179935160) ∧
    (wLL.active = 1) ∧ (wLS.active = 1) ∧ (wLL.marketId = 1) ∧ (wLS.marketId = 1) ∧
    (wLL.side = SIDE_LONG) ∧ (wLS.side = SIDE_SHORT) ∧
    (wLL.entryK = kSideOf wLL wMkt) ∧ (wLS.entryK = kSideOf wLS wMkt) ∧
    (wLL.posPnl = 0) ∧ (wLS.posPnl = 0) ∧
    (0 < wMkt.oiLong.toNat) ∧ (0 < wMkt.oiShort.toNat) ∧
    (wMkt.oiLong ≤ wMkt.rawBasisLong) ∧ (wMkt.oiShort ≤ wMkt.rawBasisShort) ∧
    (wLL.rawBasis ≤ wMkt.rawBasisLong) ∧ (wLS.rawBasis ≤ wMkt.rawBasisShort) ∧
    ((100000 : UInt64) ≤ sideCapVal wMkt.oiLong wMkt.rawBasisLong wLL.rawBasis) ∧
    ((100000 : UInt64) ≤ sideCapVal wMkt.oiShort wMkt.rawBasisShort wLS.rawBasis) ∧
    (rL = wLL.rawBasis) ∧ (rS = wLS.rawBasis) ∧
    (1 ≤ wMkt.activeLegs.toNat) ∧ (1 ≤ (debitedMkt wMkt wLL rL).activeLegs.toNat) ∧
    SyncFits wLL wMkt wHL ∧ SyncFits wLS wMkt wHS ∧
    ((if (settledHdr wHL wLL wMkt).totalMm ≥ (settledLeg wHL wLL wMkt 10).cachedMm
      then (settledHdr wHL wLL wMkt).totalMm - (settledLeg wHL wLL wMkt 10).cachedMm else 0).toNat +
      wMkt.minMm.toNat < 2 ^ 64) ∧
    ((if (settledHdr wHL wLL wMkt).totalIm ≥ (settledLeg wHL wLL wMkt 10).cachedIm
      then (settledHdr wHL wLL wMkt).totalIm - (settledLeg wHL wLL wMkt 10).cachedIm else 0).toNat +
      wMkt.minMm.toNat < 2 ^ 64) ∧
    ((if (settledHdr wHS wLS wMkt).totalMm ≥ (settledLeg wHS wLS wMkt 10).cachedMm
      then (settledHdr wHS wLS wMkt).totalMm - (settledLeg wHS wLS wMkt 10).cachedMm else 0).toNat +
      wMkt.minMm.toNat < 2 ^ 64) ∧
    ((if (settledHdr wHS wLS wMkt).totalIm ≥ (settledLeg wHS wLS wMkt 10).cachedIm
      then (settledHdr wHS wLS wMkt).totalIm - (settledLeg wHS wLS wMkt 10).cachedIm else 0).toNat +
      wMkt.minMm.toNat < 2 ^ 64) ∧
    SyncFits (debitedLeg (settledLeg wHL wLL wMkt 10) rL)
      (debitedMkt (baseRedMktAdl wMkt 100000 rL rS) (settledLeg wHL wLL wMkt 10) rL) (settledHdr wHL wLL wMkt) ∧
    SyncFits (debitedLeg (settledLeg wHS wLS wMkt 10) rS)
      (reducedMktAdl wMkt wLL wLS 100000 rL rS) (settledHdr wHS wLS wMkt) ∧
    execSpreadNat 100000 1000000 wMkt.markPrice.toNat < 2 ^ 64 ∧
    (ammS0Fast.readU8 (17179956328 + 2) = 1) ∧ (ammS0Fast.readU8 (17179956328 + 3) = 1) ∧
    (ammS0Fast.readU64 (17179956328 + 4) = 100000) ∧ (ammS0Fast.readU64 (17179956328 + 12) = 990000) := by
  dsimp only
  unfold SyncFits
  repeat' apply And.intro
  all_goals decide +kernel

#print axioms amm_backSetup_ok
#print axioms wFacts_dec

end Percolator.Verify.TypedVaultLpOracleAmmBack

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOracleAmmBack."
