/-
  Issue #161 (Kernel-Verified 3-Transaction Compiled Same-Market Same-Slot No-Loop Witness):
  Exercises compiled `Core.TradeAndLiqOps.handleLiquidate` + `serializeTxWithCpi` + `commitTx`
  end-to-end across 3 transactions in the same slot (`slot = 100`) on the SAME market:
  1. Tx 1: Partial mode-1 liquidation of Alice (`LONG 1_000_000 -> 600_000`) on an ADL-reduced
     side (`oiLong = 800_000 < 1_000_000 = rawBasisLong`, `status = STATUS_ACTIVE`, `buffer = 1000`).
  2. Tx 2: Same-market opposite-side mode-0 bankruptcy liquidation of Bob (`SHORT 200_000`) on `c1`,
     triggering active proportional ADL (`oiLong: 800_000 -> 600_000`, `buffer: 1000 -> 900`,
     `status` stays `STATUS_ACTIVE`).
  3. Tx 3: Retry of compiled `handleLiquidate` on Alice on `c2` reverts with exact error code
     `PErr.positionHealthy` (`116`) — even if Alice's `freeCap` is drained to `0` in between!
-/
import Percolator.Verify.TypedLiqSameMktWitnessTx3
import Percolator.Verify.TypedLiqSameMktNoLoop
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedWindDownTrace
open Percolator.Verify Percolator.Verify.TypedChainComposition Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqCrossState
open Percolator.Verify.TypedLiqSameMktNoLoop Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqChainCommit Percolator.Verify.TypedLiqMode1Chain
open Percolator.Verify.TypedLiquidationExists Percolator.Verify.TypedLiqMode1StackFrame
open Percolator.Verify.TypedLiqSameMktWitnessData Percolator.Verify.TypedLiqSameMktWitnessDecode
open Percolator.Verify.TypedLiqSameMktWitnessTx1Prep Percolator.Verify.TypedLiqSameMktWitnessTx1
open Percolator.Verify.TypedLiqSameMktWitnessTx2Prep Percolator.Verify.TypedLiqSameMktWitnessTx2
open Percolator.Verify.TypedLiqSameMktWitnessTx3

namespace Percolator.Verify.TypedLiqSameMktWitness

attribute [local irreducible] serializeTx

private theorem wB2 : AgaveTxBounds wChain1 wMetas2 wSg2 wIx2 :=
  agaveTxBounds_of_sizes_eq wBounds0.2.1 wStep1_constructive.2.2.2.2.2.1

private theorem wB3 : AgaveTxBounds wChain2 wMetas3 wSg1 wIx3 :=
  agaveTxBounds_of_sizes_eq wBounds0.2.2 wStep2_constructive.2.2.2.2

private theorem wAlice1Leg : legOf (wChain1.acctOrEmpty wAliceKey) 0 = wAL1Post := by
  obtain ⟨a1, ha1, _, _, _, ha1L0, _⟩ := wStep1_constructive.2.2.2.1
  unfold legOf Chain.acctOrEmpty
  rw [ha1]
  exact ha1L0

private theorem wMkt1Val : mktOf (wChain1.acctOrEmpty wMktKey) = TypedLiqMode1Exists.bumped wM1Val := by
  obtain ⟨m1, hm1, _, _, hm1Rd⟩ := wStep1_constructive.2.2.1
  unfold mktOf Chain.acctOrEmpty
  rw [hm1]
  exact hm1Rd

private theorem wMkt2Val : mktOf (wChain2.acctOrEmpty wMktKey) = wM2Post := by
  obtain ⟨m2, hm2, _, _, hm2Rd⟩ := wStep2_constructive.2.2.1
  unfold mktOf Chain.acctOrEmpty
  rw [hm2]
  exact hm2Rd

private theorem wBob1Leg : legOf (wChain1.acctOrEmpty wBobKey) 0 = wBL1Val := by
  have hB : wChain1.accts wBobKey = some ⟨wBobKey, wProgId, 1000000, wBobData, false⟩ :=
    (wStep1_constructive.2.2.2.2.1 wBobKey (by decide) (by decide) (by decide)).trans
      wChain0_accts_core.2.2.2.2.2.2.1
  unfold legOf Chain.acctOrEmpty
  rw [hB]
  exact wDecode0.2.2.2.2.2.2.1

private theorem wAlice2Eq : wChain2.acctOrEmpty wAliceKey = wChain1.acctOrEmpty wAliceKey := by
  unfold Chain.acctOrEmpty
  rw [wStep2_constructive.2.2.2.1 wAliceKey (by decide) (by decide) (by decide)]

private theorem isOkUnit_ok {r : SvmStep Unit} {s : SvmState} (h : r = .ok () s) :
    isOkUnit r = true := by
  subst h
  rfl

/-- **Kernel-verified 3-transaction witness for Issue #161 (using `defaultCpiHandler`):**
    1. Compiled Tx 1 partially liquidates Alice (`LONG 1_000_000 -> 600_000`, `cachedMm = lockedMm = 49`).
    2. Compiled Tx 2 runs a same-market opposite-side mode-0 bankruptcy on Bob (`SHORT 200_000`),
       executing active proportional ADL (`oiLong: 800_000 -> 600_000`, `buffer: 1000 -> 900`,
       `status = STATUS_ACTIVE`) while leaving Alice's leg untouched.
    3. Compiled Tx 3 retries `handleLiquidate` on Alice in the same slot (`slot = 100`) and reverts
       with exact error code `PErr.positionHealthy` (`116`) — both on `wChain2` (`freeCap = 11`)
       and on `wChain2ZeroCap` (`freeCap = 0`, isolated firewall only). -/
theorem same_market_three_tx_no_loop_witness :
    ed25519IsOffCurve wTakerOwn = false ∧
    isOkUnit wStep1 = true ∧
    (legOf (wChain1.acctOrEmpty wAliceKey) 0).rawBasis = 600000 ∧
    (legOf (wChain1.acctOrEmpty wAliceKey) 0).cachedMm = 49 ∧
    (legOf (wChain1.acctOrEmpty wAliceKey) 0).lockedMm = 49 ∧
    isOkUnit wStep2 = true ∧
    (mktOf (wChain2.acctOrEmpty wMktKey)).status = STATUS_ACTIVE ∧
    (mktOf (wChain2.acctOrEmpty wMktKey)).oiLong = 600000 ∧
    (mktOf (wChain2.acctOrEmpty wMktKey)).rawBasisLong = 1000000 ∧
    (mktOf (wChain2.acctOrEmpty wMktKey)).buffer = 900 ∧
    (legOf (wChain2.acctOrEmpty wAliceKey) 0).rawBasis = 600000 ∧
    errCodeOf wStep3 = some PErr.positionHealthy ∧
    (pflOf (wChain2ZeroCap.acctOrEmpty wAliceKey)).capital = 0 ∧
    errCodeOf wStep3ZeroCap = some PErr.positionHealthy ∧
    PErr.positionHealthy = 116 := by
  have h3 := wStep3_err_positionHealthy
  refine ⟨wTakerOwn_onCurve,
    isOkUnit_ok wStep1_constructive.1,
    (congrArg Leg.rawBasis wAlice1Leg).trans rfl,
    (congrArg Leg.cachedMm wAlice1Leg).trans rfl,
    (congrArg Leg.lockedMm wAlice1Leg).trans rfl,
    isOkUnit_ok wStep2_constructive.1,
    (congrArg Market.status wMkt2Val).trans rfl,
    (congrArg Market.oiLong wMkt2Val).trans rfl,
    (congrArg Market.rawBasisLong wMkt2Val).trans rfl,
    (congrArg Market.buffer wMkt2Val).trans rfl,
    (congrArg (fun a => (legOf a 0).rawBasis) wAlice2Eq).trans
      ((congrArg Leg.rawBasis wAlice1Leg).trans rfl),
    h3.1, h3.2.2, h3.2.1, rfl⟩

/-- Concrete `MixedMktLiqSeq` witness: 1 same-market opposite-side mode-0 step (Tx 2 on Bob)
    under `defaultCpiHandler` (`CpiPolicyAgave`), with zero `hNotTaker` hypothesis needed. -/
def wMixedSeq :
    MixedMktLiqSeq wProgId wMktKey wAliceKey (legOf (wChain1.acctOrEmpty wAliceKey) 0)
      (mktOf (wChain1.acctOrEmpty wMktKey)) (mktOf (wChain2.acctOrEmpty wMktKey)) wChain1 wChain2 :=
  .consSame
    (SameMktLiqStep.of_opp_safe wMetas2 wSg2 wIx2 defaultCpiHandler wPost2
      wB2 (defaultCpiHandler_satisfies_cpiPolicyAgave wProgId)
      ((dispatch_eq_handleLiquidate wB2 (by decide) (by decide)).symm.trans wStep2_constructive.1)
      (fun _ => rfl) (by decide) rfl rfl
      (fun _ j _ _ _ hFirst => by
        cases j with
        | zero =>
          change ((legOf (wChain1.acctOrEmpty wBobKey) 0).side == SIDE_LONG) ≠
            ((legOf (wChain1.acctOrEmpty wAliceKey) 0).side == SIDE_LONG)
          rw [wBob1Leg, wAlice1Leg]
          decide
        | succ k =>
          rcases hFirst 0 (Nat.zero_lt_succ k) with hZ | hNe
          · change (legOf (wChain1.acctOrEmpty wBobKey) 0).active = 0 at hZ
            rw [wBob1Leg] at hZ
            exact absurd hZ (by decide)
          · change (legOf (wChain1.acctOrEmpty wBobKey) 0).marketId ≠
              (mktOf (wChain1.acctOrEmpty wMktKey)).marketId at hNe
            rw [wBob1Leg, wMkt1Val] at hNe
            exact absurd (by decide) hNe)
      (Or.inr (Or.inl (by
        rw [wAlice1Leg, wMkt1Val]
        decide))))
    (.nil _ _)

/-- **Direct instantiation of the Issue #161 headline theorem**
    (`handleLiquidate_partial_after_mixed_mkts_errors`) on the concrete 3-tx `defaultCpiHandler`
    witness via `wMixedSeq`. -/
theorem same_market_three_tx_headline_instantiation :
    ∃ (code : UInt64) (st : SvmState), wStep3 = .err code st := by
  obtain ⟨b, slice, mode, side, reqQty, rawB, slotIdx, curSlot, mid, shortfall, sIn, sSettle,
      hBind, _, hPart⟩ :=
    handleLiquidate_partial_after_mixed_mkts_errors wBounds0.1
      (defaultCpiHandler_satisfies_cpiPolicyAgave wProgId) (by decide) (by decide)
      ((dispatch_eq_handleLiquidate wBounds0.1 (by decide) (by decide)).symm.trans wStep1_constructive.1)
  have keysN : (wMetas1.map TxAccMeta.key).Nodup := by decide
  let b0 : TxSlotBundle wChain0 wMetas1 wSg1 wIx1 wProgId 7 := mkCanonBundle (k := 7) wBounds0.1 (by decide)
  have nd (j : Fin 7) : b0.nonDup j = true := by
    simp only [b0, mkCanonBundle, Bool.not_eq_true']
    exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup wChain0 _ _ keysN j.val
      (Nat.lt_of_lt_of_le j.isLt (by decide))
  have hPreEq : b.sPreCpi defaultCpiHandler = b0.sPre := by
    unfold TxSlotBundle.sPreCpi TxSlotBundle.sPre
    rw [serializeTxWithCpi_default]
  have hUnp0 : TradeAndLiqOps.LiquidateBaseAccs.unpack ACC_MEM_LO b0.sPre =
      .ok (b0.slotPtr 0, b0.slotPtr 1, b0.slotPtr 2, b0.slotPtr 3, b0.slotPtr 4, b0.slotPtr 5,
        b0.slotPtr 6, ixSlice b0, b0.progIdPtr) b0.sPre := by
    unfold TradeAndLiqOps.LiquidateBaseAccs.unpack
    exact bind_step (fwd_unpack7 b0 PErr.aliasedAccounts (by decide) (fun j _ => nd j)).run rfl
  have hSlEq : slice = ixSlice b0 := by
    have hU := hBind.1
    rw [hPreEq, hUnp0] at hU
    injection hU with hEq _
    simp only [Prod.mk.injEq] at hEq
    exact hEq.2.2.2.2.2.2.2.1.symm
  have hMode1 : mode = 1 := (liq_mode_eq_ix wBounds0.1 hBind.1 hBind.2.1).trans (by decide)
  have hReq400 : reqQty = 400000 := by
    have hLd := hBind.2.2.1
    rw [hPreEq, hSlEq] at hLd
    have hW : loadOptU64 (ixSlice b0).ptr (ixSlice b0).len 2 b0.sPre = .ok 400000 b0.sPre := by
      unfold loadOptU64
      exact congrArg (fun x => SvmStep.ok x b0.sPre) (readIxWord b0 2 (by decide))
    rw [hW] at hLd
    injection hLd with hEq
    exact hEq.symm
  obtain ⟨clk, clock, clockFrame, spClk⟩ := clock_sample b0
  have hClk := hBind.2.2.2.1
  rw [hPreEq, clock] at hClk
  injection hClk with hCur hSInEq
  subst hCur
  subst hSInEq
  have hA := wChain0_accts_core
  have hD := wDecode0
  have ad := slot_acct b0 (i := 0) hA.1
  have am := slot_acct b0 (i := 1) hA.2.1
  have af := slot_acct b0 (i := 2) hA.2.2.1
  have hSz0 : wDexData.size = Dex.size.toNat ∧ wMktData.size = Market.size.toNat ∧
      wAliceData.size = portfolioLayout.totalSize.toNat :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have ds : Dex.size.toNat ≤ (b0.acct 0).data.size := by
    rw [ad, hSz0.1]
    exact Nat.le_refl _
  have ms : Market.size.toNat ≤ (b0.acct 1).data.size := by
    rw [am, hSz0.2.1]
    exact Nat.le_refl _
  have fs : portfolioLayout.totalSize.toNat ≤ (b0.acct 2).data.size := by
    rw [af, hSz0.2.2]
    exact Nat.le_refl _
  have facts (j : Fin 7) := ConstructiveChainAuto.slotFacts b0 j.isLt (nd j)
  have pf := mode0_bundle_frame b0 nd ds ms fs
  have rd : Dex.read b0.sPre (b0.dataPtr 0) = wD1Val :=
    ((facts 0).readStruct (svm_codec Dex) ds).trans (by
      rw [ad]
      exact hD.1)
  have rm : Market.read b0.sPre (b0.dataPtr 1) = wM1Val :=
    ((facts 1).readStruct (svm_codec Market) ms).trans (by
      rw [am]
      exact hD.2.1)
  have rh : PortfolioHeader.read b0.sPre (b0.dataPtr 2) = wA1Val :=
    ((facts 2).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)).trans (by
      rw [af]
      exact hD.2.2.1)
  have leg0 : Leg.read b0.sPre (legPtrAt (b0.dataPtr 2) 0) = wAL1Val := by
    have hL : Leg.read b0.sPre (legPtrAt (b0.dataPtr 2) 0) = portfolioLayout.readSlotBytes wAliceData 0 := by
      simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, af] using!
        TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b0
          (nd 2) fs (by decide) (by decide : (0 : UInt64).toNat < 8)
    exact hL.trans hD.2.2.2.1
  have ctx : Ctx clk clk (b0.dataPtr 0) (b0.dataPtr 1) (b0.dataPtr 2) (legPtrAt (b0.dataPtr 2) 0)
      wD1Val wM1Val wA1Val wAL1Val :=
    let c0 := (show Ctx b0.sPre b0.sPre (b0.dataPtr 0) (b0.dataPtr 1) (b0.dataPtr 2)
      (legPtrAt (b0.dataPtr 2) 0) wD1Val wM1Val wA1Val wAL1Val from
      ⟨rd, rm, rh, leg0, MemStackOr.refl _ _⟩).stackOnly (pf.leg (by decide)) clockFrame
    ⟨c0.rd, c0.rm, c0.rh, c0.rl, MemStackOr.refl _ _⟩
  have hMidEq : mid = 1 := by
    have hM := hBind.2.2.2.2.1
    change Market.get_marketId (b0.dataPtr 1) clk = .ok mid clk at hM
    rw [fieldRun Market.marketId ctx.rm (action := Market.get_marketId (b0.dataPtr 1))] at hM
    injection hM with hEq
    exact hEq.symm
  subst hMidEq
  have hSlot0 : slotIdx = 0 := by
    have hF := hBind.2.2.2.2.2.1
    change findLegLoop (b0.dataPtr 2) 1 0 clk = .ok slotIdx clk at hF
    have hScan : findLegLoop (b0.dataPtr 2) 1 0 clk = .ok 0 clk := by
      rw [findLegLoop]
      exact bind_step (fieldRun Leg.active ctx.rl) (bind_step (fieldRun Leg.marketId ctx.rl) rfl)
    rw [hScan] at hF
    injection hF with hEq
    exact hEq.symm
  subst hSlot0
  have hRawEq : rawB = 1000000 := by
    have hR := hBind.2.2.2.2.2.2.2.1
    change Leg.get_rawBasis (legPtrAt (b0.dataPtr 2) 0) clk = .ok rawB clk at hR
    rw [fieldRun Leg.rawBasis ctx.rl (action := Leg.get_rawBasis (legPtrAt (b0.dataPtr 2) 0))] at hR
    injection hR with hEq
    exact hEq.symm
  subst hRawEq
  have roomClk : StackRoom clk 2048 := ⟨spClk ▸ by decide, spClk ▸ by decide⟩
  obtain ⟨tSet, nM, nI, hSetRun, vM, vI, ct0⟩ := settleAndRefreshLeg_open_settled_exists pf
    (by decide) 100 false ctx (roomClk.mono (by omega)) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hnM : nM = 81 := UInt64.toNat_inj.mp (vM.trans (by decide))
  have hnI : nI = 161 := UInt64.toNat_inj.mp (vI.trans (by decide))
  subst hnM
  subst hnI
  have hReb : lockRebal wAL1Val.lockedMm 81 wA1Val.capital wA1Val.totalLockedMm = (60, 0, 60) := by
    decide
  have hSet := hBind.2.2.2.2.2.2.2.2
  rw [hMode1] at hSet
  change settleAndRefreshLeg (b0.dataPtr 0) (b0.dataPtr 1) (b0.dataPtr 2) 0 100 false clk =
    .ok shortfall sSettle at hSet
  rw [hSetRun] at hSet
  injection hSet with hSfEq hSSetEq
  subst hSfEq
  subst hSSetEq
  have hLt : (liqRawClose 0 (PortfolioHeader.read tSet (b.dataPtr 2)).capital
      (Leg.read tSet (legPtrAt (b.dataPtr 2) 0)).lockedMm reqQty 1000000).toNat < 1000000 := by
    change (liqRawClose 0 (PortfolioHeader.read tSet (b0.dataPtr 2)).capital
      (Leg.read tSet (legPtrAt (b0.dataPtr 2) 0)).lockedMm reqQty 1000000).toNat < 1000000
    rw [hReq400, ct0.rh, ct0.rl, hReb]
    decide
  obtain ⟨code, st, hErr⟩ := hPart hLt wMixedSeq wB3 (fun _ _ => ⟨rfl, rfl⟩)
  exact ⟨code, st, (dispatch_eq_handleLiquidate wB3 (by decide) (by decide)).trans hErr⟩

end Percolator.Verify.TypedLiqSameMktWitness

#print axioms Percolator.Verify.TypedLiqSameMktWitness.same_market_three_tx_no_loop_witness
#print axioms Percolator.Verify.TypedLiqSameMktWitness.same_market_three_tx_headline_instantiation
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktWitness."
