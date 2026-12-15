import Percolator.Verify.AbstractLiqSameMktTxs
import LeanSVM.Verify.Hygiene
/-! # Kernel-Verified 3-Transaction Compiled Same-Market Same-Slot No-Loop Witness (Issue #161)

Exercises compiled `Core.TradeAndLiqOps.handleLiquidate` + `serializeTxWithCpi` + `commitTx` end-to-end across 3
transactions in the same slot (`slot = 100`) on the SAME market.  Tx 1 and Tx 2 are the kernel-checked
`AbstractLiqSameMktTxs.tx1` / `tx2`, Tx 3 is evaluated by the kernel on the closed chain they commit to, and the
headline instantiation feeds all three into `handleLiquidate_partial_after_mixed_mkts_errors`. -/

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.TypedAccounts
open Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify Percolator.Verify.TypedChainComposition Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqPartialBase Percolator.Verify.TypedLiqCrossState Percolator.Verify.TypedLiqPrefix
open Percolator.Verify.AbstractCpiWitnessKit Percolator.Verify.AbstractLiqSameMktKernel
open Percolator.Verify.AbstractLiqSameMktNoLoop Percolator.Verify.AbstractLiqSameMktTxs
namespace Percolator.Verify.AbstractLiqSameMktWitness

private theorem isOkUnit_ok {r : SvmStep Unit} {s : SvmState} (h : r = .ok () s) : isOkUnit r = true := by
  subst h
  rfl
private theorem wB2 : AgaveTxBounds wChain1 wMetas2 wSg2 wIx2 := by
  rw [tx1.2]
  unfold AgaveTxBounds
  decide +kernel
private theorem wB3 : AgaveTxBounds wChain2 wMetas3 wSg1 wIx3 := by
  rw [tx2.2]
  unfold AgaveTxBounds
  decide +kernel

/-! ### Tx 3: the retry on Alice fails with `PErr.positionHealthy`, with and without her capital -/

private theorem err3 : errCodeOf (wRun wAccts2 wMetas3 wSg1 wIx3) = some PErr.positionHealthy := by decide +kernel
private theorem err3Zero : errCodeOf (Core.dispatch ACC_MEM_LO (fastTx (zeroCapChain (chainOf wAccts2)) wMetas3 wSg1
    wIx3 wProgId defaultCpiHandler)) = some PErr.positionHealthy := by decide +kernel
private theorem cap3Zero : (pflOf ((zeroCapChain (chainOf wAccts2)).acctOrEmpty wAliceKey)).capital = 0 := by
  decide +kernel
theorem wStep3_err_positionHealthy :
    errCodeOf wStep3 = some PErr.positionHealthy ∧
    errCodeOf wStep3ZeroCap = some PErr.positionHealthy ∧
    (pflOf (wChain2ZeroCap.acctOrEmpty wAliceKey)).capital = 0 := by
  unfold wStep3 wStep3ZeroCap wChain2ZeroCap
  rw [tx2.2, fastTx_eq, fastTx_eq]
  exact ⟨err3, err3Zero, cap3Zero⟩

/-- Committed-state readbacks after Tx 1 and Tx 2, read off the closed chains. -/
private theorem wReadbacks :
    (legOf (wChain1.acctOrEmpty wAliceKey) 0).rawBasis = 600000 ∧
    (legOf (wChain1.acctOrEmpty wAliceKey) 0).cachedMm = 49 ∧
    (legOf (wChain1.acctOrEmpty wAliceKey) 0).lockedMm = 49 ∧
    (mktOf (wChain2.acctOrEmpty wMktKey)).status = STATUS_ACTIVE ∧
    (mktOf (wChain2.acctOrEmpty wMktKey)).oiLong = 600000 ∧
    (mktOf (wChain2.acctOrEmpty wMktKey)).rawBasisLong = 1000000 ∧
    (mktOf (wChain2.acctOrEmpty wMktKey)).buffer = 900 ∧
    (legOf (wChain2.acctOrEmpty wAliceKey) 0).rawBasis = 600000 := by
  rw [tx1.2, tx2.2]
  decide +kernel

/-- **Kernel-verified 3-transaction witness for Issue #161 (`defaultCpiHandler`).** -/
theorem same_market_three_tx_no_loop_witness :
    ed25519IsOffCurve wTakerOwn = false ∧ isOkUnit wStep1 = true ∧
    (legOf (wChain1.acctOrEmpty wAliceKey) 0).rawBasis = 600000 ∧
    (legOf (wChain1.acctOrEmpty wAliceKey) 0).cachedMm = 49 ∧
    (legOf (wChain1.acctOrEmpty wAliceKey) 0).lockedMm = 49 ∧ isOkUnit wStep2 = true ∧
    (mktOf (wChain2.acctOrEmpty wMktKey)).status = STATUS_ACTIVE ∧
    (mktOf (wChain2.acctOrEmpty wMktKey)).oiLong = 600000 ∧
    (mktOf (wChain2.acctOrEmpty wMktKey)).rawBasisLong = 1000000 ∧
    (mktOf (wChain2.acctOrEmpty wMktKey)).buffer = 900 ∧
    (legOf (wChain2.acctOrEmpty wAliceKey) 0).rawBasis = 600000 ∧
    errCodeOf wStep3 = some PErr.positionHealthy ∧
    (pflOf (wChain2ZeroCap.acctOrEmpty wAliceKey)).capital = 0 ∧
    errCodeOf wStep3ZeroCap = some PErr.positionHealthy ∧ PErr.positionHealthy = 116 :=
  have h3 := wStep3_err_positionHealthy
  have hR := wReadbacks
  ⟨wTakerOwn_onCurve, isOkUnit_ok tx1.1, hR.1, hR.2.1, hR.2.2.1, isOkUnit_ok tx2.1, hR.2.2.2.1, hR.2.2.2.2.1,
    hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2, h3.1, h3.2.2, h3.2.1, rfl⟩

/-- Tx 2 liquidates Bob's first active leg on the market, on the side opposite to Alice's already ADL-reduced one. -/
private theorem wOpp :
    ((legOf (wChain1.acctOrEmpty wBobKey) 0).side == SIDE_LONG) ≠
      ((legOf (wChain1.acctOrEmpty wAliceKey) 0).side == SIDE_LONG) ∧
    (legOf (wChain1.acctOrEmpty wBobKey) 0).active ≠ 0 ∧
    (legOf (wChain1.acctOrEmpty wBobKey) 0).marketId = (mktOf (wChain1.acctOrEmpty wMktKey)).marketId ∧
    (sideOi (legOf (wChain1.acctOrEmpty wAliceKey) 0).side (mktOf (wChain1.acctOrEmpty wMktKey))).toNat <
      (sideRaw (legOf (wChain1.acctOrEmpty wAliceKey) 0).side (mktOf (wChain1.acctOrEmpty wMktKey))).toNat := by
  rw [tx1.2]
  decide +kernel

/-- Concrete `MixedMktLiqSeq` witness: 1 same-market opposite-side mode-0 step (Tx 2 on Bob). -/
def wMixedSeq :
    MixedMktLiqSeq wProgId wMktKey wAliceKey (legOf (wChain1.acctOrEmpty wAliceKey) 0)
      (mktOf (wChain1.acctOrEmpty wMktKey)) (mktOf (wChain2.acctOrEmpty wMktKey)) wChain1 wChain2 :=
  .consSame
    (SameMktLiqStep.of_opp_safe wMetas2 wSg2 wIx2 defaultCpiHandler wPost2
      wB2 (defaultCpiHandler_satisfies_cpiPolicyAgave wProgId)
      ((dispatch_eq_handleLiquidate wB2 (by decide) (by decide)).symm.trans tx2.1)
      (fun _ => rfl) (by decide) rfl rfl
      (fun _ j _ _ _ hFirst =>
        match j with
        | 0 => wOpp.1
        | k + 1 => (hFirst 0 (Nat.zero_lt_succ k)).elim (fun hZ => absurd hZ wOpp.2.1)
          (fun hNe => absurd wOpp.2.2.1 hNe))
      (Or.inr (Or.inl wOpp.2.2.2)))
    (.nil _ _)

/-! ### Tx 1 is a partial close: every `LiqCallBound` witness is pinned to the kernel-evaluated run -/

private instance : Inhabited LeanSVM.ByteSlice := ⟨⟨0, 0⟩⟩
attribute [local irreducible] valD stepPost fastTx

private theorem wPartial {b : TxSlotBundle wChain0 wMetas1 wSg1 wIx1 wProgId 7} {slice : LeanSVM.ByteSlice}
    {mode side : UInt8} {reqQty rawB slotIdx curSlot mid shortfall : UInt64} {sIn sSettle : SvmState}
    (h : LiqCallBound defaultCpiHandler b slice mode side reqQty rawB slotIdx curSlot mid shortfall sIn sSettle) :
    slotIdx = 0 ∧ (liqRawClose shortfall (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
      (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm reqQty rawB).toNat < rawB.toNat := by
  unfold LiqCallBound at h
  have hD (i : Nat) : b.dataPtr i =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs (chainOf wAccts0) wMetas1 wSg1) i) := rfl
  simp only [hD, show b.sPreCpi defaultCpiHandler = fastTx (chainOf wAccts0) wMetas1 wSg1 wIx1 wProgId
    defaultCpiHandler from fastTx_eq ..] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9⟩ := h
  have hS : slice = (valD (TradeAndLiqOps.LiquidateBaseAccs.unpack ACC_MEM_LO (fastTx (chainOf wAccts0) wMetas1 wSg1
      wIx1 wProgId defaultCpiHandler))).2.2.2.2.2.2.2.1 := by rw [← (ok_pin h1).1]
  subst hS
  obtain ⟨rfl, -⟩ := ok_pin h2
  obtain ⟨rfl, -⟩ := ok_pin h3
  obtain ⟨rfl, rfl⟩ := ok_pin h4
  obtain ⟨rfl, -⟩ := ok_pin h5
  obtain ⟨rfl, -⟩ := ok_pin h6
  obtain ⟨rfl, -⟩ := ok_pin h8
  obtain ⟨rfl, rfl⟩ := ok_pin h9
  decide +kernel

/-- **Direct instantiation of the Issue #161 headline theorem** on the concrete 3-tx witness. -/
theorem same_market_three_tx_headline_instantiation :
    ∃ (code : UInt64) (st : SvmState), wStep3 = .err code st := by
  obtain ⟨b, slice, mode, side, reqQty, rawB, slotIdx, curSlot, mid, shortfall, sIn, sSettle,
      hBind, _, hPart⟩ :=
    handleLiquidate_partial_after_mixed_mkts_errors wB1
      (defaultCpiHandler_satisfies_cpiPolicyAgave wProgId) (by decide) (by decide)
      ((dispatch_eq_handleLiquidate wB1 (by decide) (by decide)).symm.trans tx1.1)
  obtain ⟨rfl, hLt⟩ := wPartial hBind
  obtain ⟨code, st, hErr⟩ := hPart hLt wMixedSeq wB3 (fun _ _ => ⟨rfl, rfl⟩)
  exact ⟨code, st, (dispatch_eq_handleLiquidate wB3 (by decide) (by decide)).trans hErr⟩

end Percolator.Verify.AbstractLiqSameMktWitness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqSameMktWitness."
