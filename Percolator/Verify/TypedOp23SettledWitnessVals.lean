import Percolator.Verify.TypedOp23SettledWitnessFixture

/-!
Literal struct constants and single-shot kernel evaluation bridge (`wLoop_vals`) for the
Issue #145 winning-long Op 23 non-vacuity witness.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledWitnessVals

open LeanSVM LeanSVM.Input LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23SettledWitnessFixture

def wDDataV : Ptr := 17179869280
def wTakerDataV : Ptr := 17179879752
def wLpDataV : Ptr := 17179901400
def wMcDataV : Ptr := 17179923048
def wCtxBufV : Ptr := 12884901312
def wMktArrV : Ptr := 12884901784
def wIxPtrV : Ptr := 17179944232
def wArgsBufV : Ptr := 12884900976
def wMktAccV : AccountView := 17179933424
def wFreshCtxV : Ptr := 12884901016

def wOffer0 : MatcherOffer :=
  ⟨1, wIxPtrV, wMktArrV, wMcDataV, wArgsBufV, wMktAccV, 1, 1, 1000000, 0⟩

def wD0Val : Dex :=
  ⟨MAGIC_DEX, 0, 0, 6, 0, wMintKey, wVaultKey, 2, 3, 650000, 600000, 0, 50000, 0, 0⟩

def wM0Val : Market :=
  ⟨MAGIC_MARKET, 0, 0, 1, wDexKey, wOracleKey, 1000000, 100, 0, 100, 1000,
   1000, 500, 0, 0, 1000, 10000000, 50000, 0, 500, 0,
   1000000, 1000000, 1000000, 1000000, ADL_ONE, ADL_ONE,
   K_ZERO + 10000000, K_ZERO - 10000000, 0, 0, 2, 10000,
   0, ⟨0, 0, 0, 0⟩, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0⟩

def wHt0Val : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 1, 50000, wDexKey, wTakerOwnerKey, 200000, 50000, 100000, ⟨0, 0, 0, 0⟩⟩

def wHlp0Val : PortfolioHeader :=
  ⟨MAGIC_PORTFOLIO, 1, 2, 50000, wDexKey, wLpOwnerKey, 300000, 50000, 100000, wMatcherCtxKey⟩

def wLL0Val : Leg :=
  ⟨1, SIDE_LONG, 0, 0, 1, wMktKey, 1000000, K_ZERO, 500, 50000, 100000, 100, 50000⟩

def wLS0Val : Leg :=
  ⟨1, SIDE_SHORT, 0, 0, 1, wMktKey, 1000000, K_ZERO, 0, 50000, 100000, 100, 50000⟩

/-- Single kernel evaluation bridging `wFront` and `wStateLoop` to literal constants. -/
theorem wLoop_vals :
    wFront.dData = wDDataV ∧ wFront.takerData = wTakerDataV ∧ wFront.lpData = wLpDataV ∧
    wFront.mcData = wMcDataV ∧ wFront.ctxBuf = wCtxBufV ∧ wFront.mktArr = wMktArrV ∧
    wFront.k = 1 ∧ wStateLoop.stackSp = wArgsBufV ∧ wStateLoop.slot = 100 ∧
    wStateLoop.readU64 (wCtxBufV + 0) = wIxPtrV ∧
    wStateLoop.readU64 (wCtxBufV + 8) = wMktArrV ∧
    wStateLoop.readU64 (wCtxBufV + 16) = wMcDataV ∧
    wStateLoop.readU64 (wCtxBufV + 24) = 1 ∧
    wStateLoop.readU64 (wCtxBufV + 32) = wArgsBufV ∧
    wStateLoop.readU64 (wMktArrV + 0 * 8) = wMktAccV ∧
    wStateLoop.readU8 (wIxPtrV + (2 + 0 * 18)) = 1 ∧
    wStateLoop.readU8 (wIxPtrV + (2 + 0 * 18 + 1)) = 1 ∧
    wStateLoop.readU64 (wIxPtrV + (2 + 0 * 18 + 2)) = 1000000 ∧
    wStateLoop.readU64 (wIxPtrV + (2 + 0 * 18 + 10)) = 0 ∧
    wStateLoop.readU64 (wArgsBufV + TradeArgs.freshCtxOff) = wFreshCtxV ∧
    wStateLoop.readU64 (wMcDataV + 16 + UInt64.ofNat 0 * 16) = 1001000 ∧
    wStateLoop.readU64 (wMcDataV + 16 + UInt64.ofNat 0 * 16 + 8) = 1000000 ∧
    Dex.read wStateLoop wDDataV = wD0Val ∧
    Market.read wStateLoop (AccountView.dataPtr wMktAccV) = wM0Val ∧
    PortfolioHeader.read wStateLoop wTakerDataV = wHt0Val ∧
    PortfolioHeader.read wStateLoop wLpDataV = wHlp0Val ∧
    Leg.read wStateLoop (legPtrAt wTakerDataV 0) = wLL0Val ∧
    Leg.read wStateLoop (legPtrAt wLpDataV 0) = wLS0Val ∧
    readPubkey wStateLoop (AccountView.keyPtr wMktAccV) = wMktKey ∧
    (Leg.read wStateLoop (legPtrAt wLpDataV 1)).active = 0 ∧
    (Leg.read wStateLoop (legPtrAt wLpDataV 2)).active = 0 ∧
    (Leg.read wStateLoop (legPtrAt wLpDataV 3)).active = 0 ∧
    (Leg.read wStateLoop (legPtrAt wLpDataV 4)).active = 0 ∧
    (Leg.read wStateLoop (legPtrAt wLpDataV 5)).active = 0 ∧
    (Leg.read wStateLoop (legPtrAt wLpDataV 6)).active = 0 ∧
    (Leg.read wStateLoop (legPtrAt wLpDataV 7)).active = 0 := by
  decide +kernel

theorem wK_eq_one : wFront.k.toNat = 1 := by
  rw [wLoop_vals.2.2.2.2.2.2.1]
  rfl

theorem wFin_zero (i : Fin wFront.k.toNat) : i.val = 0 := by
  have hi := i.isLt
  have hk := wK_eq_one
  omega

end Percolator.Verify.TypedOp23SettledWitnessVals

#print axioms Percolator.Verify.TypedOp23SettledWitnessVals.wLoop_vals
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledWitnessVals."
