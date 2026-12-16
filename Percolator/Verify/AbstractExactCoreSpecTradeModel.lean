import Percolator.Verify.AbstractExactCoreSpecTradeState

/-!
# Pure record-level `TradeState` models for the Core `Trade` kernels

Compositional post-state functions over `TradeState`: per-side leg debit / credit (with the margin
sync), and `bilatModel` for `bilateralReduceCore`. No `SvmState` appears in this leaf, so the invariant
towers can reason about `Trade` in pure algebra.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractExactCoreSpecTradeModel
open Percolator.Verify.AbstractReduceOnlyCoreHelpers

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.AbstractExactCoreSpecTradeLeg Percolator.Verify.AbstractExactCoreSpecTradeState

/-- `debitLegRaw` on the long portfolio's leg. -/
def debitL (T : TradeState) (raw cur : UInt64) : TradeState :=
  { T with mkt := debitedMkt T.mkt T.legL raw
           hdrL := syncHdr (debitedMkt T.mkt T.legL raw) T.hdrL (debitedLeg T.legL raw)
           legL := syncLeg (debitedMkt T.mkt T.legL raw) T.hdrL (debitedLeg T.legL raw) cur }

/-- `debitLegRaw` on the short portfolio's leg. -/
def debitS (T : TradeState) (raw cur : UInt64) : TradeState :=
  { T with mkt := debitedMkt T.mkt T.legS raw
           hdrS := syncHdr (debitedMkt T.mkt T.legS raw) T.hdrS (debitedLeg T.legS raw)
           legS := syncLeg (debitedMkt T.mkt T.legS raw) T.hdrS (debitedLeg T.legS raw) cur }

/-- `creditLegRaw` on the long portfolio's leg. -/
def creditL (T : TradeState) (side : UInt8) (raw cur : UInt64) : TradeState :=
  { T with mkt := creditedMkt T.mkt T.legL
           hdrL := syncHdr (creditedMkt T.mkt T.legL) T.hdrL (creditedRaw T.mkt T.legL side raw)
           legL := syncLeg (creditedMkt T.mkt T.legL) T.hdrL (creditedRaw T.mkt T.legL side raw) cur }

/-- `creditLegRaw` on the short portfolio's leg. -/
def creditS (T : TradeState) (side : UInt8) (raw cur : UInt64) : TradeState :=
  { T with mkt := creditedMkt T.mkt T.legS
           hdrS := syncHdr (creditedMkt T.mkt T.legS) T.hdrS (creditedRaw T.mkt T.legS side raw)
           legS := syncLeg (creditedMkt T.mkt T.legS) T.hdrS (creditedRaw T.mkt T.legS side raw) cur }

/-- Pure post-state of `bilateralReduceCore` on `T` (parametric in the raw reductions): the six-field
    market write `baseRedMktAdl`, then the long debit, then the short debit. -/
def bilatModel (T : TradeState) (qty redL redS cur : UInt64) : TradeState :=
  debitS (debitL { T with mkt := baseRedMktAdl T.mkt qty redL redS } redL cur) redS cur

/-- The `require`s a successful `bilateralReduceCore` run establishes on the pre-state records. -/
structure BilatGuards (M : Market) (LL LS : Leg) (qty redL redS : UInt64) : Prop where
  qtyL : qty ≤ M.oiLong
  qtyS : qty ≤ M.oiShort
  posL : 0 < redL
  posS : 0 < redS
  mktL : redL ≤ M.rawBasisLong
  mktS : redS ≤ M.rawBasisShort
  legL : redL ≤ LL.rawBasis
  legS : redS ≤ LS.rawBasis
  adlL : M.oiLong - qty ≤ M.rawBasisLong - redL
  adlS : M.oiShort - qty ≤ M.rawBasisShort - redS

/-- Everything a successful `bilateralReduceCore` run establishes on the pre-state records. -/
structure BilatOk (T : TradeState) (qty redL redS : UInt64) : Prop where
  guards : BilatGuards T.mkt T.legL T.legS qty redL redS
  debitL : DebitOk (baseRedMktAdl T.mkt qty redL redS) T.hdrL T.legL redL
  debitS : DebitOk (debitedMkt (baseRedMktAdl T.mkt qty redL redS) T.legL redL) T.hdrS T.legS redS

/-- The bounds a successful `sideCapAndRedU64 oi rMkt rLeg qty` establishes on its result `red`. -/
def SideCapOk (oi rMkt rLeg qty red : UInt64) : Prop :=
  qty.toNat ≤ oi.toNat ∧ 0 < rMkt.toNat ∧ 0 < red.toNat ∧ red.toNat ≤ rLeg.toNat ∧
  red.toNat ≤ rMkt.toNat ∧ qty.toNat * rMkt.toNat ≤ red.toNat * oi.toNat

/-- Leg after `freeLegIfEmpty`: zeroed iff it is an active, flat, fully settled and unlocked slot. -/
def freedLeg (L : Leg) : Leg :=
  if L.active ≠ 0 ∧ L.side = SIDE_FLAT ∧ L.rawBasis = 0 ∧ L.posPnl = 0 ∧ L.lockedMm = 0 then zeroLeg
  else L

/-- `freeLegIfEmpty` on the long portfolio's leg. -/
def freeL (T : TradeState) : TradeState := { T with legL := freedLeg T.legL }

/-- `freeLegIfEmpty` on the short portfolio's leg. -/
def freeS (T : TradeState) : TradeState := { T with legS := freedLeg T.legS }

end Percolator.Verify.AbstractExactCoreSpecTradeModel

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecTradeModel."
