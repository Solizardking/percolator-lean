import Percolator.Verify.AbstractOp23SettledBatchModel

/-!
Sibling-market frame predicate `BatchOtherMkts` and post-offer market state `batchPostMkt` for
multi-offer (`k ≥ 2`) Op 23 batches, preserving every non-current market (`r < i` post-trade,
`r > i` untouched pre-trade) across `multiGateL` / `multiGateS` freshness checks.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledBatchMktFrame

open LeanSVM Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.AbstractOp23SettledBatchModel

/-- Post-trade `Market` state for offer `r` in a `k`-offer batch. -/
def batchPostMkt {k : Nat} (curSlot : UInt64) (D0 : Dex) (Ht0 Hlp0 : PortfolioHeader)
    (off : Fin k → BatchFoldOffer) (r : Fin k) : Market :=
  let st := batchFold curSlot D0 Ht0 Hlp0 off r.val (Nat.le_of_lt r.isLt)
  let f := off r
  postTradeMkt f.M (batchHdrL st.2.1 st.2.2 f.mode f.takerIsLong)
    (batchHdrS st.2.1 st.2.2 f.mode f.takerIsLong) f.LL f.LS f.qty

/-- Exact state of all sibling batch markets `r ≠ i` at offer `i`: completed offers `r < i` hold
    `batchPostMkt`, while not-yet-processed offers `r > i` still hold their initial `M`. -/
def BatchOtherMkts {k : Nat} (curSlot : UInt64) (D0 : Dex) (Ht0 Hlp0 : PortfolioHeader)
    (off : Fin k → BatchFoldOffer) (mktData : Fin k → Ptr) (i : Fin k) (t : SvmState) : Prop :=
  (∀ r : Fin k, r.val < i.val →
    Market.read t (mktData r) = batchPostMkt curSlot D0 Ht0 Hlp0 off r) ∧
  (∀ r : Fin k, i.val < r.val → Market.read t (mktData r) = (off r).M)

end Percolator.Verify.AbstractOp23SettledBatchMktFrame

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledBatchMktFrame." (allowEmpty := true)
