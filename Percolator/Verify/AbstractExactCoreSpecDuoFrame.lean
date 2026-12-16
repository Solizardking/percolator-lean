import Percolator.Verify.AbstractExactCoreSpecDuo
import LeanSVM.Verify.Hygiene
/-!
# Frame facts of the exact bilateral reduction model (Issue #171, keystone)

Reusable projections of `debitQ` and `bilatQ`: the dex is untouched, the market only changes in the
six written position fields and `activeLegs`, so identity, index, and status fields are frozen.
Proved generically in the written values, so no consumer unfolds the margin resync.
-/
namespace Percolator.Verify.AbstractExactCoreSpecDuoFrame
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecSettleModel Percolator.Verify.AbstractExactCoreSpecSettle
open Percolator.Verify.AbstractExactCoreSpecLegRaw Percolator.Verify.AbstractExactCoreSpecDuo

/-- `debitQ` never touches the dex. -/
theorem debitQ_dex (q : Quad) (r cs : UInt64) : (debitQ q r cs).dex = q.dex := by
  unfold debitQ debitPre
  split
  all_goals rfl

/-- `debitQ` changes at most `activeLegs` of the market. -/
theorem debitQ_mkt (q : Quad) (r cs : UInt64) :
    (debitQ q r cs).mkt = { q.mkt with activeLegs := (debitQ q r cs).mkt.activeLegs } := by
  unfold debitQ debitPre
  split
  all_goals rfl

/-- `debitQ` keeps `activeLegs` or drops it by one, exactly when the slot empties. -/
theorem debitQ_activeLegs (q : Quad) (r cs : UInt64) :
    (debitQ q r cs).mkt.activeLegs =
      if (q.leg.rawBasis - r == 0) = true then q.mkt.activeLegs - 1 else q.mkt.activeLegs := by
  unfold debitQ debitPre
  split
  all_goals rfl

/-- Two successive `activeLegs`-only market updates compose into one. -/
theorem mkt_activeLegs_trans {M K N : Market} (hK : K = { M with activeLegs := K.activeLegs })
    (hN : N = { K with activeLegs := N.activeLegs }) : N = { M with activeLegs := N.activeLegs } :=
  hN.trans (by rw [hK])

/-- The bilateral reduction never touches the dex. -/
theorem bilatQ_dex (x : Duo) (oiL oiS rL rS adlL adlS redL redS cs : UInt64) :
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).dex = x.dex :=
  (debitQ_dex _ redS cs).trans (debitQ_dex _ redL cs)

/-- The bilateral reduction changes no market field other than the six written ones and `activeLegs`. -/
theorem bilatQ_mkt (x : Duo) (oiL oiS rL rS adlL adlS redL redS cs : UInt64) :
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).mkt =
      { bilatMkt x.mkt oiL oiS rL rS adlL adlS with
        activeLegs := (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).mkt.activeLegs } := by
  exact mkt_activeLegs_trans (K := (bilatL x oiL oiS rL rS adlL adlS redL cs).mkt)
    (debitQ_mkt _ redL cs) (debitQ_mkt _ redS cs)

/-- The six position fields of the post-market are exactly the written values. -/
theorem bilatQ_mkt_pos (x : Duo) (oiL oiS rL rS adlL adlS redL redS cs : UInt64) :
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).mkt.oiLong = oiL ∧
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).mkt.oiShort = oiS ∧
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).mkt.rawBasisLong = rL ∧
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).mkt.rawBasisShort = rS ∧
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).mkt.adlLong = adlL ∧
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).mkt.adlShort = adlS := by
  rw [bilatQ_mkt]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The bilateral reduction leaves the market identity, both `K` indices, and the status alone. -/
theorem bilatQ_mkt_frozen (x : Duo) (oiL oiS rL rS adlL adlS redL redS cs : UInt64) :
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).mkt.magic = x.mkt.magic ∧
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).mkt.dex = x.mkt.dex ∧
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).mkt.marketId = x.mkt.marketId ∧
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).mkt.kLong = x.mkt.kLong ∧
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).mkt.kShort = x.mkt.kShort ∧
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).mkt.status = x.mkt.status := by
  rw [bilatQ_mkt]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The long records of the bilateral reduction are the long debit on the rewritten market. -/
theorem bilatQ_long (x : Duo) (oiL oiS rL rS adlL adlS redL redS cs : UInt64) :
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).hdrL =
      (debitQ ⟨x.dex, bilatMkt x.mkt oiL oiS rL rS adlL adlS, x.hdrL, x.legL⟩ redL cs).hdr ∧
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).legL =
      (debitQ ⟨x.dex, bilatMkt x.mkt oiL oiS rL rS adlL adlS, x.hdrL, x.legL⟩ redL cs).leg :=
  ⟨rfl, rfl⟩

/-- The short records of the bilateral reduction are the short debit on the market the long debit left. -/
theorem bilatQ_short (x : Duo) (oiL oiS rL rS adlL adlS redL redS cs : UInt64) :
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).hdrS =
      (debitQ ⟨x.dex, (bilatL x oiL oiS rL rS adlL adlS redL cs).mkt, x.hdrS, x.legS⟩ redS cs).hdr ∧
    (bilatQ x oiL oiS rL rS adlL adlS redL redS cs).legS =
      (debitQ ⟨x.dex, (bilatL x oiL oiS rL rS adlL adlS redL cs).mkt, x.hdrS, x.legS⟩ redS cs).leg := by
  have hd : (bilatL x oiL oiS rL rS adlL adlS redL cs).dex = x.dex := debitQ_dex _ redL cs
  exact ⟨congrArg (fun D => (debitQ ⟨D, _, x.hdrS, x.legS⟩ redS cs).hdr) hd,
    congrArg (fun D => (debitQ ⟨D, _, x.hdrS, x.legS⟩ redS cs).leg) hd⟩

end Percolator.Verify.AbstractExactCoreSpecDuoFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecDuoFrame."
