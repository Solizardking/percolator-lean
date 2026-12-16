import Percolator.Verify.TypedOp23SettledBatchInv

/-!
Sibling-market preservation lemmas (`batch_otherMkts_preserved`, `batch_doneMkt_step`) for
`BatchLoopInv` and `multiGateL` / `multiGateS` in multi-offer (`k ≥ 2`) Op 23 batches.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledBatchMktPres
open Percolator.Verify.AbstractReduceOnlyMatcherFront

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.TypedTradeWire3 (QuadWall)
open Percolator.Verify.TypedOp23SettledBatchModel Percolator.Verify.TypedOp23SettledBatchMktFrame
open Percolator.Verify.TypedOp23SettledBatchHyps Percolator.Verify.TypedOp23SettledBatchInv

/-- Sibling batch markets `r ≠ n` are preserved across `u → t` inside offer `n`'s `multiGateL/S`. -/
theorem batch_otherMkts_preserved {f : MatcherFront} {sLoop sN u t : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} (hn : n < f.k.toNat)
    (I : BatchLoopInv B n (Nat.le_of_lt hn) sN) (hSpU : u.stackSp = sN.stackSp)
    (hWrMem : MemStackOr sN u (fun _ => False))
    (hBt : Below u t (QuadWall f.dData (AccountView.dataPtr (B.off ⟨n, hn⟩).o.mkt)
      (offerLongPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)
      (offerShortPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong))) :
    BatchOtherMkts sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun q => (B.off q).toFold)
      (fun r => AccountView.dataPtr (B.off r).o.mkt) ⟨n, hn⟩ t := by
  have hU := hSpU ▸ I.hSp
  have hMemT : MemStackOr u t (QuadWall f.dData (AccountView.dataPtr (B.off ⟨n, hn⟩).o.mkt)
      (offerLongPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)
      (offerShortPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)) :=
    fun x hx => hBt.1 x fun h => hx (h.elim
      (fun hlt => Or.inl (Nat.lt_of_lt_of_le hlt
        (Nat.le_trans hU (Nat.le_trans B.ctxAbove (Nat.le_trans (by omega) B.ctxHi)))))
      Or.inr)
  have hPres (r : Fin f.k.toNat) (hNe : ⟨n, hn⟩ ≠ r) :
      Market.read t (AccountView.dataPtr (B.off r).o.mkt) =
        Market.read sN (AccountView.dataPtr (B.off r).o.mkt) := by
    have h1 := Market.read_eq_of_memStackOr (B.off r).quad.pfL.vm hMemT
      fun x hx hw => mkt_not_in_other_quad B hNe hx hw
    have h2 := Market.read_eq_of_memStackOr (B.off r).quad.pfL.vm hWrMem fun _ _ h => h
    exact h1.trans h2
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have hNe : (⟨n, hn⟩ : Fin f.k.toNat) ≠ r := fun e => by
      have := congrArg Fin.val e
      dsimp only at this
      omega
    exact (hPres r hNe).trans (I.hMktDone r hr)
  · have hNe : (⟨n, hn⟩ : Fin f.k.toNat) ≠ r := fun e => by
      have := congrArg Fin.val e
      dsimp only at this
      omega
    exact (hPres r hNe).trans (I.hMkt r (Nat.le_of_lt hr))

/-- Step update for `BatchLoopInv.hMktDone` from `n` to `n + 1`. -/
theorem batch_doneMkt_step {f : MatcherFront} {sLoop sN u sNext : SvmState}
    (B : BatchStep0Hyps f sLoop) {n : Nat} (hn : n < f.k.toNat)
    (I : BatchLoopInv B n (Nat.le_of_lt hn) sN)
    (hWrMem : MemStackOr sN u (fun _ => False))
    (hWallCore : MemStackOr u sNext (QuadWall f.dData (AccountView.dataPtr (B.off ⟨n, hn⟩).o.mkt)
      (offerLongPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)
      (offerShortPfl f.takerData f.lpData (B.off ⟨n, hn⟩).o.mode (B.off ⟨n, hn⟩).o.takerIsLong)))
    (hMktNow : Market.read sNext (AccountView.dataPtr (B.off ⟨n, hn⟩).o.mkt) =
      batchPostMkt sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun q => (B.off q).toFold) ⟨n, hn⟩)
    (r : Fin f.k.toNat) (hr : r.val < n + 1) :
    Market.read sNext (AccountView.dataPtr (B.off r).o.mkt) =
      batchPostMkt sLoop.slot B.D0 B.Ht0 B.Hlp0 (fun q => (B.off q).toFold) r := by
  by_cases hlt : r.val < n
  · have hNe : (⟨n, hn⟩ : Fin f.k.toNat) ≠ r := fun e => by
      have := congrArg Fin.val e
      dsimp only at this
      omega
    have h1 := Market.read_eq_of_memStackOr (B.off r).quad.pfL.vm hWallCore
      fun x hx hw => mkt_not_in_other_quad B hNe hx hw
    have h2 := Market.read_eq_of_memStackOr (B.off r).quad.pfL.vm hWrMem fun _ _ h => h
    exact (h1.trans h2).trans (I.hMktDone r hlt)
  · have heq : r = ⟨n, hn⟩ := Fin.ext (show r.val = n by omega)
    subst heq
    exact hMktNow

end Percolator.Verify.TypedOp23SettledBatchMktPres

#print axioms Percolator.Verify.TypedOp23SettledBatchMktPres.batch_otherMkts_preserved
#print axioms Percolator.Verify.TypedOp23SettledBatchMktPres.batch_doneMkt_step
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledBatchMktPres."
