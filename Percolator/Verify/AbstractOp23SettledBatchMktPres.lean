import Percolator.Verify.AbstractOp23SettledBatchInv

/-!
Sibling-market preservation lemma `batch_otherMkts_preserved` for
`BatchLoopInv` and `multiGateL` / `multiGateS` in multi-offer (`k ≥ 2`) Op 23 batches.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractOp23SettledBatchMktPres
open Percolator.Verify.AbstractReduceOnlyMatcherFront LeanSVM LeanSVM.Verify Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.AbstractOp23SettledBatchMktFrame Percolator.Verify.AbstractOp23SettledBatchHyps
open Percolator.Verify.AbstractOp23SettledBatchInv
open Percolator.Verify.AbstractLiqMode1ExistsB (Below)
open Percolator.Verify.AbstractTradeWire3 (QuadWall)

/-- A sibling market `r ≠ i` is untouched by offer `i`'s stack writes and its `QuadWall` core run. -/
private theorem sibling_mkt_read {f : MatcherFront} {sLoop sN u t : SvmState} (B : BatchStep0Hyps f sLoop)
    {i r : Fin f.k.toNat} (hNe : i ≠ r) (hWrMem : MemStackOr sN u (fun _ => False))
    (hCore : MemStackOr u t (QuadWall f.dData (AccountView.dataPtr (B.off i).o.mkt)
      (offerLongPfl f.takerData f.lpData (B.off i).o.mode (B.off i).o.takerIsLong)
      (offerShortPfl f.takerData f.lpData (B.off i).o.mode (B.off i).o.takerIsLong))) :
    Market.read t (AccountView.dataPtr (B.off r).o.mkt) = Market.read sN (AccountView.dataPtr (B.off r).o.mkt) :=
  (Market.read_eq_of_memStackOr (B.off r).quad.pfL.vm hCore fun _ hx hw => mkt_not_in_other_quad B hNe hx hw).trans
    (Market.read_eq_of_memStackOr (B.off r).quad.pfL.vm hWrMem fun _ _ h => h)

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
  have hMemT := hBt.1.to_memStackOr (Nat.le_trans (hSpU ▸ I.hSp)
    (Nat.le_trans B.ctxAbove (Nat.le_trans (Nat.le_add_right _ 40) B.ctxHi)))
  exact ⟨fun r hr => (sibling_mkt_read B (Fin.ne_of_val_ne (Nat.ne_of_gt hr)) hWrMem hMemT).trans (I.hMktDone r hr),
    fun r hr => (sibling_mkt_read B (Fin.ne_of_val_ne (Nat.ne_of_lt hr)) hWrMem hMemT).trans
      (I.hMkt r (Nat.le_of_lt hr))⟩

end Percolator.Verify.AbstractOp23SettledBatchMktPres

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOp23SettledBatchMktPres."
