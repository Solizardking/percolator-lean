import Percolator.Verify.TypedRewardLinkedOp1Mask
import Percolator.Verify.TypedRewardDbOp1Pres

/-!
Pure invariant reconstruction for linked `op1` (`handleStartEpoch` under `serializeLinked`)
from `Frame c d (edits1Linked L c e)` and `D1Linked L c d e`, delegating to the unified
`TypedRewardDbOp1Pres.op1_preserves_of_pull`.
-/
namespace Percolator.Verify.TypedRewardLinkedOp1Pres

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbOp1Pres
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardLinkedOp1Slots
open Percolator.Verify.TypedRewardLinkedOp1Mask

/-- Real-funding `StartEpoch` (`op1` under `serializeLinked`) preserves `CompleteRewardDbInv`. -/
theorem op1_linked_preserves_inv {a e coreProgId : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn}
    (inv : CompleteRewardDbInv a L c) (hDist : CoreProgramIdsDistinct L coreProgId)
    (hb : t.Bound L c) (ho : byteArrayRead t.ix 0 = 1) (ep : AtKey t 1 e)
    (idle : L.activeEpoch? = none) (fresh : e ∉ L.settledEpochs.map Prod.fst)
    (ok : SucceedsLinked t L coreProgId c d) :
    CompleteRewardDbInv a (L.start e) d := by
  obtain ⟨_, u, hDisp, eq⟩ := ok
  obtain ⟨fr, obs⟩ := mask1_and_obs1_linked inv hDist hb ho ep hDisp eq
  have hNeC := inv.accounting.binding.not_vault inv.accounting.binding.cfgOwner
  have hNeE := inv.accounting.binding.not_vault obs.1
  refine op1_preserves_of_pull inv idle fresh fr.owner ?_ ?_ ?_
    obs.1 obs.2.1 obs.2.2.1 obs.2.2.2.1 obs.2.2.2.2.1 obs.2.2.2.2.2.1
    obs.2.2.2.2.2.2.1 obs.2.2.2.2.2.2.2.1 obs.2.2.2.2.2.2.2.2.1 obs.2.2.2.2.2.2.2.2.2.1
    obs.2.2.2.2.2.2.2.2.2.2.2
  · intro i hi
    apply fr.byte
    intro hw
    have hNe : L.cfgKey ≠ e := fun hEq =>
      (by decide : MAGIC_REWARD ≠ 0) (inv.epochs.cfgMagic.symm.trans (hEq ▸ obs.2.1))
    rcases hw with (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | ⟨_, a1, a2⟩ | hE
    · exact h1 inv.accounting.binding.cfgOwner
    · exact hNeC.1 h1
    · exact hNeC.2 h1
    · omega
    · exact hNe hE
  · intro k hOwn hC hE
    have hNeV := inv.accounting.binding.not_vault hOwn
    apply fr.same
    intro _ hw
    rcases hw with (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩ | h1
    · exact h1 hOwn
    · exact hNeV.1 h1
    · exact hNeV.2 h1
    · exact hC h1
    · exact hE h1
  · intro k hk i hi
    apply fr.byte
    intro hw
    rcases hw with (⟨_, h1, h2⟩ | ⟨_, a1, a2⟩ | ⟨_, a1, a2⟩) | ⟨h1, _⟩ | h1
    · exact hk.elim h1 h2
    · omega
    · omega
    · exact hk.elim (fun h => hNeC.1 (h1.symm.trans h)) (fun h => hNeC.2 (h1.symm.trans h))
    · exact hk.elim (fun h => hNeE.1 (h1.symm.trans h)) (fun h => hNeE.2 (h1.symm.trans h))

end Percolator.Verify.TypedRewardLinkedOp1Pres

#print axioms Percolator.Verify.TypedRewardLinkedOp1Pres.op1_linked_preserves_inv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedOp1Pres."
