import Percolator.Verify.AbstractVaultLinkedTakeoverMidFacts
import Percolator.Verify.AbstractOracleLinked
import LeanSVM.Verify.Hygiene

/-!
The counter writes that end `PercolatorVault` Op 4 (Issue #176).

`finish_frame` : the tail of the handler (`finishBody`: two saturating takeover counters of the vault account,
then a read-only entry-cap check) changes memory above the stack only inside the 16 counter bytes of the
vault account at outer slot 0. `takeover_finish` lifts it to the commit: every key other than the vault key
has the same account as before the tail, so `AbsRel` is kept (the vault account is owned by the vault
program, not by Core or SPL Token), and the share projection is unchanged, because the share record of a
vault account reads only its size, magic, total shares and total pending shares.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverFinish

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractAuthenticLinkedCommitOther Percolator.Verify.AbstractAuthenticLinkedCommitSlot
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractLinkedCpiListSkel
open Percolator.Verify.AbstractLinkedCpiListSlotAccs Percolator.Verify.AbstractOracleLinkedCommit
open Percolator.Verify.AbstractOracleLinked Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractVaultLinkedTakeoverPhases

theorem finish_frame {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {s s3 post : SvmState}
    {ixLen preFee postFee : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c metas sg) ixLen) (h0 : 0 < metas.length)
    (hNd0 : ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ h0)).isDup = false)
    (hSp3 : s3.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : finishBody (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9)
      preFee postFee s3 = .ok () post) :
    ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      (x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0).toNat + 88 + 280 ∨
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0).toNat + 88 + 296 ≤ x.toNat) → post.mem x = s3.mem x := by
  obtain ⟨h1, h2, _, _, h5, h6⟩ := nonDup_slot_bounds hv (txAccSpecs_length c metas sg ▸ h0) hNd0
  have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0).toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hSpan : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)) PvOff.size :=
    ⟨by omega, by rw [hD]
                  have : PvOff.size.toNat = 304 := rfl
                  omega⟩
  have hFr := takeover_finish_frame hSpan hSp3 hRun
  intro x hx hOut
  refine hFr x fun h => h.elim (fun lt => Nat.not_lt_of_ge hx lt) fun hIn => ?_
  unfold inSpan at hIn
  have hF : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + PvOff.totalTakeoverFees).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0).toNat + 88 + 280 := by
    rw [u64_add_toNat_noWrap (by rw [hD]
                                 have : PvOff.totalTakeoverFees.toNat = 280 := rfl
                                 omega), hD]
    rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  rw [hF, h16] at hIn
  omega

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverFinish."
end Percolator.Verify.AbstractVaultLinkedTakeoverFinish
