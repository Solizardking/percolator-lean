import Percolator.Verify.AbstractVaultLinkedTakeoverWire
import LeanSVM.Verify.Hygiene

/-!
The commit of a state whose account region is the serialized one (Issue #176).

`commit_unchanged`: if a state `q` of an outer transaction agrees with the serialized entry state above the
stack, and every key that is writable in the transaction is a present account of `c`, then committing `q`
gives back `c`. The presence premise is needed because `commitTx` materialises an absent writable account as
an empty one. It lets the pre-state facts of the `PercolatorVault` Op 4 step be used on the pre-CPI commit.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverMid

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims

/-- Every key that is writable in `metas` is a present account of `c`. -/
def WritablePresent (c : Chain) (metas : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable metas k = true → (c.accts k).isSome = true

theorem chain_eq_of_accts {c c' : Chain} (hA : c'.accts = c.accts) (h1 : c'.slot = c.slot)
    (h2 : c'.epochStartTimestamp = c.epochStartTimestamp) (h3 : c'.epoch = c.epoch)
    (h4 : c'.leaderScheduleEpoch = c.leaderScheduleEpoch) (h5 : c'.unixTimestamp = c.unixTimestamp)
    (h6 : c'.rent = c.rent) : c' = c := by
  cases c
  cases c'
  cases hA
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  cases h6
  rfl

theorem commit_unchanged {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {q : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (hPres : WritablePresent c metas)
    (hAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      q.mem x = (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).mem x) :
    commitTx c metas sg q = c := by
  refine chain_eq_of_accts (funext fun k => ?_) rfl rfl rfl rfl rfl rfl
  have hv : ValidSerializedInput (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) ACC_MEM_LO
      (txAccSpecs c metas sg) (UInt64.ofNat ix.size) :=
    serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  cases hC : c.accts k with
  | none =>
    cases hW : metaIsWritable metas k with
    | false => rw [commitTx_readOnly_eq c metas sg q hW, hC]
    | true =>
      have h := hPres k hW
      rw [hC] at h
      exact absurd h (by decide)
  | some a =>
    refine commitTx_acct_unchanged_of_mem_agree c metas sg ix modId q k a bounds hC fun j hj _ hnd x hx => ?_
    obtain ⟨h1, h2, _, _, h5, h6⟩ := nonDup_slot_bounds hv (txAccSpecs_length c metas sg ▸ hj) hnd
    have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + 40).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 40 := u64_add_toNat_noWrap (by
      have : (40 : UInt64).toNat = 40 := rfl
      omega)
    unfold inSpanNat at hx
    exact hAbove x (by omega)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverMid."
end Percolator.Verify.AbstractVaultLinkedTakeoverMid
