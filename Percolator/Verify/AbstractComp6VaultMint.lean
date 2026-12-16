/-
  Percolator.Verify.AbstractComp6VaultMint
  Share-side relation of a `PercolatorVault` deposit over the companion share projection (Issue #176).

  `VaultMintUpd sh sh'` is what a deposit does to the share map: every record other than one vault `v` and one
  receipt `rec` is unchanged, the record at `v` is not a receipt, and a receipt record at `rec` either has an
  empty queue (a fresh receipt) or keeps the queue of the receipt record it replaces while its shares do not
  shrink. It is the part of the exact deposit that `ShareSafe` depends on: `shareSafe_vaultMint`.
-/
import Percolator.Verify.AbstractComp6Shares
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractComp6VaultMint

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractComp6Shares

/-- Share-side effect of a vault deposit: a mint into one receipt of one vault. -/
def VaultMintUpd (sh sh' : Shares) : Prop :=
  ∃ v rec : Pubkey, (∀ k, k ≠ v → k ≠ rec → sh' k = sh k) ∧
    (∀ rv', sh' v = some rv' → ¬ rv'.isReceipt) ∧
    (∀ r', sh' rec = some r' → r'.isReceipt →
      r'.pending = 0 ∨ ∃ r, sh rec = some r ∧ r.isReceipt ∧ r'.pending = r.pending ∧ r.shares ≤ r'.shares)

/-- A vault deposit preserves share safety: the minted receipt queues at most the shares it holds. -/
theorem shareSafe_vaultMint {sh sh' : Shares} (hS : ShareSafe sh) (h : VaultMintUpd sh sh') : ShareSafe sh' := by
  obtain ⟨v, rec, hOth, hV, hRec⟩ := h
  intro k r' hk hIs
  by_cases hkv : k = v
  · exact absurd hIs (hV r' (hkv ▸ hk))
  · by_cases hkr : k = rec
    · rcases hRec r' (hkr ▸ hk) hIs with h0 | ⟨r, hr, hrIs, hP, hLe⟩
      · exact h0 ▸ Nat.zero_le _
      · exact hP ▸ Nat.le_trans (hS rec r hr hrIs) hLe
    · exact hS k r' ((hOth k hkv hkr).symm.trans hk) hIs

/-- A deposit that changes the record of its vault is not the identity on the share map. -/
theorem vaultMintUpd_ne {sh sh' : Shares} {k : Pubkey} (hk : sh' k ≠ sh k) : sh' ≠ sh :=
  fun h => hk (congrFun h k)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractComp6VaultMint."
end Percolator.Verify.AbstractComp6VaultMint
