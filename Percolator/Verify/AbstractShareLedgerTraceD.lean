import Percolator.Verify.AbstractShareLedgerTraceC
namespace Percolator.Verify.AbstractShareLedgerTrace
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.PercolatorVault
/-- Exact clean-first-deposit supply and stored pending sum from the compiled vault execution. -/
theorem vault_share_ledger_witness :
    vaultTotalShares vaultAfter (wk 301) = vaultSharesSum vaultAfter [wk 302] + DEAD_PV_SHARES.toNat ∧
      vaultTotalPendingShares vaultAfter (wk 301) = vaultPendingSum vaultAfter [wk 302] :=
  let ⟨ht, hs, htp, hp⟩ := vault_deposit_readbacks
  vault_share_ledger_of_readbacks vaultAfter (wk 301) (wk 302) ht hs htp hp
end Percolator.Verify.AbstractShareLedgerTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerTrace."
