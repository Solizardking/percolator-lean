import Percolator.Verify.AbstractShareLedgerInsWithdrawD
namespace Percolator.Verify.AbstractShareLedgerInsWithdraw
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerIns
open Percolator.Verify.AbstractShareLedgerInsDeposit Percolator.Verify.TypedModuleMathAndIns CpiInvokeAuto
open Percolator.Verify.TypedInsCpiForward
open WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open MathSpecs LeanSVM.Input
open WireAuto.CpiBufAuto (inAccMem_sub)
/-- Across any strict trace starting after bootstrap, dead shares are strictly immutable.
The equality applies to every valid post-ledger, independently of its enumeration order. -/
theorem ins_compiled_trace_dead_immutable {progId pool : Pubkey} {c c' : Chain}
    {keys keys' : List Pubkey} {dead dead' : Nat}
    (trace : InsCompiledTraceNoSelf progId c c') (inv : InsShareLedgerInv progId pool keys dead c)
    (nonzero : dead ≠ 0) (after : InsShareLedgerInv progId pool keys' dead' c') : dead' = dead := by
  obtain ⟨ks, d, ledger, fixed⟩ := ins_compiled_trace_preserves_shareLedgerInv trace inv
  exact (fixed.resolve_left nonzero ▸ ledger).dead_unique_keys after
private theorem sumMap_le {keys : List Pubkey} {f g : Pubkey → Nat}
    (bound : ∀ k ∈ keys, g k ≤ f k) : (keys.map g).sum ≤ (keys.map f).sum := by
  induction keys with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    have head := bound k List.mem_cons_self
    have tail := ih (fun x hx => bound x (List.mem_cons_of_mem k hx))
    simp only [List.map_cons, List.sum_cons]
    omega
/-- A receipt containing the entire live share mass and no pending shares leaves the aggregate queue empty. -/
theorem ins_pendingSum_eq_zero_of_full_receipt {progId pool rec : Pubkey}
    {c : Chain} {keys : List Pubkey} {dead : Nat} (inv : InsShareLedgerInv progId pool keys dead c)
    (member : rec ∈ keys) (full : insSharesSum c keys = insSharesOf c rec)
    (zero : insPendingOf c rec = 0) : insPendingSum c keys = 0 := by
  let rest := fun k => if k = rec then 0 else insSharesOf c k
  have removed := sumMap_replace (f := insSharesOf c) (g := rest) inv.receipts.nodup member
    (fun k _ different => by simp only [rest, different, ite_false])
  have atRec : rest rec = 0 := by simp only [rest, ite_true]
  have empty : (keys.map rest).sum = 0 := by
    change (keys.map (insSharesOf c)).sum = insSharesOf c rec at full
    omega
  have aggregate := sumMap_le (keys := keys) (f := rest) (g := insPendingOf c) fun k hk => by
    by_cases equal : k = rec
    · subst k
      rw [zero, atRec]
      exact Nat.le_refl _
    · simpa only [rest, equal, ite_false] using inv.pending_le k hk
  change insPendingSum c keys ≤ (keys.map rest).sum at aggregate
  omega
private theorem ins_bootstrap_readback_ledger {progId pool rec : Pubkey} {post : Chain}
    {keys : List Pubkey} {dead : Nat} (ledger : InsShareLedgerInv progId pool keys dead post)
    (live : InsRecBound progId pool post rec) (total : insTotalShares post pool = 100000)
    (shares : insSharesOf post rec = 99000) (pending : insPendingOf post rec = 0) :
    dead = DEAD_INS_SHARES.toNat ∧ insPendingSum post keys = 0 := by
  have member := ledger.receipts.complete rec live
  have covered := le_sumMap_of_mem (f := insSharesOf post) member
  change insSharesOf post rec ≤ insSharesSum post keys at covered
  have minimum : DEAD_INS_SHARES.toNat = 1000 := by decide +kernel
  have equation := ledger.totalShares_eq
  have ⟨exactDead, full⟩ : dead = DEAD_INS_SHARES.toNat ∧ insSharesSum post keys = insSharesOf post rec := by
    rcases ledger.phase with virgin | fixed
    · omega
    · omega
  exact ⟨exactDead, ins_pendingSum_eq_zero_of_full_receipt ledger member full pending⟩
private def insuranceStrictAfter : Chain :=
  executeChainTxnWithCpi insuranceInitial (wk 203) InsuranceModule.dispatch insuranceMetas
    [wk 202, wk 207] depositIx (rejectSelfCpi (wk 203) externalIdentityCpi)
private theorem insurance_strict_trace : InsCompiledTraceNoSelf (wk 203) insuranceInitial insuranceStrictAfter :=
  .snoc (.refl _) (.execute insuranceInitial insuranceMetas [wk 202, wk 207] depositIx
    (rejectSelfCpi (wk 203) externalIdentityCpi) insurance_bounds
    (externalIdentityCpi_cpiAgaveStrict (by decide +kernel) (by decide +kernel)) (by decide +kernel))
private theorem insurance_strict_readbacks :
    liveReceiptB insReceiptLayout (wk 203) (wk 201) insuranceStrictAfter (wk 202) = true ∧
      insTotalShares insuranceStrictAfter (wk 201) = 100000 ∧ insSharesOf insuranceStrictAfter (wk 202) = 99000 ∧
      insPendingOf insuranceStrictAfter (wk 202) = 0 := by
  decide +kernel
private theorem insurance_strict_live :
    liveReceiptB insReceiptLayout (wk 203) (wk 201) insuranceStrictAfter (wk 202) = true :=
  insurance_strict_readbacks.1
private theorem insurance_strict_total : insTotalShares insuranceStrictAfter (wk 201) = 100000 :=
  insurance_strict_readbacks.2.1
private theorem insurance_strict_shares : insSharesOf insuranceStrictAfter (wk 202) = 99000 :=
  insurance_strict_readbacks.2.2.1
private theorem insurance_strict_pending : insPendingOf insuranceStrictAfter (wk 202) = 0 :=
  insurance_strict_readbacks.2.2.2
/-- A strict compiled trace starts from a valid virgin ledger and changes supply.
The post-ledger is obtained by applying the full trace preservation theorem to that initial ledger. -/
theorem ins_compiled_trace_state_changing_witness :
    ∃ (progId pool : Pubkey) (before after : Chain) (keys' : List Pubkey),
      InsCompiledTraceNoSelf progId before after ∧ InsShareLedgerInv progId pool [] 0 before ∧
      before ≠ after ∧ insTotalShares before pool = 0 ∧
      InsShareLedgerInv progId pool keys' DEAD_INS_SHARES.toNat after ∧
      insTotalShares after pool = insSharesSum after keys' + DEAD_INS_SHARES.toNat ∧
      DEAD_INS_SHARES.toNat = 1000 ∧ insPendingSum after keys' = 0 := by
  have trace := insurance_strict_trace
  have initial := insurance_initial_ledger
  obtain ⟨ks, d, ledger, _⟩ := ins_compiled_trace_preserves_shareLedgerInv trace initial
  obtain ⟨exactDead, pendingSum⟩ := ins_bootstrap_readback_ledger ledger
    (liveReceiptB_iff.mp insurance_strict_live)
    insurance_strict_total insurance_strict_shares insurance_strict_pending
  have minimum : DEAD_INS_SHARES.toNat = 1000 := by decide +kernel
  rw [exactDead] at ledger
  have zero : insTotalShares insuranceInitial (wk 201) = 0 := by decide +kernel
  have pos : 0 < insTotalShares insuranceStrictAfter (wk 201) := by
    have := ledger.totalShares_eq
    omega
  exact ⟨_, _, _, _, ks, trace, initial, fun eq => by
    rw [eq] at zero
    omega, zero, ledger, ledger.totalShares_eq, minimum, pendingSum⟩
/-- Positive reserved dead shares preclude equality with the sum of live receipt shares alone. -/
theorem ins_positive_dead_excludes_receipt_only_equality {progId pool : Pubkey} {c : Chain}
    {keys : List Pubkey} {dead : Nat} (inv : InsShareLedgerInv progId pool keys dead c)
    (positive : 0 < dead) : insTotalShares c pool ≠ insSharesSum c keys := by
  have equation := inv.totalShares_eq
  omega
/-- The existing concrete compiled deposit has a nonzero reserved-share gap.
Its underlying execution readbacks were checked by `decide +kernel` in the imported trace module. -/
theorem ins_compiled_receipt_only_counterexample :
    ∃ (progId : Pubkey) (before after : Chain) (pool : Pubkey) (keys : List Pubkey),
      InsCompiledStep progId before after ∧
      insTotalShares after pool = insSharesSum after keys + DEAD_INS_SHARES.toNat ∧
      insTotalShares after pool ≠ insSharesSum after keys := by
  have reserved : DEAD_INS_SHARES.toNat = 1000 := by decide +kernel
  have equation := ins_share_ledger_witness.1
  exact ⟨_, _, _, _, _, ins_compiled_deposit_witness, equation, by omega⟩
end Percolator.Verify.AbstractShareLedgerInsWithdraw
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerInsWithdraw."
