import Percolator.Verify.AbstractShareLedgerInsDepositD
namespace Percolator.Verify.AbstractShareLedgerInsDeposit
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerIns
open Percolator.Verify.TypedModuleMathAndIns CpiInvokeAuto Percolator.Verify.TypedInsCpiForward
open WireAuto.CpiBufAuto (inAccMem)
/-- A compiled first deposit that bootstraps this pool reserves exactly its computed NAV + 1000.
The NAV is certified by the actual handler call on the serialized pre-state. -/
theorem ins_compiled_deposit_bootstrap_exact {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 1)
    (inv : InsShareLedgerInv progId pool keys dead c) (first : insTotalShares c pool = 0)
    (bootstrapped : insTotalShares
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) pool ≠ 0) :
    ∃ (keys' : List Pubkey) (a : InsLiquidityAccounts) (kind : UInt8) (nav : UInt64) (navState : SvmState),
      let initial := serializeTxWithCpi c metas signers ix progId hCpi
      InsShareLedgerInv progId pool keys' (nav.toNat + DEAD_INS_SHARES.toNat)
        (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) ∧
      InsLiquidityAdmission a ACC_MEM_LO initial ∧
      peekPoolKind ACC_MEM_LO initial = .ok kind initial ∧
      depositNav kind a.market.dataPtr initial = .ok nav navState ∧ accKey initial a.pool = pool := by
  obtain ⟨ks, d, ledger, _, _, history⟩ := ins_compiled_deposit_preserves bounds env nonempty opcode inv
  have zero : dead = 0 := by
    have total := inv.totalShares_eq
    omega
  rcases history with equal | bootstrap
  · have phase := ledger.phase
    rw [equal, zero] at phase
    rcases phase with virgin | reserved
    · exact False.elim (bootstrapped virgin.2)
    · have minimum : DEAD_INS_SHARES.toNat = 1000 := by decide
      omega
  · obtain ⟨a, kind, nav, navState, admission, peek, navRun, tracked, _, exactDead⟩ := bootstrap
    rw [exactDead] at ledger
    exact ⟨ks, a, kind, nav, navState, ledger, admission, peek, navRun, tracked⟩
/-- The successful bootstrap formula fixes the exact dead amount, including the pre-deposit NAV.
These are the same serialized price and receipt-sum equations used by the compiled deposit proof. -/
theorem ins_deposit_first_exact_dead {progId pool : Pubkey} {c post : Chain}
    {keys keys' : List Pubkey} {dead dead' nav amount minted : Nat} (inv : InsShareLedgerInv progId pool keys dead c)
    (after : InsShareLedgerInv progId pool keys' dead' post)
    (first : insTotalShares c pool = 0)
    (amount_gt : DEAD_INS_SHARES.toNat < amount) (mint : minted = amount - DEAD_INS_SHARES.toNat)
    (receiptSum : insSharesSum post keys' = insSharesSum c keys + minted)
    (price : insTotalShares post pool = nav + amount) :
    dead = 0 ∧ dead' = nav + DEAD_INS_SHARES.toNat := by
  have beforeTotal := inv.totalShares_eq
  have afterTotal := after.totalShares_eq
  omega
/-- Zero-NAV bootstrap reserves exactly 1000 shares, rather than merely at least 1000. -/
theorem ins_deposit_zero_nav_readback {dead' nav : Nat}
    (exactDead : dead' = nav + DEAD_INS_SHARES.toNat) (zeroNav : nav = 0) :
    dead' = DEAD_INS_SHARES.toNat ∧ dead' = 1000 := by
  have minimum : DEAD_INS_SHARES.toNat = 1000 := by decide
  omega
/-- A zero-NAV first deposit has exactly DEAD_INS_SHARES = 1000 dead shares. -/
theorem ins_deposit_zero_nav_exact_dead {progId pool : Pubkey} {c post : Chain}
    {keys keys' : List Pubkey} {dead dead' amount minted : Nat} (inv : InsShareLedgerInv progId pool keys dead c)
    (after : InsShareLedgerInv progId pool keys' dead' post)
    (first : insTotalShares c pool = 0)
    (amount_gt : DEAD_INS_SHARES.toNat < amount) (mint : minted = amount - DEAD_INS_SHARES.toNat)
    (receiptSum : insSharesSum post keys' = insSharesSum c keys + minted)
    (price : insTotalShares post pool = 0 + amount) :
    dead = 0 ∧ dead' = DEAD_INS_SHARES.toNat ∧ dead' = 1000 := by
  obtain ⟨zero, exactDead⟩ := ins_deposit_first_exact_dead inv after first amount_gt mint receiptSum price
  obtain ⟨reserved, thousand⟩ := ins_deposit_zero_nav_readback exactDead rfl
  exact ⟨zero, reserved, thousand⟩
/-- Every compiled deposit after bootstrap keeps the exact dead amount. -/
theorem ins_compiled_deposit_dead_immutable {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 1) (inv : InsShareLedgerInv progId pool keys dead c)
    (bootstrapped : dead ≠ 0 ∨ insTotalShares c pool ≠ 0) : ∃ keys', InsShareLedgerInv progId pool keys' dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  have nonzero : dead ≠ 0 := by
    rcases bootstrapped with hd | ht
    · exact hd
    · rcases inv.phase with virgin | reserved
      · exact False.elim (ht virgin.2)
      · have minimum : DEAD_INS_SHARES.toNat = 1000 := by decide
        omega
  obtain ⟨ks, d, ledger, fixed, _⟩ := ins_compiled_deposit_preserves bounds env nonempty opcode inv
  rcases fixed with zero | equal
  · exact False.elim (nonzero zero)
  · exact ⟨ks, equal ▸ ledger⟩
end Percolator.Verify.AbstractShareLedgerInsDeposit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerInsDeposit."
