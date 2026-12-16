import Percolator.Verify.AbstractVaultLpDepositAux

/-!
Write-footprint slot geometry and commit frame for 10-slot `handleDepositVault` bundles (Issue #131).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpDepositAux2

open LeanSVM LeanSVM.Verify
open Percolator.PercolatorVault
open LeanSVM.Verify.AgaveAuto (acctOrEmpty_eq_of_lookup)

/-- Every byte the deposit handler may write lies in the receipt slot, or in the vault slot past its
92-byte header-and-magic prefix. -/
theorem deposit_write_slots {vaultProgId : Pubkey} {c : Chain}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx vaultProgId 10)
    (hNd : ∀ i : Fin 10, bPv.nonDup i = true) {x : Ptr}
    (hW : inSpan (bPv.dataPtr 1) PvRecOff.size x ∨
      inSpan (bPv.dataPtr 0 + PvOff.totalShares) 8 x ∨
      inSpan (bPv.dataPtr 0 + PvOff.totalDeposited) 8 x) :
    inSlotFull (bPv.slotPtr 1) (bPv.acct 1).data.size x ∨
      ((bPv.slotPtr 0).toNat + 92 ≤ x.toNat ∧ inSlotFull (bPv.slotPtr 0) (bPv.acct 0).data.size x) := by
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  have hHi0 := (bPv.slot_info (hNd 0)).2.1
  have hHi1 := (bPv.slot_info (hNd 1)).2.1
  change (bPv.slotPtr 0).toNat + 88 + (bPv.acct 0).data.size +
    ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hHi0
  change (bPv.slotPtr 1).toNat + 88 + (bPv.acct 1).data.size +
    ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hHi1
  have hDP0 : (bPv.dataPtr 0).toNat = (bPv.slotPtr 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := bPv.slotPtr 0) (by omega)
  have hDP1 : (bPv.dataPtr 1).toNat = (bPv.slotPtr 1).toNat + 88 :=
    dataPtr_toNat_of_lt (a := bPv.slotPtr 1) (by omega)
  have hS : (bPv.dataPtr 0 + PvOff.totalShares).toNat = (bPv.dataPtr 0).toNat + 152 :=
    u64_add_toNat_noWrap (by change _ + 152 < 2 ^ 64
                             omega)
  have hD : (bPv.dataPtr 0 + PvOff.totalDeposited).toNat = (bPv.dataPtr 0).toNat + 272 :=
    u64_add_toNat_noWrap (by change _ + 272 < 2 ^ 64
                             omega)
  unfold inSpan at hW
  rw [hS, hD] at hW
  change (_ ∧ _ < _ + 152) ∨ (_ ∧ _ < _ + 8) ∨ (_ ∧ _ < _ + 8) at hW
  unfold inSlotFull inSpanNat
  omega

/-- A deposit commits every account outside the vault and the receipt unchanged, lamports included,
EVEN WHEN the account is WRITABLE in `pvMetas`. -/
theorem deposit_commit_other_unchanged {vaultProgId vaultKey : Pubkey} {c : Chain}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx vaultProgId 10)
    (hNd : ∀ i : Fin 10, bPv.nonDup i = true) (hKey0 : bPv.key 0 = vaultKey)
    (hFullFr : MemStackOr bPv.sPre tPv (fun x =>
      inSpan (bPv.dataPtr 1) PvRecOff.size x ∨
      inSpan (bPv.dataPtr 0 + PvOff.totalShares) 8 x ∨
      inSpan (bPv.dataPtr 0 + PvOff.totalDeposited) 8 x)) :
    ∀ k acct, c.accts k = some acct → k ≠ vaultKey → k ≠ bPv.key 1 →
      (commitTx c pvMetas pvSigners tPv).accts k = c.accts k := by
  intro k acct ha hNe0 hNe1
  refine Percolator.Verify.AbstractVaultLpVaultLink.commitTx_acct_unchanged_of_memStackOr
    bPv.hB ha hFullFr (fun j hj hKJ hNdJ x hx hW => ?_)
  have hHiJ := (serializeTx_slot_info c pvMetas pvSigners pvIx vaultProgId bPv.hB hj hNdJ).2.1
  have hxJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c pvMetas pvSigners) j)
      (c.acctOrEmpty (pvMetas[j]'hj).key).data.size x := by
    unfold inSpanNat at hx
    rw [u64_add_toNat_noWrap (by change _ + 40 < 2 ^ 64
                                 omega)] at hx
    rw [hKJ, acctOrEmpty_eq_of_lookup ha] at hHiJ ⊢
    unfold inSlotFull inSpanNat
    change _ ≤ _ ∧ _ < _ + 40 + _ at hx
    omega
  have dis (i : Fin 10) (hi : bPv.key i ≠ k) := inSlotFull_disjoint_of_ne c pvMetas pvSigners pvIx
    vaultProgId bPv.hB (Nat.lt_of_lt_of_le i.isLt bPv.hLen) hj (fun h => hi (by
      subst h
      exact hKJ)) (bPv.hNonDup i (hNd i)) hNdJ hxJ
  exact (deposit_write_slots bPv hNd hW).elim (dis 1 (Ne.symm hNe1))
    (fun h => dis 0 (hKey0 ▸ Ne.symm hNe0) h.2)

#print axioms deposit_write_slots
#print axioms deposit_commit_other_unchanged

end Percolator.Verify.AbstractVaultLpDepositAux2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpDepositAux2."
