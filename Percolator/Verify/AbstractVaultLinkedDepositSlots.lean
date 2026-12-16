import Percolator.Verify.AbstractShareLedgerVaultDepositG
import Percolator.Verify.AbstractAuthenticCoreReplayPrims
import LeanSVM.Verify.Hygiene

/-!
Slot identification for `PercolatorVault` Op 2 on a linked Core transaction (Issue #176).

`vault_deposit_slots` reads the ten account cursors of `DepositAdmission` on `serializeLinkedCoreTx` as the
first ten serialized slots: the transaction has at least ten metas, each of the ten slots is a canonical
(non-duplicate) slot, and the program-id pointer is the serialized one.
-/
namespace Percolator.Verify.AbstractVaultLinkedDepositSlots

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultDeposit Percolator.Verify.AbstractAuthenticCoreReplayPrims

private theorem cursor_step {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length)
    {cur next : AccountView} (hCur : cur = accPtr ACC_MEM_LO specs k)
    (hStep : AccountView.nextCursor cur s = .ok next s) : next = accPtr ACC_MEM_LO specs (k + 1) := by
  subst hCur
  rw [valid.nextCursor_at hk] at hStep
  exact (SvmStep.ok.inj hStep).1.symm

/-- **Vault deposit slots**: the cursors of the admission record are serialized slots 0 to 9. -/
theorem vault_deposit_slots {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {a : DepositAccounts} (bounds : AgaveTxBounds c metas sg ix)
    (adm : DepositAdmission a ACC_MEM_LO (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)) :
    ∃ hLen : 10 ≤ metas.length,
      (∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
        Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false) ∧
      a.n.toNat = metas.length ∧
      a.vault = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0 ∧
      a.receipt = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 ∧
      a.depositor = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2 ∧
      a.depositorTok = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3 ∧
      a.dex = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4 ∧
      a.vaultPfl = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5 ∧
      a.mint = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6 ∧
      a.dexVault = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7 ∧
      a.tokProg = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 8 ∧
      a.percProg = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9 ∧
      a.progId = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size := by
  have valid := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have parsedEq := (SvmStep.ok.inj (valid.parseIxOnly_valid.symm.trans adm.parsed)).1
  have countEq := congrArg Prod.fst parsedEq
  dsimp only at countEq
  have hSL := txAccSpecs_length c metas sg
  have hN : a.n.toNat = metas.length := by
    rw [← countEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64, hSL]
  have hLen : 10 ≤ metas.length := hN ▸ adm.count
  have e0 : a.vault = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0 := (congrArg (fun r => r.2.1) parsedEq).symm
  have ep : a.progId = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size :=
    (congrArg (fun r => r.2.2.2) parsedEq).symm
  have e1 := cursor_step valid (by omega) e0 adm.next0
  have e2 := cursor_step valid (by omega) e1 adm.next1
  have e3 := cursor_step valid (by omega) e2 adm.next2
  have e4 := cursor_step valid (by omega) e3 adm.next3
  have e5 := cursor_step valid (by omega) e4 adm.next4
  have e6 := cursor_step valid (by omega) e5 adm.next5
  have e7 := cursor_step valid (by omega) e6 adm.next6
  have e8 := cursor_step valid (by omega) e7 adm.next7
  have e9 := cursor_step valid (by omega) e8 adm.next8
  refine ⟨hLen, fun j => ?_, hN, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, ep⟩
  have member : accPtr ACC_MEM_LO (txAccSpecs c metas sg) j.val ∈ [a.vault, a.receipt, a.depositor,
      a.depositorTok, a.dex, a.vaultPfl, a.mint, a.dexVault, a.tokProg, a.percProg] := by
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨
        j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9)
      with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    all_goals simp only [eq, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
  exact nonDup_of_marker_on_validInput valid (hSL ▸ Nat.lt_of_lt_of_le j.isLt hLen) (adm.canonical _ member)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedDepositSlots."
end Percolator.Verify.AbstractVaultLinkedDepositSlots
