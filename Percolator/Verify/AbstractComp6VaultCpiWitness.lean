/-
  Percolator.Verify.AbstractComp6VaultCpiWitness
  Non-vacuity of the compiled CPI-backed `PercolatorVault` deposit step (Issue #176).

  `vaultCpi_deposit_inhabited` inhabits `CompiledVaultCpiStep.deposit` on the open-vault fixture chain `c0` of
  `AbstractVaultDepositPre`: a 1000-unit deposit through the compiled `handleDepositVault` whose linked Core
  Op 6 CPI runs the real `Core.dispatch` and SPL `TransferChecked`
  (`AbstractVaultDepositWitness.open_vault_deposit_commit_witness`). Every premise of the constructor is
  discharged on that chain. `vaultCpi_deposit_moves` and `vaultCpi_deposit_shares_ne` show the step is not
  the identity on either component: the vault supply word moves from 1000 to 2000 shares, the Core DEX vault
  balance from 1000 to 2000, and the share projection of any track list containing the vault program changes.
-/
import Percolator.Verify.AbstractComp6VaultCpiTrace
import Percolator.Verify.AbstractVaultDepositWitness
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractComp6VaultCpiWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCore21MultiDex Percolator.Verify.AbstractInsLinkedDeposit
open Percolator.Verify.AbstractVaultDeposit Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractVaultDepositPre Percolator.Verify.AbstractVaultDepositWitness
open Percolator.Verify.AbstractComp6VaultCpiTrace

private theorem wit_bounds : AgaveTxBounds c0 metas0 sg0 ix0 := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [metas0, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem wit_state :
    serializeLinkedCoreTx percKey c0 metas0 sg0 ix0 vaultProgId (linkedCore percKey) = s0 := s0_eq

private theorem wit_op : (serializeLinkedCoreTx percKey c0 metas0 sg0 ix0 vaultProgId (linkedCore percKey)).readU8
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c0 metas0 sg0) + 8 + 0) = 2 := by
  rw [wit_state]
  decide +kernel

/-- The DEX and vault-share accounts of the fixture chain before and after the deposit. -/
private def dexPre : ChainAcct := mkAcct dexKey percKey 1 (baOfPieces (dexPieces 1000 1000))
private def dexPost : ChainAcct := mkAcct dexKey percKey 1 (baOfPieces (dexPieces 2000 2000))
private def vaultPre : ChainAcct := mkAcct vaultKey vaultProgId 1 (baOfPieces (vaultPieces 1000 1000))
private def vaultPost : ChainAcct := mkAcct vaultKey vaultProgId 1 (baOfPieces (vaultPieces 2000 2000))

private theorem wit_words :
    (dexOf dexPre).vaultBalance = 1000 ∧ (dexOf dexPost).vaultBalance = 2000 ∧
    shareWord vaultPre PvOff.totalShares = 1000 ∧ shareWord vaultPost PvOff.totalShares = 2000 ∧
    (dexOf dexPre).vaultPda = dexVaultKey := by decide +kernel

private theorem wit_vault_spl : SingleDexHasVaultSpl percKey c0 (metaKeyOrZero metas0 4) := by
  intro a ha _
  have hA : c0.accts dexKey = some dexPre := rfl
  obtain rfl := Option.some.inj (ha.symm.trans hA)
  refine ⟨mkAcct dexVaultKey splTokenProgId 1 (baOfPieces (tokPieces dexVaultKey 1000)), ?_, rfl,
    by decide +kernel, by decide +kernel⟩
  rw [wit_words.2.2.2.2]
  rfl

/-- **The compiled CPI-backed vault deposit step is inhabited** on the open-vault fixture: `c0` steps to the
    closed chain `c1` of `AbstractVaultDepositWitness`. -/
theorem vaultCpi_deposit_inhabited : CompiledVaultCpiStep percKey vaultProgId dexKey c0 c1 := by
  obtain ⟨s1, hDisp, hCommit⟩ := open_vault_deposit_commit_witness
  have hv := serializeLinkedCoreTx_valid_input_of_bounds percKey c0 metas0 sg0 ix0 vaultProgId
    (linkedCore percKey) wit_bounds
  have hRun : handleDepositVault ACC_MEM_LO
      (serializeLinkedCoreTx percKey c0 metas0 sg0 ix0 vaultProgId (linkedCore percKey)) = .ok () s1 :=
    dispatch_op2_is_handleDepositVault hv.parseIxOnly_valid wit_op hDisp
  obtain ⟨hB0, hB1, _⟩ := wit_words
  have hD0 : c0.accts dexKey = some dexPre := rfl
  have hD1 : (commitTx c0 metas0 sg0 s1).accts dexKey = some dexPost := hCommit ▸ rfl
  refine hCommit ▸ .deposit (by decide) (by decide) (by decide) wit_bounds (by decide) wit_vault_spl hRun ?_
  intro d0 hd0 _ ⟨d1, hd1, _, hEq⟩
  obtain rfl := Option.some.inj (hd0.symm.trans hD0)
  obtain rfl := Option.some.inj (hd1.symm.trans hD1)
  have h := congrArg Dex.vaultBalance hEq
  rw [hB0, hB1] at h
  exact absurd h (by decide)

/-- **The step moves state on both components**: the vault supply word goes from 1000 to 2000 shares and the
    Core DEX vault balance from 1000 to 2000. -/
theorem vaultCpi_deposit_moves :
    (∃ a a', c0.accts vaultKey = some a ∧ c1.accts vaultKey = some a' ∧
      shareWord a PvOff.totalShares = 1000 ∧ shareWord a' PvOff.totalShares = 2000) ∧
    (∃ d d', c0.accts dexKey = some d ∧ c1.accts dexKey = some d' ∧
      (dexOf d).vaultBalance = 1000 ∧ (dexOf d').vaultBalance = 2000) :=
  let ⟨hB0, hB1, hS0, hS1, _⟩ := wit_words
  ⟨⟨vaultPre, vaultPost, rfl, rfl, hS0, hS1⟩, ⟨dexPre, dexPost, rfl, rfl, hB0, hB1⟩⟩

/-- **The step is not the identity on the share projection** of any track list containing the vault
    program: the vault record's supply differs. -/
theorem vaultCpi_deposit_shares_ne {track : List Pubkey} (hT : vaultProgId ∈ track) :
    sharesOf track c1 ≠ sharesOf track c0 := by
  obtain ⟨_, _, hS0, hS1, _⟩ := wit_words
  have h0 : sharesOf track c0 vaultKey = shareRecOf track vaultPre := rfl
  have h1 : sharesOf track c1 vaultKey = shareRecOf track vaultPost := rfl
  intro hEq
  have h := congrFun hEq vaultKey
  rw [h0, h1, shareRecOf_vault (a := vaultPost) hT (by decide +kernel) (by decide +kernel),
    shareRecOf_vault (a := vaultPre) hT (by decide +kernel) (by decide +kernel)] at h
  have hSh := congrArg ShareRec.shares (Option.some.inj h)
  rw [show (ShareRec.mk vaultPost.owner .vault Pubkey.zero (shareWord vaultPost PvOff.totalShares)
      (shareWord vaultPost PvOff.totalPendingShares) 0).shares = shareWord vaultPost PvOff.totalShares from rfl,
    show (ShareRec.mk vaultPre.owner .vault Pubkey.zero (shareWord vaultPre PvOff.totalShares)
      (shareWord vaultPre PvOff.totalPendingShares) 0).shares = shareWord vaultPre PvOff.totalShares from rfl,
    hS0, hS1] at hSh
  exact absurd hSh (by decide)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractComp6VaultCpiWitness."
end Percolator.Verify.AbstractComp6VaultCpiWitness
