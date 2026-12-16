import Percolator.Verify.AbstractVaultInvExitStates
import Percolator.Verify.AbstractVaultInvExitRuns
import Percolator.Verify.AbstractExactVaultSpecAdminExit

/-!
# Concrete `ArmW`: the Compiled Vault Op 7 on the Inventory-Bearing Fixture (Issue #195)

`arm_witness` inhabits `ArmW raw0 t raw1` with the kernel-checked compiled `RequestVaultAmmExit` run
of `AbstractVaultInvExitRuns.arm_run` (real matcher CPI):
- `arm_parse`, `arm_cursors`: the transaction's five accounts are the handler's own cursor chain.
- `arm_view`: `TxView raw0 armS`. The `∀ off` word equalities of the vault and vault portfolio are
  structural (`ser_word_eq`: both states serialize the same stage `0` chain accounts).
- the AMM context of the transaction is the account of `raw0.ammCtx` (same key, same exit word `0`).
- the commit is `raw1 = setExitReq raw0 10`, the word the compiled matcher CPI stored.
- `arm_exact` applies the exact Op 7 spec `AbstractExactVaultSpecAdminExit.handleRequestVaultAmmExit_exact`
  to the run: exact `RequestGuard` on the pre-state record, and the vault record is unchanged.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultInvExitArm

open LeanSVM LeanSVM.AccountView LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultLpWitnessFixture
open Percolator.Verify.AbstractVaultSovereignModel Percolator.Verify.AbstractVaultSovereignConcState
open Percolator.Verify.AbstractVaultSovereignConcTx Percolator.Verify.AbstractVaultInvExitData
open Percolator.Verify.AbstractVaultInvExitKit Percolator.Verify.AbstractVaultInvExitRuns
open Percolator.Verify.AbstractVaultInvExitStates Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.AbstractOpenOwnerBase Percolator.Verify.AbstractExactVaultSpecModel
open Percolator.Verify.AbstractExactVaultSpecAdminCpi Percolator.Verify.AbstractExactVaultSpecAdminExit
open Percolator.Verify.AbstractShareLedgerVault (vault_dispatch_request_amm_exit_run)

/-- Account `i` of the Op 7 serialization. -/
def armAcc (i : Nat) : AccountView := accPtr ACC_MEM_LO (txAccSpecs (ixDb 0) armMetas []) i

def armIxS : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs (ixDb 0) armMetas []) + 8, 1⟩

/-- The Op 7 transaction with compiled post-state `post`. -/
def armTx (post : SvmState) : VaultTx :=
  ⟨ACC_MEM_LO, armS, post, 5, armIxS, armIxS.ptr + 1, armAcc 0, armAcc 1, armAcc 2, armAcc 3, armAcc 4⟩

theorem arm_parse : Input.parseIxOnly ACC_MEM_LO armS = .ok (5, armAcc 0, armIxS, armIxS.ptr + 1) armS := by
  have hP := (arm_bounds.valid_input_withCpi sampleVaultProgId (matcherCpi 10 1000)).parseIxOnly_valid
  have e1 : UInt64.ofNat (txAccSpecs (ixDb 0) armMetas []).length = 5 := by decide +kernel
  rw [e1] at hP
  exact hP

theorem arm_cursors : AccountView.nextCursor (armAcc 0) armS = .ok (armAcc 1) armS ∧
    AccountView.nextCursor (armAcc 1) armS = .ok (armAcc 2) armS ∧
    AccountView.nextCursor (armAcc 2) armS = .ok (armAcc 3) armS ∧
    AccountView.nextCursor (armAcc 3) armS = .ok (armAcc 4) armS :=
  ⟨(nextCursor_ok_iff ..).mpr ⟨rfl, by decide +kernel⟩, (nextCursor_ok_iff ..).mpr ⟨rfl, by decide +kernel⟩,
    (nextCursor_ok_iff ..).mpr ⟨rfl, by decide +kernel⟩, (nextCursor_ok_iff ..).mpr ⟨rfl, by decide +kernel⟩⟩

/-- Pointer and key facts tying the Op 7 accounts to the Op 3 layout. -/
theorem wd0_ptrs : accPtr ACC_MEM_LO (txAccSpecs (ixDb 0) wdMetas [sampleUser2Key]) 0 = wdA.vault ∧
    accPtr ACC_MEM_LO (txAccSpecs (ixDb 0) wdMetas [sampleUser2Key]) 5 = wdA.vaultPfl := by decide +kernel

/-- Both serializations carry the vault and vault portfolio keys (each compared to the literal key). -/
theorem arm_keys : readPubkey armS (keyPtr (armAcc 0)) = sampleVaultKey ∧
    readPubkey (wdS 0) (keyPtr wdA.vault) = sampleVaultKey ∧
    readPubkey armS (keyPtr (armAcc 1)) = sampleLpPflKey ∧
    readPubkey (wdS 0) (keyPtr wdA.vaultPfl) = sampleLpPflKey := by decide +kernel

theorem ixVault_size : ixVaultData.size = 304 := by decide +kernel

theorem arm_nodup : ((txAccSpecs (ixDb 0) armMetas [])[0]'(by decide +kernel)).isDup = false ∧
    ((txAccSpecs (ixDb 0) armMetas [])[1]'(by decide +kernel)).isDup = false := by decide +kernel

theorem wd0_nodup : ((txAccSpecs (ixDb 0) wdMetas [sampleUser2Key])[0]'(by decide +kernel)).isDup = false ∧
    ((txAccSpecs (ixDb 0) wdMetas [sampleUser2Key])[5]'(by decide +kernel)).isDup = false := by decide +kernel

theorem armS_mem : armS.mem =
    (serializeTx (ixDb 0) armMetas [] (ByteArray.mk #[7]) sampleVaultProgId).mem := rfl

theorem arm_vault_words (off : UInt64) (ho : off.toNat + 8 ≤ PvOff.size.toNat) :
    armS.readU64 (dataPtr (armAcc 0) + off) = (wdS 0).readU64 (dataPtr wdA.vault + off) := by
  rw [← wd0_ptrs.1]
  exact ser_word_eq (acct := wAcct sampleVaultKey sampleVaultProgId 2000000 ixVaultData) armS_mem (wdS_mem 0)
    arm_bounds (wd_bounds 0 (Or.inl rfl)) (j1 := 0) (j2 := 0) (by decide) (by decide)
    arm_nodup.1 wd0_nodup.1 rfl rfl off (ixVault_size ▸ ho)

theorem arm_pfl_words (off : UInt64) (ho : off.toNat + 8 ≤ PflOff.size.toNat) :
    armS.readU64 (dataPtr (armAcc 1) + off) = (wdS 0).readU64 (dataPtr wdA.vaultPfl + off) := by
  rw [← wd0_ptrs.2]
  have hfit : off.toNat + 8 ≤ (ixPflAcct 0).data.size := by
    rw [ixPfl_size.1]
    exact ho
  exact ser_word_eq (acct := ixPflAcct 0) armS_mem (wdS_mem 0) arm_bounds
    (wd_bounds 0 (Or.inl rfl)) (j1 := 1) (j2 := 5) (by decide) (by decide) arm_nodup.2 wd0_nodup.2
    (ix_pfl_lk 0) (ix_pfl_lk 0) off hfit

theorem arm_view : TxView raw0 armS (armAcc 0) (armAcc 1) :=
  ⟨rfl, arm_keys.1.trans arm_keys.2.1.symm, arm_vault_words, arm_keys.2.2.1.trans arm_keys.2.2.2.symm,
    arm_pfl_words⟩

theorem arm_tie_reads : readPubkey armS (keyPtr (armAcc 4)) = readPubkey (wdS 0) (keyPtr wdAmm) ∧
    armS.readU64 (dataPtr (armAcc 4) + AmmOff.exitRequestSlot) = 0 ∧ raw0.exitReq = 0 ∧
    armS.readU8 armIxS.ptr = 7 ∧ 8 ≤ armS.stackSp.toNat := by
  simp only [VaultConcRaw.exitReq, VaultConcRaw.exitReqPtr, raw0]
  decide +kernel

/-- **Concrete `ArmW`**: any compiled Op 7 post-state storing `exitRequestSlot = 10` is an `ArmW`
    step from the unarmed gate-closed state `raw0` to the armed state `raw1`. -/
theorem arm_witness (post : SvmState) (run : PercolatorVault.dispatch ACC_MEM_LO armS = .ok () post)
    (word : post.readU64 (armCtx + AmmOff.exitRequestSlot) = 10) : ArmW raw0 (armTx post) raw1 := by
  obtain ⟨c1, c2, c3, c4⟩ := arm_cursors
  obtain ⟨hKey, hWord, hUn, hOp, hRoom⟩ := arm_tie_reads
  exact ⟨⟨arm_parse, hOp, arm_view, run⟩, ⟨c1, c2, c3, c4, hKey, hWord.trans hUn.symm, raw0_sep, raw0_canon⟩,
    hRoom, hUn, by
      change post.readU64 (armCtx + AmmOff.exitRequestSlot) ≠ 0
      rw [word]
      decide, by
      change setExitReq raw0 10 = setExitReq raw0 (post.readU64 (armCtx + AmmOff.exitRequestSlot))
      rw [word]⟩

/-- The Op 7 accounts as the exact spec's account record. -/
def armAccs : ExitAccs := ⟨armAcc 0, armAcc 1, armAcc 2, armAcc 3, armAcc 4⟩

theorem arm_geom : ExitGeom armAccs armS := by
  refine ⟨?_, ?_⟩
  · decide +kernel
  · simp only [armAccs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    decide_all

/-- **Keystone #2 on the concrete run** (`handleRequestVaultAmmExit_exact`): the compiled Op 7 checked
    the exact `RequestGuard` on the pre-state vault record and the portfolio words, and left the whole
    vault record unchanged in its post-state. -/
theorem arm_exact (post : SvmState) (run : PercolatorVault.dispatch ACC_MEM_LO armS = .ok () post) :
    RequestGuard (VaultRec.read armS (dataPtr (armAcc 0))) (armS.readU64 (dataPtr (armAcc 1) + PflOff.capital))
      (armS.readU64 (dataPtr (armAcc 1) + PflOff.totalLockedMm))
      (armS.readU64 (dataPtr (armAcc 1) + PflOff.totalIm)) ∧
    VaultRec.read post (dataPtr (armAcc 0)) = VaultRec.read armS (dataPtr (armAcc 0)) := by
  have run7 := vault_dispatch_request_amm_exit_run arm_parse arm_tie_reads.2.2.2.1 run
  obtain ⟨n, ix, progId, ⟨av, ap, aa, am, ac⟩, u, ⟨hp, c1, c2, c3, c4⟩, _, _, hG, _, _, _, hK⟩ :=
    handleRequestVaultAmmExit_exact (by decide +kernel) (by decide +kernel) run7
  obtain ⟨d1, d2, d3, d4⟩ := arm_cursors
  obtain ⟨hv, _⟩ := SvmStep.ok.inj (arm_parse.symm.trans hp)
  obtain rfl : armAcc 0 = av := (Prod.mk.inj (Prod.mk.inj hv).2).1
  obtain rfl : armAcc 1 = ap := (SvmStep.ok.inj (d1.symm.trans c1)).1
  obtain rfl : armAcc 2 = aa := (SvmStep.ok.inj (d2.symm.trans c2)).1
  obtain rfl : armAcc 3 = am := (SvmStep.ok.inj (d3.symm.trans c3)).1
  obtain rfl : armAcc 4 = ac := (SvmStep.ok.inj (d4.symm.trans c4)).1
  exact ⟨hG, (hK arm_geom).2⟩

/-- The compiled Op 7 arms the gate-closed vault: an `ArmW` step exists. -/
theorem arm_exists : ∃ t, ArmW raw0 t raw1 :=
  let ⟨post, run, word, _⟩ := arm_run
  ⟨armTx post, arm_witness post run word⟩

end Percolator.Verify.AbstractVaultInvExitArm

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultInvExitArm."
