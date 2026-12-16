import Percolator.Verify.AbstractVaultInvExitData

/-!
# Compiled Exit-Gate Evidence for the Inventory-Bearing Exit Fixture (Issue #195)

The vault's Op 3 pays through a Core Op 7 (`WithdrawCollateral`) CPI and then runs its `20%` exit gate
`pvRequireExitGate` on the vault portfolio. Both are evaluated here by kernel reduction of the compiled
code on the 8-account Core Op 7 transaction for the full `960000` payout (PDA-signed, as the vault's
CPI is):
- `exit_gate_closed_before_fill`: on stage `0` the compiled Core withdrawal succeeds and the compiled
  exit gate then rejects with `VErr.imCapExceeded` (`510`): `10000 > (1000000 - 960000) / 5`.
- `exit_gate_open_after_fill`: on stage `2` the same withdrawal succeeds and the gate accepts.
Scope: this is the Core transaction plus the gate, not the whole vault Op 3. The refutation of the
open-leg Op 3 premise bundle at stage `0` is `AbstractVaultInvExitWitness.raw0_closed`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultInvExitGate

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.AbstractOpenOwnerBase Percolator.Verify.AbstractVaultLpWitnessFixture
open Percolator.Verify.AbstractVaultLpOracleAmmFixture Percolator.Verify.AbstractVaultInvExitData

/-- Core Op 7 accounts as marshaled by the vault's withdrawal CPI. -/
def coreWdMetas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨sampleLpPflKey, true⟩, ⟨sampleVaultAuthPda, false⟩,
   ⟨sampleUser2TokKey, true⟩, ⟨sampleMintKey, false⟩, ⟨sampleDexVaultKey, true⟩, ⟨splTokenProgId, false⟩,
   ⟨sampleMktKey, false⟩]

def coreWdIx : ByteArray := ByteArray.mk #[7] ++ wWord 960000

/-- Serialized Core `WithdrawCollateral(960000)` on stage `st`, signed by the vault authority PDA. -/
def gateS (st : Nat) : SvmState :=
  serializeTx (ixDb st) coreWdMetas [sampleVaultAuthPda] coreWdIx concreteTypedWorld.progId

/-- Data pointer of the vault portfolio (account 1) in that serialization. -/
def gatePfl (st : Nat) : Ptr := txData (ixDb st) coreWdMetas [sampleVaultAuthPda] 1

theorem gate_check_closed : (match Core.dispatch ACC_MEM_LO (gateS 0) with
    | .ok () t => match pvRequireExitGate (gatePfl 0) 960000 t with
      | .err c _ => c == VErr.imCapExceeded
      | .ok () _ => false
    | .err _ _ => false) = true := by decide +kernel

theorem gate_check_open : (match Core.dispatch ACC_MEM_LO (gateS 2) with
    | .ok () t => match pvRequireExitGate (gatePfl 2) 960000 t with
      | .err _ _ => false
      | .ok () _ => true
    | .err _ _ => false) = true := by decide +kernel

/-- Before the fill: the compiled Core withdrawal of the full payout succeeds, and the compiled vault
    exit gate rejects the resulting portfolio with `imCapExceeded`. -/
theorem exit_gate_closed_before_fill : ∃ tCore sErr, Core.dispatch ACC_MEM_LO (gateS 0) = .ok () tCore ∧
    pvRequireExitGate (gatePfl 0) 960000 tCore = .err VErr.imCapExceeded sErr := by
  have h := gate_check_closed
  cases hCore : Core.dispatch ACC_MEM_LO (gateS 0) with
  | err _ _ =>
    rw [hCore] at h
    cases h
  | ok u tCore =>
    cases u
    rw [hCore] at h
    dsimp only at h
    cases hGate : pvRequireExitGate (gatePfl 0) 960000 tCore with
    | ok v _ =>
      cases v
      rw [hGate] at h
      cases h
    | err c sErr =>
      rw [hGate] at h
      obtain rfl : c = VErr.imCapExceeded := beq_iff_eq.mp h
      exact ⟨tCore, sErr, rfl, hGate⟩

/-- After the fill: the same compiled Core withdrawal succeeds and the compiled exit gate accepts. -/
theorem exit_gate_open_after_fill : ∃ tCore t, Core.dispatch ACC_MEM_LO (gateS 2) = .ok () tCore ∧
    pvRequireExitGate (gatePfl 2) 960000 tCore = .ok () t := by
  have h := gate_check_open
  cases hCore : Core.dispatch ACC_MEM_LO (gateS 2) with
  | err _ _ =>
    rw [hCore] at h
    cases h
  | ok u tCore =>
    cases u
    rw [hCore] at h
    dsimp only at h
    cases hGate : pvRequireExitGate (gatePfl 2) 960000 tCore with
    | ok v t =>
      cases v
      exact ⟨tCore, t, rfl, hGate⟩
    | err _ _ =>
      rw [hGate] at h
      cases h

end Percolator.Verify.AbstractVaultInvExitGate

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultInvExitGate."
