import Percolator.Verify.TypedVaultOpenDelayedWitness

/-!
Concrete dispatcher inputs for the slot-100 delayed open-leg vault fixture.
The stable Core CPI read certificate and final dispatch witness remain to be proved.
-/
namespace Percolator.Verify.TypedVaultOpenDelayedWitnessRun

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.TypedAccounts Percolator.PercolatorVault
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.TypedVaultOpenDelayedDischarge
open Percolator.Verify.TypedVaultOpenDelayedWitness
/-- Resolve the imported private fixture without copying its state or changing its source. -/
elab "fixture%" n:ident : term => do
  let wanted := `Percolator.Verify.TypedVaultOpenDelayedWitness ++ n.getId
  for (name, _) in (← Lean.getEnv).constants.toList do
    if Lean.privateToUserName? name == some wanted then
      return Lean.mkConst name
  throwError "Missing imported fixture declaration {wanted}"

private abbrev witnessState : SvmState := fixture% witnessState
private abbrev witnessAccs : Accs := fixture% witnessAccs
private abbrev witnessAcc : Nat → AccountView := fixture% witnessAcc
private abbrev pvAccounts := fixture% pvAccounts
private abbrev fixtureSpecs := fixture% fixtureSpecs

abbrev s0 : SvmState := witnessState
abbrev a : Accs := witnessAccs
abbrev mkts : List AccountView := [witnessAcc 11]
abbrev ix : LeanSVM.ByteSlice := ⟨17180018352, 9⟩
abbrev progId : Ptr := 17180018361

private instance (p : Ptr) (n : Nat) : Decidable (inAccMem p n) := by
  unfold inAccMem
  infer_instance

private instance (p n q m : UInt64) : Decidable (spansDisjoint p n q m) := by
  unfold spansDisjoint
  infer_instance

private theorem valid : ValidSerializedInput s0 ACC_MEM_LO (fixtureSpecs pvAccounts) 9 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro k hk
  have slots : ∀ j : Fin 14, ValidAccSlot s0 (accPtr ACC_MEM_LO (fixtureSpecs pvAccounts) j.val)
      ((fixtureSpecs pvAccounts)[j.val]'(by exact j.isLt)) := by decide +kernel
  exact slots ⟨k, hk⟩

private theorem hdr_hp :
    Input.parseIxOnly ACC_MEM_LO s0 = .ok (14, a.vault, ix, progId) s0 := by
  have parsed := valid.parseIxOnly_valid
  have endPtr : afterAccsPtr ACC_MEM_LO (fixtureSpecs pvAccounts) = 17180018344 := by decide +kernel
  rw [endPtr] at parsed
  exact parsed

private theorem hdr : HdrN 14 ACC_MEM_LO a ix progId s0 := by
  constructor
  · exact hdr_hp
  all_goals first
    | decide +kernel
    | exact (nextCursor_ok_iff ..).mpr ⟨rfl, by decide +kernel⟩

private theorem lay : LayTrail a ix mkts := by
  constructor
  · constructor
    all_goals decide +kernel
  all_goals
    simp only [mkts, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel

private theorem nav : NavHyp a ix s0.slot s0 := by
  constructor
  all_goals decide +kernel

private theorem burn : B1HypFull a ix s0 := by
  constructor
  · decide +kernel
  · intro _
    decide +kernel
  · decide +kernel

private theorem payout : payoutOfFull a ix s0 = 1 := by decide +kernel

/-- Concrete dispatcher inputs and payout arithmetic, reusing the imported open fixture exactly. -/
theorem open_delayed_fixture_dispatch_inputs :
    HdrN 14 ACC_MEM_LO a ix progId s0 ∧ LayTrail a ix mkts ∧ NavHyp a ix s0.slot s0 ∧
    B1HypFull a ix s0 ∧ WithdrawSafety a mkts 14 s0 ∧ payoutOfFull a ix s0 = 1 :=
  ⟨hdr, lay, nav, burn, open_delayed_fixture_withdrawSafety, payout⟩

end Percolator.Verify.TypedVaultOpenDelayedWitnessRun

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultOpenDelayedWitnessRun."
