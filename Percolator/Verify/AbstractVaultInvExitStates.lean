import Percolator.Verify.AbstractVaultInvExitData
import Percolator.Verify.AbstractVaultInvExitKit

/-!
# Unified States of the Inventory-Bearing Exit Witness (Issue #195)

Three `VaultConcRaw` states over the Op 3 layout of `AbstractVaultInvExitData`, all with the user queued
(`userPending = 960000`), matured (`unlockSlot = 8 <= slot = 10`) and `totalIm > 0`:
- `raw0`: stage `0`, exit word `0` (`armed = false`), `totalIm = 10000`.
- `raw1`: `setExitReq raw0 10`, the commit of the compiled Op 7 (`armed = true`).
- `raw2`: stage `2`, the post-fill chain (`armed = true`, `totalIm = 5000`).
Proved here: the abstract field values, `AmmSep`, `AmmGeom`, `AmmCanon`, `AmmOut`, and `VaultConcBase`
for all three. The AMM context is account 12 of the Op 3 input (`wdAmm`), the canonical matcher context of
the vault portfolio. No flat bundle is needed because `totalIm > 0` throughout.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultInvExitStates

open LeanSVM LeanSVM.AccountView LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultSovereignModel Percolator.Verify.AbstractVaultSovereignConcState
open Percolator.Verify.AbstractVaultSovereignConcTx Percolator.Verify.AbstractVaultInvExitData
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultLpWitnessFixture
open Percolator.Verify.TypedCoreOwnerScopedNi Percolator.Verify.AbstractOpenOwnerBase

def raw0 : VaultConcRaw := ⟨wdS 0, 0, wdAmm, ACC_MEM_LO, wdA, wdIxS, wdPid, 14, [wdMkt]⟩
def raw1 : VaultConcRaw := setExitReq raw0 10
def raw2 : VaultConcRaw := { raw0 with svm := wdS 2 }

/-- The LP portfolio chain account of stage `st`. -/
abbrev ixPflAcct (st : Nat) : ChainAcct := wAcct sampleLpPflKey concreteTypedWorld.progId 1000000
  (ixPflData 1 2 (ixQty st) sampleVaultAuthPda (wPub sampleAmmCtxKey))

theorem ix_pfl_lk (st : Nat) : (ixDb st).accts sampleLpPflKey = some (ixPflAcct st) := by
  change (ixAccts st).find? (fun a => a.key == sampleLpPflKey) = _
  unfold ixAccts
  apply List.find?_cons_of_pos
  change (sampleLpPflKey == sampleLpPflKey) = true
  decide +kernel

theorem wdS_mem (st : Nat) : (wdS st).mem =
    (serializeTx (ixDb st) wdMetas [sampleUser2Key] wdIx sampleVaultProgId).mem := rfl

theorem ixPfl_size : (ixPflAcct 0).data.size = 976 ∧ (ixPflAcct 1).data.size = 976 := by decide +kernel

/-- Abstract fields of stage `0`: queued, matured, `totalIm = 10000`, not armed. -/
theorem raw0_fields :
    (absOfConc raw0).slot = 10 ∧ (absOfConc raw0).totalShares = 1000000 ∧
    (absOfConc raw0).pendingShares = 960000 ∧ (absOfConc raw0).userShares = 960000 ∧
    (absOfConc raw0).userPending = 960000 ∧ (absOfConc raw0).unlockSlot = 8 ∧
    (absOfConc raw0).depositCap = 2000000 ∧ (absOfConc raw0).totalIm = 10000 ∧
    (absOfConc raw0).vaultNav = 1000000 ∧ (absOfConc raw0).custody = 2000000 ∧
    (absOfConc raw0).armed = false ∧ (absOfConc raw0).coalitionWealth = 500000 := by
  simp only [absOfConc, raw0, VaultConcRaw.exitReq, VaultConcRaw.exitReqPtr]
  decide +kernel

/-- Abstract fields of stage `2`: still queued, `totalIm = 5000`, armed. -/
theorem raw2_fields :
    (absOfConc raw2).slot = 10 ∧ (absOfConc raw2).totalShares = 1000000 ∧
    (absOfConc raw2).pendingShares = 960000 ∧ (absOfConc raw2).userShares = 960000 ∧
    (absOfConc raw2).userPending = 960000 ∧ (absOfConc raw2).unlockSlot = 8 ∧
    (absOfConc raw2).depositCap = 2000000 ∧ (absOfConc raw2).totalIm = 5000 ∧
    (absOfConc raw2).vaultNav = 1000000 ∧ (absOfConc raw2).custody = 2000000 ∧
    (absOfConc raw2).armed = true ∧ (absOfConc raw2).coalitionWealth = 500000 := by
  simp only [absOfConc, raw2, raw0, VaultConcRaw.exitReq, VaultConcRaw.exitReqPtr]
  decide +kernel

theorem raw0_sep : AmmSep raw0 := by
  refine ⟨?_, ?_⟩
  · simp only [VaultConcRaw.exitReqPtr, raw0]
    decide +kernel
  · simp only [absReads, VaultConcRaw.exitReqPtr, raw0, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    decide +kernel

/-- The armed state differs from stage `0` only in `armed` (derived from `AmmSep`). -/
theorem raw1_abs : absOfConc raw1 = { absOfConc raw0 with armed := true, openGate := ConcOp3Open raw1 } :=
  abs_setExitReq raw0_sep 10

theorem raw_geom : AmmGeom wdAmm wdA := by
  refine ⟨by decide +kernel, ?_⟩
  simp only [opSpans, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  decide +kernel

theorem raw0_canon : AmmCanon raw0.svm wdAmm wdA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem raw1_canon : AmmCanon raw1.svm wdAmm wdA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem raw2_canon : AmmCanon raw2.svm wdAmm wdA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

set_option hygiene false in
local macro "amm_out" : tactic => `(tactic| (
  refine ⟨by decide +kernel, ?_, ?_⟩
  · simp only [wallSpans, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    decide +kernel
  · simp only [vtViewsTrail, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    decide +kernel))

theorem raw0_out : AmmOut raw0.svm wdAmm wdA [wdMkt] := by amm_out
theorem raw1_out : AmmOut raw1.svm wdAmm wdA [wdMkt] := by amm_out
theorem raw2_out : AmmOut raw2.svm wdAmm wdA [wdMkt] := by amm_out

private theorem base_of {c : VaultConcRaw} (hAmm : c.ammCtx = wdAmm) (hA : c.wdAccs = wdA)
    (hM : c.wdMkts = [wdMkt]) (hDc : (absOfConc c).depositCap = 2000000) (hUn : (absOfConc c).unlockSlot = 8)
    (hSh : (absOfConc c).userPending ≤ (absOfConc c).pendingShares ∧
      (absOfConc c).userPending ≤ (absOfConc c).userShares ∧
      (absOfConc c).userShares ≤ (absOfConc c).totalShares)
    (hIm : (absOfConc c).totalIm ≠ 0) (hC : AmmCanon c.svm wdAmm wdA) (hO : AmmOut c.svm wdAmm wdA [wdMkt]) :
    VaultConcBase 2000000 c :=
  ⟨⟨by omega, hDc, by
      rw [hUn]
      decide, fun _ => hSh⟩, fun _ h0 => absurd h0 hIm, hAmm ▸ hA ▸ raw_geom,
    hAmm ▸ Or.inr ⟨hC.len, hC.magic⟩, fun _ => hAmm ▸ hA ▸ hM ▸ ⟨Or.inr hC, hO⟩⟩

theorem raw0_base : VaultConcBase 2000000 raw0 := by
  obtain ⟨_, hTs, hPs, hUs, hUp, hUn, hDc, hIm, _⟩ := raw0_fields
  exact base_of rfl rfl rfl hDc hUn ⟨by omega, by omega, by omega⟩ (by omega) raw0_canon raw0_out

theorem raw1_base : VaultConcBase 2000000 raw1 := by
  obtain ⟨_, hTs, hPs, hUs, hUp, hUn, hDc, hIm, _⟩ := raw0_fields
  have hAbs := raw1_abs
  refine base_of rfl rfl rfl ?_ ?_ ⟨?_, ?_, ?_⟩ ?_ raw1_canon raw1_out
  all_goals
    rw [hAbs]
    dsimp only
    omega

theorem raw2_base : VaultConcBase 2000000 raw2 := by
  obtain ⟨_, hTs, hPs, hUs, hUp, hUn, hDc, hIm, _⟩ := raw2_fields
  exact base_of rfl rfl rfl hDc hUn ⟨by omega, by omega, by omega⟩ (by omega) raw2_canon raw2_out

end Percolator.Verify.AbstractVaultInvExitStates

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultInvExitStates."
