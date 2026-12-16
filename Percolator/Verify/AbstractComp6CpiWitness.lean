/-
  Percolator.Verify.AbstractComp6CpiWitness
  Non-vacuity of the compiled CPI-backed `InsuranceModule` step (Issue #176).

  `insCpi_deposit_inhabited` inhabits `CompiledInsCpiStep.deposit` on the funded fixture chain `witChain0`
  of `AbstractAuthenticPoolWitness`: a 100-unit insurance deposit through the compiled `handleDepositK` whose
  linked Core Op 8 CPI runs the real `Core.dispatch` and SPL `TransferChecked`. Every premise of the
  constructor (program separation, the Core key at account 9, positive pool supply, the SPL DEX vault and
  the foreign-vault frame) is discharged on that chain, so the step relation and the Tier-A trace over it
  are not vacuous.
-/
import Percolator.Verify.AbstractComp6CpiTrace
import Percolator.Verify.AbstractAuthenticPoolWitness
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractComp6CpiWitness

open LeanSVM LeanSVM.Verify LeanSVM.Input Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.TypedAuthenticCoreReplayPrims Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedAgavePoolTrace
open Percolator.Verify.AbstractAuthenticPoolSetup Percolator.Verify.AbstractAuthenticPoolInv
open Percolator.Verify.AbstractAuthenticPoolDispatch Percolator.Verify.AbstractAuthenticPoolWitness
open Percolator.Verify.AbstractAuthenticModuleSlotRead
open Percolator.Verify.AbstractAuthenticLinkedMetaPres Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCore21MultiDex Percolator.Verify.AbstractInsLinkedDeposit
open Percolator.Verify.AbstractComp6CpiTrace

/-- **The compiled CPI-backed deposit step is inhabited** on the funded fixture chain. -/
theorem insCpi_deposit_inhabited :
    ∃ c', CompiledInsCpiStep concreteTypedWorld.progId witModId concreteTypedWorld.dexKey witChain0 c' := by
  obtain ⟨post, _, hInv, hDisp, _, ⟨dPost, hdPost, hBal⟩, _⟩ := concrete_funded_deposit_witness
  have hDep := (dispatch_linked_op_run witBounds (by decide) (by decide : byteArrayRead witIx 0 = 1) hDisp).1 rfl
  unfold handleDeposit at hDep
  obtain ⟨kind, uP, hPeek, hRunK⟩ := (bind_ok_iff ..).mp hDep
  obtain ⟨rfl, rfl⟩ := peekPoolKind_at_slot0 witBounds (by decide) (by
      simp only [witSpecs_eq]
      decide) rfl witSnap0.bound.insurancePool hPeek
  obtain ⟨dA, vA, hdA, _, hVk, _, hvA, hVi, _⟩ := id hInv
  have hDexPre : witChain0.accts concreteTypedWorld.dexKey = some witDexAcct := rfl
  have hBalPre : (dexOf witDexAcct).vaultBalance = 4000 := by
    unfold dexOf Dex.readBytes
    simp only [witDexAcct, byteArrayReadU64_mkBytes]
    decide
  refine ⟨_, .deposit false witEnv.modNeCore witEnv.modNeSpl concreteTypedWorld.hProgNe2022 witBounds
    (by decide) ?_ ?_ hRunK ?_⟩
  · have hPool : witChain0.acctOrEmpty (metaKeyOrZero witMetas 0) = witInsPoolAcct := rfl
    unfold insTotalShares
    rw [hPool]
    simp only [witInsPoolAcct, byteArrayReadU64_mkBytes]
    decide
  · intro a ha _
    have hK : metaKeyOrZero witMetas 3 = concreteTypedWorld.dexKey := by decide
    obtain rfl := Option.some.inj ((hK ▸ ha).symm.trans hdA)
    exact ⟨vA, hVk ▸ hvA, hVi⟩
  · intro d0 hd0 _ ⟨d1, hd1, _, hEq⟩
    obtain rfl := Option.some.inj (hd0.symm.trans hDexPre)
    obtain rfl := Option.some.inj (hd1.symm.trans hdPost)
    have h := (congrArg Dex.vaultBalance hEq).symm.trans hBal
    rw [hBalPre] at h
    exact absurd h (by decide)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractComp6CpiWitness."
end Percolator.Verify.AbstractComp6CpiWitness
