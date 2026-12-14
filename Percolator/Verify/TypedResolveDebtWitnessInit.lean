import Percolator.Verify.TypedResolveDebtWitnessFixture
import Percolator.Verify.TypedWindDownAndLiveness

/-!
# Concrete `InitDex` Genesis Step Witness (Issue #158)

Executes real compiled `Core.dispatch` Op 0 (`InitDex`) on `wC0` (verified `CleanGenesis`)
with `defaultCpiHandler` and derives `InitDexStep`, `GenesisFields`, `concreteTypedWorld.Inv`,
and readback of `dex`, `vault`, and all clean accounts.
-/

namespace Percolator.Verify.TypedResolveDebtWitnessInit

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedGenesisReachable
open Percolator.Verify.TypedResolveDebtWitnessFixture

private def checkedResult (result : SvmStep Unit) (post : SvmState → Prop)
    [∀ t, Decidable (post t)] : Bool :=
  match result with
  | .ok _ t => decide (post t)
  | .err _ _ => false

abbrev InitPost (t : SvmState) : Prop :=
  let c1 := commitTx wC0 initMetas [wPayer] t
  let d1 := c1.acctOrEmpty concreteTypedWorld.dexKey
  let v1 := c1.acctOrEmpty concreteTypedWorld.vaultKey
  (Dex.readBytes d1.data).decimals = 0 ∧
  v1.splState = 1 ∧ v1.splDelegateOpt = 0 ∧ byteArrayReadU32 v1.data 109 = 0

private theorem init_checked :
    checkedResult
      (handleInitDex ACC_MEM_LO (serializeTx wC0 initMetas [wPayer] initIx concreteTypedWorld.progId))
      InitPost = true := by
  decide +kernel

theorem wInitDex_bounds : AgaveTxBounds wC0 initMetas [wPayer] initIx := by
  unfold AgaveTxBounds
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [initMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem wInitDex_signerOk :
    ExtendedSignerOk concreteTypedWorld.isOffCurve concreteTypedWorld.allowedSigners
      concreteTypedWorld.allowedInboundPdas [wPayer] := by
  intro k hk
  simp only [List.mem_singleton] at hk
  subst hk
  have hNe : wPayer ≠ concreteTypedWorld.vaultKey := by decide
  exact (Classical.em _).elim (fun hOff => Or.inr ⟨hNe, hOff⟩) (fun hOn => Or.inl ⟨hNe, hOn⟩)

theorem wInitDex_step :
    ∃ t0, let c1 := commitTx wC0 initMetas [wPayer] t0
      InitDexStep concreteTypedWorld wC0 [wPayer] wMint wPayer c1 ∧
      GenesisFields concreteTypedWorld c1 wMint ∧
      concreteTypedWorld.Inv c1 ∧
      c1.slot = 1 ∧
      (∃ d1 v1, c1.accts concreteTypedWorld.dexKey = some d1 ∧
        c1.accts concreteTypedWorld.vaultKey = some v1 ∧
        d1.owner = concreteTypedWorld.progId ∧ d1.data.size = Dex.size.toNat ∧
        (Dex.readBytes d1.data).magic = MAGIC_DEX ∧
        (Dex.readBytes d1.data).decimals = 0 ∧
        v1.owner = splTokenProgId ∧ v1.data.size = 165 ∧
        v1.splMint = wMint ∧ v1.splOwner = concreteTypedWorld.vaultKey ∧
        v1.splAmount = 0 ∧ v1.splState = 1 ∧ v1.splDelegateOpt = 0 ∧
        byteArrayReadU32 v1.data 109 = 0) ∧
      (∀ k, k ≠ concreteTypedWorld.dexKey → k ≠ wPayer → k ≠ concreteTypedWorld.vaultKey →
        c1.accts k = wC0.accts k) := by
  have hChk := init_checked
  unfold checkedResult at hChk
  cases hRun : handleInitDex ACC_MEM_LO
      (serializeTx wC0 initMetas [wPayer] initIx concreteTypedWorld.progId) with
  | err _ _ => simp [hRun] at hChk
  | ok u t0 =>
    cases u
    simp only [hRun, decide_eq_true_eq] at hChk
    have hDisp : Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi wC0 initMetas [wPayer] initIx concreteTypedWorld.progId defaultCpiHandler) =
        .ok () t0 := by
      rw [serializeTxWithCpi_default,
        TypedWindDownAndLiveness.route_serialized wInitDex_bounds (by decide : 0 < initIx.size)]
      exact hRun
    have hStep : InitDexStep concreteTypedWorld wC0 [wPayer] wMint wPayer
        (commitTx wC0 initMetas [wPayer] t0) :=
      InitDexStep.committed ⟨rfl, rfl, rfl, rfl⟩ wInitDex_bounds wInitDex_signerOk
        (List.mem_singleton_self _) (defaultCpiHandler_satisfies_cpiPolicyAgave _)
        (by decide) (by decide) hDisp
    obtain ⟨hInv, hGen⟩ := genesis_initDex_establishes_globalInv concreteTypedWorld wC0_cleanGenesis hStep
    have ⟨d1, v1, hd1, hdT, _, _, hv1, hvInit, hvMint, hvOwn, hvDel, _⟩ := hInv
    have hdOr : (commitTx wC0 initMetas [wPayer] t0).acctOrEmpty concreteTypedWorld.dexKey = d1 := by
      rw [Chain.acctOrEmpty, hd1]
    have hvOr : (commitTx wC0 initMetas [wPayer] t0).acctOrEmpty concreteTypedWorld.vaultKey = v1 := by
      rw [Chain.acctOrEmpty, hv1]
    rcases hChk with ⟨hDec, hSt, _, hNat⟩
    rw [hdOr] at hDec
    rw [hvOr] at hSt hNat
    have hAmt : v1.splAmount = 0 := hvOr ▸ hGen.vaultAmount
    have hMintEq : v1.splMint = wMint := hvMint.trans (hdOr ▸ hGen.quoteMint)
    refine ⟨t0, hStep, hGen, hInv, rfl,
      ⟨d1, v1, hd1, hv1, hdT.1, hdT.2.1, hdT.2.2, hDec, hvInit.1, hvInit.2.1, hMintEq, hvOwn,
        hAmt, hSt, hvDel, hNat⟩, ?_⟩
    intro k hkD hkP hkV
    apply commitTx_readOnly_eq
    simp only [metaIsWritable, initMetas, List.any_cons, List.any_nil, Bool.or_false, Bool.and_false,
      Bool.and_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨Ne.symm hkD, Ne.symm hkP, trivial, Ne.symm hkV⟩

#print axioms wInitDex_step

end Percolator.Verify.TypedResolveDebtWitnessInit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtWitnessInit."
