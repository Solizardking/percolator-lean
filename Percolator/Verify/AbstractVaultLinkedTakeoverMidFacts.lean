import Percolator.Verify.AbstractVaultLinkedTakeoverSweepStep
import LeanSVM.Verify.Hygiene

/-!
Pre-state facts of `PercolatorVault` Op 4 carried across the liquidation CPI (Issue #176).

The fee sweep is a Core `DepositCollateral` step from the post-liquidation commit `cMid`, so its side
conditions are needed on `cMid`. `mid_facts` derives them from pre-state premises on `c` and from what
`takeover_liq_step` exports about the liquidation: DEX records other than the liquidated DEX are unchanged
in the abstract world, the liquidated DEX's vault token account stays an initialized SPL account, and every
other initialized SPL account keeps its token owner and delegate. No premise is about `cMid` or its world.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverMidFacts

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCore21MultiDex
open Percolator.Verify.AbstractCore21ForeignFrame

theorem mid_facts {coreId dexKey kD kV kS : Pubkey} {c cMid : AccountDb} {w wMid : AbstractWorld} {d : Dex}
    (hR : AbsRel coreId c w) (hRM : AbsRel coreId cMid wMid)
    (hVaultKey : ∀ a, c.accts kD = some a → IsDexAcct coreId a → (dexOf a).vaultPda = kV)
    (hOwnA : DexVaultPdaOwned coreId c dexKey)
    (hNoSig : ∀ dA, c.accts dexKey = some dA → IsDexAcct coreId dA → (dexOf dA).vaultPda ≠ kS)
    (hDisj : ForeignVaultDistinct coreId dexKey c kD)
    (hD : w.dex kD = some d) (hDexKeep : ∀ k, k ≠ kD → wMid.dex k = w.dex k)
    (hVaultBal : ∃ b, wMid.splBalances d.vaultPda = some b)
    (hSplKeep : ∀ k vA, c.accts k = some vA → vA.isInitSplTokenV1 → k ≠ d.vaultPda →
      ∃ vA', cMid.accts k = some vA' ∧ vA'.isInitSplTokenV1 ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = vA.splDelegateOpt) :
    (∃ vA, cMid.accts kV = some vA ∧ vA.isInitSplTokenV1) ∧ DexVaultPdaOwned coreId cMid dexKey ∧
    (∀ dA, cMid.accts dexKey = some dA → IsDexAcct coreId dA → (dexOf dA).vaultPda ∉ [kS]) ∧ kD ≠ dexKey ∧
    ∀ dA, cMid.accts dexKey = some dA → IsDexAcct coreId dA →
      kD ≠ (dexOf dA).vaultPda ∧ kV ≠ dexKey ∧ kV ≠ (dexOf dA).vaultPda := by
  obtain ⟨aD, haD, hIsD, hdD⟩ := (hR.dexRel kD d).mp hD
  have hVK : d.vaultPda = kV := hdD ▸ hVaultKey aD haD hIsD
  have hBack (dA' : ChainAcct) (h1 : cMid.accts dexKey = some dA') (h2 : IsDexAcct coreId dA') :
      ∃ dA, c.accts dexKey = some dA ∧ IsDexAcct coreId dA ∧ dexOf dA = dexOf dA' := by
    have hW : wMid.dex dexKey = some (dexOf dA') := (hRM.dexRel _ _).mpr ⟨dA', h1, h2, rfl⟩
    rw [hDexKeep dexKey (Ne.symm hDisj.1)] at hW
    exact (hR.dexRel _ _).mp hW
  refine ⟨?_, fun dA' h1 h2 => ?_, fun dA' h1 h2 => ?_, hDisj.1, fun dA' h1 h2 => ?_⟩
  · obtain ⟨b, hb⟩ := hVaultBal
    rw [hVK] at hb
    obtain ⟨a, ha, hInit, _⟩ := (hRM.splRel _ _).mp hb
    exact ⟨a, ha, hInit⟩
  · obtain ⟨dA, hA, hIsA, hEq⟩ := hBack dA' h1 h2
    obtain ⟨vA, hv, hInit, hOwn, hDel⟩ := hOwnA dA hA hIsA
    have hNe : (dexOf dA).vaultPda ≠ d.vaultPda := fun h =>
      ((hDisj.2 dA hA hIsA).2 aD haD hIsD).2 (hdD ▸ h.symm)
    obtain ⟨vA', hv', hInit', hOwn', hDel'⟩ := hSplKeep _ vA hv hInit hNe
    rw [← hEq]
    exact ⟨vA', hv', hInit', hOwn'.trans hOwn, hDel'.trans hDel⟩
  · obtain ⟨dA, hA, hIsA, hEq⟩ := hBack dA' h1 h2
    rw [← hEq, List.mem_singleton]
    exact hNoSig dA hA hIsA
  · obtain ⟨dA, hA, hIsA, hEq⟩ := hBack dA' h1 h2
    obtain ⟨hN1, hF⟩ := hDisj.2 dA hA hIsA
    obtain ⟨hN2, hN3⟩ := hF aD haD hIsD
    rw [hdD, hVK] at hN2 hN3
    rw [← hEq]
    exact ⟨hN1, hN2, hN3⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverMidFacts."
end Percolator.Verify.AbstractVaultLinkedTakeoverMidFacts
