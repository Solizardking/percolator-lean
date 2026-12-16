import Percolator.Verify.AbstractLinkedCpi7CollateralRefine
import Percolator.Verify.AbstractCore21TierA
import LeanSVM.Verify.Hygiene

/-!
Top-level Core `DepositCollateral` as a 21-op step with its commit sizes (Issue #176).

`deposit_top_facts` takes one successful top-level `handleDepositCollateral` run on a chain `cM` and
concludes the exact 21-op Core step over `AbsRel`, the share frame, and that the four writable accounts of
the instruction (DEX, portfolio, source token, vault token) keep their data sizes in the commit. The premises
about the vault token account and the protected DEX are stated with the instruction's own keys: the vault
PDA of the instruction's DEX is read back from the run (`Authorization.vault`), so no premise mentions the
DEX record's `vaultPda` field. It is the callee side of a linked `DepositCollateral` CPI whose pre-state is
not the transaction's entry chain (the fee sweep of `PercolatorVault` Op 4).
-/
namespace Percolator.Verify.AbstractLinkedClockDeposit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultSpecs Percolator.Verify.TypedVaultWire
open Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreStep Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCore21MultiDex Percolator.Verify.AbstractCore21TierA
open Percolator.Verify.AbstractCore21ForeignFrame
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractCoreShareFrame
open Percolator.Verify.AbstractCoreShareFrameVault

theorem deposit_top_facts {coreId dexKey : Pubkey} {cM : AccountDb} {cpiMetas : List TxAccMeta}
    {cpiSg : List Pubkey} {cpiIx : ByteArray} {w : AbstractWorld} {t : SvmState}
    (hR : AbsRel coreId cM w) (hB : AgaveTxBounds cM cpiMetas cpiSg cpiIx) (hNe22 : coreId ≠ splToken2022ProgId)
    (hTop : handleDepositCollateral ACC_MEM_LO
      (serializeTxWithCpi cM cpiMetas cpiSg cpiIx coreId defaultCpiHandler) = .ok () t)
    (hTokAcc : ∃ vA, cM.accts (metaKeyOrZero cpiMetas 5) = some vA ∧ vA.isInitSplTokenV1)
    (hOwnA : DexVaultPdaOwned coreId cM dexKey)
    (hNoSig : ∀ dA, cM.accts dexKey = some dA → IsDexAcct coreId dA → (dexOf dA).vaultPda ∉ cpiSg)
    (hNeD : metaKeyOrZero cpiMetas 0 ≠ dexKey)
    (hDisjA : ∀ dA, cM.accts dexKey = some dA → IsDexAcct coreId dA →
      metaKeyOrZero cpiMetas 0 ≠ (dexOf dA).vaultPda ∧ metaKeyOrZero cpiMetas 5 ≠ dexKey ∧
      metaKeyOrZero cpiMetas 5 ≠ (dexOf dA).vaultPda) :
    ∃ w', AbsRel coreId (commitTx cM cpiMetas cpiSg t) w' ∧ AbstractCore21Step dexKey w w' ∧
      (∀ track, CoreSep coreId track → sharesOf track (commitTx cM cpiMetas cpiSg t) = sharesOf track cM) ∧
      ∀ i : Nat, i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5 →
        ∃ a', (commitTx cM cpiMetas cpiSg t).accts (metaKeyOrZero cpiMetas i) = some a' ∧
          a'.data.size = (cM.acctOrEmpty (metaKeyOrZero cpiMetas i)).data.size := by
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave coreId
  obtain ⟨b, hAuth, _, _, _, hPre, ⟨hPost, _⟩, _, _⟩ := handleDepositCollateral_complete_noWrap hB hPol hNe22 hTop
  have hK (i : Fin 7) : metaKeyOrZero cpiMetas i.val = b.key i := metaKeyOrZero_eq_bundle_key b i
  have hvKey : b.key 5 = (dexOf (b.acct 0)).vaultPda :=
    hAuth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)
  have hDexEq (a : ChainAcct) (ha : cM.accts (metaKeyOrZero cpiMetas 0) = some a) : a = b.acct 0 :=
    (acctOrEmpty_eq_of_lookup ((hK 0) ▸ ha)).symm
  have hV0 : SingleDexHasVaultSpl coreId cM (metaKeyOrZero cpiMetas 0) := by
    intro a ha _
    rw [hDexEq a ha, ← hvKey, ← hK 5]
    exact hTokAcc
  have hDisj : ForeignVaultDistinct coreId dexKey cM (metaKeyOrZero cpiMetas 0) := by
    refine ⟨hNeD, fun dA hA hIsA => ⟨(hDisjA dA hA hIsA).1, fun dF hF _ => ?_⟩⟩
    rw [hDexEq dF hF, ← hvKey, ← hK 5]
    exact (hDisjA dA hA hIsA).2
  obtain ⟨w', hR', h21⟩ := compiled_core21_refines coreId dexKey defaultCpiHandler _ _ w hR
    (compiledCore21_of_foreignDep hOwnA hNoSig hV0 hB hPol hNe22 hTop hDisj)
  have hTok : b.key 6 = splTokenProgId := by
    obtain ⟨vA, hvLk, hvSpl⟩ := hTokAcc
    have hEqV : b.acct 5 = vA := acctOrEmpty_eq_of_lookup ((hK 5) ▸ hvLk)
    exact hAuth.vaultOwner.symm.trans (hEqV ▸ hvSpl.1)
  have hSpl := hPost.spl hTok
  refine ⟨w', hR', h21, fun track hSep => postGen_sharesFrame hSep hPre hPost hTok, fun i hi => ?_⟩
  rcases hi with rfl | rfl | rfl | rfl
  · obtain ⟨a, ha, _, hSz, _⟩ := hPost.dexCommit
    exact ⟨a, (hK 0).symm ▸ ha, (hK 0).symm ▸ hSz⟩
  · obtain ⟨a, ha, _, hSz, _⟩ := hPost.stateCommit
    exact ⟨a, (hK 1).symm ▸ ha, (hK 1).symm ▸ hSz⟩
  · obtain ⟨a, ha, _, hSz, _⟩ := hSpl.srcCommit
    exact ⟨a, (hK 3).symm ▸ ha, (hK 3).symm ▸ (hSz.trans hSpl.srcSize.symm)⟩
  · obtain ⟨a, ha, _, hSz, _⟩ := hSpl.dstCommit
    exact ⟨a, (hK 5).symm ▸ ha, (hK 5).symm ▸ (hSz.trans hSpl.dstSize.symm)⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedClockDeposit."
end Percolator.Verify.AbstractLinkedClockDeposit
