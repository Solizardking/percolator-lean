import Percolator.Verify.AbstractAuthenticPoolSetup
import LeanSVM.Verify.Hygiene
/-! # Funded-Boundary Fixture: Core Invariant and NAV Snapshot (Issue #133)

`witChain0_inv` (`concreteTypedWorld.Inv` at the exact boundary `dex.vaultBalance = 4000 = vault.splAmount`) and
the bound snapshot `witSnap0`, read off the closed fixture bytes. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractAuthenticPoolInv
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.AbstractAuthenticPoolSetup

theorem witChain0_inv : concreteTypedWorld.Inv witChain0 := by
  refine ⟨witDexAcct, witVaultAcct, rfl, ⟨rfl, mkBytes_size 136 _, ?_⟩, ?_, ?_,
    rfl, ⟨rfl, mkBytes_size 165 _, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dexOf Dex.readBytes
    simp only [witDexAcct, byteArrayReadU32_mkBytes]
    decide
  · unfold dexOf Dex.readBytes
    simp only [witDexAcct, byteArrayReadPubkey_mkBytes]
    decide
  · unfold DexBucketsConserved dexOf Dex.readBytes
    simp only [witDexAcct, byteArrayReadU64_mkBytes]
    decide
  · unfold ChainAcct.splState
    simp only [witVaultAcct, byteArrayRead_mkBytes]
    decide
  · unfold ChainAcct.splMint dexOf Dex.readBytes
    simp only [witVaultAcct, witDexAcct, byteArrayReadPubkey_mkBytes]
    decide
  · unfold ChainAcct.splOwner
    simp only [witVaultAcct, byteArrayReadPubkey_mkBytes]
    decide
  · unfold ChainAcct.splDelegateOpt
    simp only [witVaultAcct, byteArrayReadU32_mkBytes]
    decide
  · unfold dexOf Dex.readBytes ChainAcct.splAmount
    simp only [witDexAcct, witVaultAcct, byteArrayReadU64_mkBytes]
    decide
  · intro k a ha hM _
    rcases witAccts_size_mem ha with rfl | hSz
    · unfold MktGlobalInv mktOf Market.readBytes
      simp only [witMktAcct, byteArrayRead_mkBytes, byteArrayReadU16_mkBytes, byteArrayReadU64_mkBytes]
      decide
    · exact absurd hM.2.1 hSz.1
  · intro k a ha hP _
    rcases witAccts_size_mem ha with rfl | hSz
    · exact absurd hP.2.1 (by
        rw [witMktAcct, mkBytes_size]
        decide)
    · exact absurd hP.2.1 hSz.2

def witSnap0 : Snapshot witTracking where
  chain := witChain0
  nav := ⟨witMktAcct, 500, ⟨500, 500, 500, 0, 0⟩⟩
  bound := by
    refine ⟨rfl, ⟨rfl, mkBytes_size 464 _, ?_⟩, ?_, ?_, ?_, ?_,
      ⟨witInsPoolAcct, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨witBufPoolAcct, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · unfold acctMagic
      simp only [witMktAcct, byteArrayReadU32_mkBytes]
      decide
    · simp only [witMktAcct, byteArrayReadU64_mkBytes]
      decide
    · unfold acctMktInsuranceAuth
      simp only [witMktAcct, byteArrayReadPubkey_mkBytes]
      decide
    · unfold acctMktBufferAuth
      simp only [witMktAcct, byteArrayReadPubkey_mkBytes]
      decide
    · unfold acctMktMaxFrontBps
      simp only [witMktAcct, byteArrayReadU16_mkBytes]
      decide
    · rw [witInsPoolAcct, mkBytes_size]
      decide
    · simp only [witInsPoolAcct, byteArrayReadU32_mkBytes]
      decide
    · simp only [witInsPoolAcct, byteArrayRead_mkBytes]
      decide
    · simp only [witInsPoolAcct, byteArrayReadPubkey_mkBytes]
      decide
    · simp only [witInsPoolAcct, witMktAcct, byteArrayReadU64_mkBytes]
      decide
    · simp only [witInsPoolAcct, byteArrayReadU64_mkBytes]
      decide
    · rw [witBufPoolAcct, mkBytes_size]
      decide
    · simp only [witBufPoolAcct, byteArrayReadU32_mkBytes]
      decide
    · simp only [witBufPoolAcct, byteArrayRead_mkBytes]
      decide
    · simp only [witBufPoolAcct, byteArrayReadPubkey_mkBytes]
      decide
    · simp only [witBufPoolAcct, witMktAcct, byteArrayReadU64_mkBytes]
      decide
    · simp only [witBufPoolAcct, byteArrayReadU64_mkBytes]
      decide
    · unfold acctMktBuffer
      simp only [witMktAcct, byteArrayReadU64_mkBytes]
      decide

end Percolator.Verify.AbstractAuthenticPoolInv
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticPoolInv."
