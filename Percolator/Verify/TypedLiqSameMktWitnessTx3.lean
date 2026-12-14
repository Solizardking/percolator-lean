/-
  Issue #161 (Constructive Tx 3 Proof for the 3-Tx Same-Market Witness, `defaultCpiHandler`):
  Proves symbolically (ZERO `decide +kernel` on `SolanaM`) that retrying compiled
  `handleLiquidate` on Alice on `wChain2` (`capital = 11`) AND on `wChain2ZeroCap` (`capital = 0`)
  both revert with exact error code `PErr.positionHealthy` (`116`).
-/
import Percolator.Verify.TypedLiqSameMktWitnessTx3Step
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqSameMktWitnessTx3

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Exists Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedLiqMode1StackFrame Percolator.Verify.TypedLiqChainCommit
open Percolator.Verify.TypedLiqMode1Chain Percolator.Verify.TypedLiquidationExists
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedLiqCrossState
open Percolator.Verify.TypedLiqSameMktWitnessData Percolator.Verify.TypedLiqSameMktWitnessDecode
open Percolator.Verify.TypedLiqSameMktWitnessTx1Prep Percolator.Verify.TypedLiqSameMktWitnessTx1
open Percolator.Verify.TypedLiqSameMktWitnessTx2Prep Percolator.Verify.TypedLiqSameMktWitnessTx2
open Percolator.Verify.TypedLiqSameMktWitnessTx3Prep Percolator.Verify.TypedLiqSameMktWitnessTx3Step

private theorem commitTx_slot_eq (c : Chain) (m : List TxAccMeta) (sg : List Pubkey) (s : SvmState) :
    (commitTx c m sg s).slot = c.slot := rfl

private theorem zeroCapChain_slot (c : Chain) : (zeroCapChain c).slot = c.slot := rfl

private theorem zeroCapChain_accts_ne (c : Chain) {k : Pubkey} (h : k ≠ wAliceKey) :
    (zeroCapChain c).accts k = c.accts k := by
  unfold zeroCapChain
  simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]

private theorem zeroCapChain_accts_alice (c : Chain) :
    (zeroCapChain c).accts wAliceKey = (c.accts wAliceKey).map zeroAliceCap := by
  unfold zeroCapChain
  simp only [beq_self_eq_true, ↓reduceIte]

private theorem wChain2_slot : wChain2.slot = 100 :=
  (commitTx_slot_eq wChain1 wMetas2 wSg2 wPost2).trans
    ((commitTx_slot_eq wChain0 wMetas1 wSg1 wPost1).trans rfl)

private theorem wChain2ZeroCap_slot : wChain2ZeroCap.slot = 100 :=
  (zeroCapChain_slot wChain2).trans wChain2_slot

attribute [local irreducible] serializeTx wChain1 wChain2 wChain2ZeroCap

theorem wStep3_err_positionHealthy :
    errCodeOf wStep3 = some PErr.positionHealthy ∧
    errCodeOf wStep3ZeroCap = some PErr.positionHealthy ∧
    (pflOf (wChain2ZeroCap.acctOrEmpty wAliceKey)).capital = 0 := by
  have h1 := wStep1_constructive
  have h2 := wStep2_constructive
  have hA := wChain0_accts_core
  obtain ⟨d2, hd2, hd2Own, hd2Sz, hd2Rd⟩ := h2.2.1
  obtain ⟨m2, hm2, hm2Own, hm2Sz, hm2Rd⟩ := h2.2.2.1
  obtain ⟨a1, ha1, ha1Own, ha1Sz, ha1Hdr, ha1L0, ha1LO⟩ := h1.2.2.2.1
  have ha2 : wChain2.accts wAliceKey = some a1 :=
    (h2.2.2.2.1 wAliceKey (by decide) (by decide) (by decide)).trans ha1
  have hVault2 : wChain2.accts wVaultKey =
      some ⟨wVaultKey, splTokenProgId, 1000000, wZeros 165, false⟩ :=
    (h2.2.2.2.1 wVaultKey (by decide) (by decide) (by decide)).trans
      ((h1.2.2.2.2.1 wVaultKey (by decide) (by decide) (by decide)).trans hA.2.2.2.2.1)
  have hMint2 : wChain2.accts wMintKey =
      some ⟨wMintKey, splTokenProgId, 1000000, wZeros 82, false⟩ :=
    (h2.2.2.2.1 wMintKey (by decide) (by decide) (by decide)).trans
      ((h1.2.2.2.2.1 wMintKey (by decide) (by decide) (by decide)).trans hA.2.2.2.2.2.2.2.1)
  have hB3 : AgaveTxBounds wChain2 wMetas3 wSg1 wIx3 :=
    agaveTxBounds_of_sizes_eq wBounds0.2.2 h2.2.2.2.2
  obtain ⟨st1, hErr1⟩ := tx3_err_on_chain wChain2 11 (Or.inl rfl) hB3 wChain2_slot
    hd2 hd2Own hd2Sz hd2Rd hm2 hm2Own hm2Sz hm2Rd ha2 ha1Own ha1Sz ha1Hdr ha1L0 ha1LO
    hVault2 hMint2
  have hZ := zeroAliceCap_read ha1Sz ha1Hdr ha1L0 ha1LO
  have hZAc {k : Pubkey} (hne : k ≠ wAliceKey) : wChain2ZeroCap.accts k = wChain2.accts k := by
    unfold wChain2ZeroCap
    exact zeroCapChain_accts_ne wChain2 hne
  have hZA : wChain2ZeroCap.accts wAliceKey = some (zeroAliceCap a1) := by
    unfold wChain2ZeroCap
    rw [zeroCapChain_accts_alice, ha2]
    rfl
  have hB3Z : AgaveTxBounds wChain2ZeroCap wMetas3 wSg1 wIx3 :=
    agaveTxBounds_of_sizes_eq hB3 fun m _ => by
      unfold Chain.acctOrEmpty
      by_cases hk : m.key = wAliceKey
      · rw [hk, hZA, ha2]
        exact hZ.2.1.trans ha1Sz.symm
      · rw [hZAc hk]
  obtain ⟨st2, hErr2⟩ := tx3_err_on_chain wChain2ZeroCap 0 (Or.inr rfl) hB3Z wChain2ZeroCap_slot
    ((hZAc (by decide)).trans hd2) hd2Own hd2Sz hd2Rd
    ((hZAc (by decide)).trans hm2) hm2Own hm2Sz hm2Rd
    hZA (hZ.1.trans ha1Own) hZ.2.1 hZ.2.2.1 hZ.2.2.2.1 hZ.2.2.2.2
    ((hZAc (by decide)).trans hVault2) ((hZAc (by decide)).trans hMint2)
  have hErr1' : wStep3 = .err PErr.positionHealthy st1 :=
    (dispatch_eq_handleLiquidate hB3 (by decide) (by decide)).trans hErr1
  have hErr2' : wStep3ZeroCap = .err PErr.positionHealthy st2 :=
    (dispatch_eq_handleLiquidate hB3Z (by decide) (by decide)).trans hErr2
  refine ⟨errCodeOf_err hErr1', errCodeOf_err hErr2', ?_⟩
  unfold pflOf Chain.acctOrEmpty
  rw [hZA]
  simp only [hZ.2.2.1]

end Percolator.Verify.TypedLiqSameMktWitnessTx3

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktWitnessTx3."
