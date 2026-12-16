import Percolator.Verify.AbstractLiqMode1ChainB
namespace Percolator.Verify.AbstractLiqMode1ChainC
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward Percolator
  Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Verify.AbstractWindDownAndLiveness
  Percolator.Verify.TypedGeneralLiveness Percolator.Verify.AbstractLiqForwardHelpers
  Percolator.Verify.AbstractLiqMode1ExistsA Percolator.Verify.AbstractLiqMode1ExistsB
  Percolator.Verify.AbstractLiqMode1ExistsC Percolator.Verify.TypedLiqChainCommit LeanSVM.Verify.TxBuilderAuto
  LeanSVM.Verify.TxCommitFrame Percolator.Verify.AbstractGovernanceSpecs LeanSVM.Verify.WireAuto
  LeanSVM.Verify.WireAuto.CpiBufAuto Percolator.Verify.AbstractLiqMode1HelpersA
  Percolator.Verify.AbstractLiqMode1HelpersB Percolator.Verify.AbstractWindDownTrace
  Percolator.Verify.TypedLiquidationExists Percolator.Verify.AbstractLiqMode1ChainA
  Percolator.Verify.AbstractLiqMode1ChainB
attribute [local irreducible] serializeTx
/-- Sufficient-condition liquidation existence across the three supported liquidation families: unsigned
`Op 13` dead-leg cleanup (`DeadConditions`), unsigned `Mode 0` single-leg bankrupt liquidation
(`Mode0ChainConditions`), and keeper-signed `Mode 1` settled zero-fee active-market takeover
(`Mode1ChainConditions`). -/
theorem undercollateralized_portfolio_admits_liquidation (c : Chain) (pid : Pubkey) (hCpi : VerifyCpiHandler)
    (dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey keeperPflKey keeperOwnerKey : Pubkey)
    (conditions : (Nonempty (DeadConditions c pid dexKey mktKey pflKey) ∨
      Nonempty (Mode0ChainConditions c pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey)) ∨
      Nonempty (Mode1ChainConditions c pid
        ⟨dexKey, mktKey, pflKey, liqTokKey, mintKey, vaultKey, tokProgKey, keeperPflKey, keeperOwnerKey⟩)) :
    (∃ metas ix t, Core.dispatch ACC_MEM_LO (serializeTx c metas [] ix pid) = .ok () t ∧
      ((∃ h : DeadConditions c pid dexKey mktKey pflKey,
        metas = op17Metas dexKey mktKey pflKey ∧ ix = clearDeadIx ∧ DeadPost h t) ∨
      (∃ h : Mode0ChainConditions c pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey,
        metas = liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey [] ∧ ix = liqMode0Ix ∧
        Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO (serializeTx c metas [] ix pid) = .ok () t ∧
        Mode0ChainPost c dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []
          h.d h.m h.f h.v h.i.toNat t))) ∨
    (∃ h : Mode1ChainConditions c pid
      ⟨dexKey, mktKey, pflKey, liqTokKey, mintKey, vaultKey, tokProgKey, keeperPflKey, keeperOwnerKey⟩, ∃ sPost,
      Core.dispatch ACC_MEM_LO (serializeTxWithCpi c (Mode1Keys.metas
        ⟨dexKey, mktKey, pflKey, liqTokKey, mintKey, vaultKey, tokProgKey, keeperPflKey, keeperOwnerKey⟩)
        [keeperOwnerKey] liqMode1Ix pid hCpi) = .ok () sPost ∧
      Mode1ChainPost c ⟨dexKey, mktKey, pflKey, liqTokKey, mintKey, vaultKey, tokProgKey, keeperPflKey,
        keeperOwnerKey⟩ h.d h.m h.f h.kpA h.i.toNat h.k.toNat (commitTx c (Mode1Keys.metas
        ⟨dexKey, mktKey, pflKey, liqTokKey, mintKey, vaultKey, tokProgKey, keeperPflKey, keeperOwnerKey⟩)
        [keeperOwnerKey] sPost)) :=
  conditions.elim (fun mode0 => Or.inl (bankrupt_single_leg_or_dead_chain_liquidation c pid dexKey mktKey pflKey
    liqTokKey mintKey vaultKey tokProgKey mode0)) fun ⟨h⟩ =>
      Or.inr ⟨h, handleLiquidate_mode1_chain_exists c pid _ hCpi h⟩
end Percolator.Verify.AbstractLiqMode1ChainC
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMode1ChainC."
