import Percolator.Verify.TypedLiqChainCommit
import LeanSVM.Verify.Hygiene

/-!
Owner- and size-preserving wrapper around compiled `Core.dispatch` Op 12 (`Liquidate mode = 0`)
for chaining bankrupt-loser liquidation directly into `Op 16 ResolveMarket`.
-/

namespace Percolator.Verify.AbstractLiveWinnerHaircutStep

open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqChainCommit

/-- Bankrupt single-leg Op 12 (`mode = 0`) chain execution preserving market owner and
market/portfolio byte sizes for downstream `ResolveMarket` composition. -/
theorem liquidate_mode0_chain_meta (c : Chain)
    (pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey : Pubkey)
    (h : Mode0ChainConditions c pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey) :
    ∃ t, Core.dispatch ACC_MEM_LO
        (serializeTx c (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey [])
          [] liqMode0Ix pid) = .ok () t ∧
      let post := commitTx c
        (liqMetas dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey []) [] t
      (∃ m1 f1, post.accts dexKey = some h.d ∧ post.accts mktKey = some m1 ∧
        post.accts pflKey = some f1 ∧ m1.owner = pid ∧ m1.data.size = h.m.data.size ∧
        f1.data.size = h.f.data.size ∧
        Market.readBytes m1.data =
          { closeWdM { Market.readBytes h.m.data with status := STATUS_WINDDOWN }
              (portfolioLayout.readSlotBytes h.f.data h.i.toNat).side
              (portfolioLayout.readSlotBytes h.f.data h.i.toNat).rawBasis with
            activeLegs := (Market.readBytes h.m.data).activeLegs - 1 }) ∧
      ∀ k, k ≠ mktKey → k ≠ pflKey → post.accts k = c.accts k := by
  obtain ⟨t, dispatch, -, ⟨⟨_, m', _, _, dexKept, hm', -, -, rfl, market, -⟩, untouched⟩, m1, f1, hm1, hf1, owner,
    msize, fsize⟩ := liquidate_mode0_chain_framed c pid dexKey mktKey pflKey liqTokKey mintKey vaultKey tokProgKey h
  obtain rfl := Option.some.inj (hm'.symm.trans hm1)
  exact ⟨t, dispatch, ⟨_, _, dexKept, hm1, hf1, owner, msize, fsize, market⟩, untouched⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiveWinnerHaircutStep."

end Percolator.Verify.AbstractLiveWinnerHaircutStep
