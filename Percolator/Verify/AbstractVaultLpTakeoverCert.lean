import Percolator.Verify.AbstractVaultLpMode1Pres
import Percolator.Verify.AbstractOpenOwnerKernelRules

/-!
Takeover-keeper liquidation certificate types (Issue #131).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpTakeoverCert

open LeanSVM LeanSVM.Verify
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractCoreExactRules
open Percolator.Verify.AbstractOpenOwnerBase Percolator.Verify.AbstractOpenOwnerKernelRules

/-- Compiled liquidation-trigger and fee-bound certificate for a victim distinct from `lpPflKey`. -/
inductive VictimLiqCert (w : TypedWorld) (c : AccountDb) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler)
    (sPost : SvmState) (lpPflKey : Pubkey) : Prop where
  | mk (bundle : TxSlotBundle c metas signers ix w.progId 7) (victimNe : bundle.key 2 ≠ lpPflKey)
      (run : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () sPost)
      (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
      (pid : Ptr) (mode side : UInt8) (n reqQty rawB idx slot mid sf freshCtx : UInt64)
      (sIn sSettle sD4 sFresh : SvmState)
      (head : LiqHead ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi)
        dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB idx slot mid sf freshCtx
        sIn sSettle sD4 sFresh)
      (trigger : LiquidationTrigger (PortfolioHeader.read sSettle victim.dataPtr).capital
        (Leg.read sSettle (legPtrAt victim.dataPtr idx)) sf)
      (feeBound : liqFeeExact (min reqQty.toNat rawB.toNat) (Market.read sIn mkt.dataPtr).markPrice.toNat
        (Market.read sIn mkt.dataPtr).liqFeeBps.toNat
        ((PortfolioHeader.read sSettle victim.dataPtr).capital.toNat +
          (Leg.read sSettle (legPtrAt victim.dataPtr idx)).lockedMm.toNat) ≤
        (PortfolioHeader.read sSettle victim.dataPtr).capital.toNat +
          (Leg.read sSettle (legPtrAt victim.dataPtr idx)).lockedMm.toNat)

/-- Rule-bounded takeover-keeper delta on an LP portfolio (`slot 7` of Core Op 12 `mode = 1`):
preserves `OpenPortfolioAt` and `matcherCtx`, enforces Core's post-takeover IM check on the keeper,
and certifies compiled victim `LiquidationTrigger` + exact fee bound on the distinct victim slot. -/
inductive TakeoverKeeperDelta (w : TypedWorld) (ownerKey lpPflKey : Pubkey)
    (c post : AccountDb) (before after : ChainAcct) : Prop where
  | mk (preLookup : c.accts lpPflKey = some before) (postLookup : post.accts lpPflKey = some after)
      (openPost : OpenPortfolioAt w.progId w.dexKey ownerKey post lpPflKey)
      (matcherKept : (pflOf after).matcherCtx = (pflOf before).matcherCtx)
      (postImOk : (pflOf after).totalIm.toNat ≤ (pflOf after).capital.toNat + (pflOf after).totalLockedMm.toNat)
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler)
      (sPost : SvmState) (committed : post = commitTx c metas signers sPost)
      (victimCert : VictimLiqCert w c metas signers ix cpi sPost lpPflKey)

theorem TakeoverKeeperDelta.preserves_open {w : TypedWorld} {ownerKey lpPflKey : Pubkey}
    {c post : AccountDb} {before after : ChainAcct}
    (h : TakeoverKeeperDelta w ownerKey lpPflKey c post before after) :
    OpenPortfolioAt w.progId w.dexKey ownerKey post lpPflKey ∧
    (pflOf after).matcherCtx = (pflOf before).matcherCtx ∧
    (pflOf after).totalIm.toNat ≤ (pflOf after).capital.toNat + (pflOf after).totalLockedMm.toNat := by
  cases h with
  | mk _ _ hOpen hCtx hIm _ _ _ _ _ _ _ => exact ⟨hOpen, hCtx, hIm⟩

#print axioms TakeoverKeeperDelta.preserves_open

end Percolator.Verify.AbstractVaultLpTakeoverCert

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpTakeoverCert."
