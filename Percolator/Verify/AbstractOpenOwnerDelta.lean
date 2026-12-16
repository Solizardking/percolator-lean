/-
  Percolator.Verify.AbstractOpenOwnerDelta — Compiled open-portfolio rule relation
  `OpenPortfolioRuleDeltaWith`, nondelegation projection, and owner preservation.
-/
import Percolator.Verify.AbstractOpenOwnerBase
import Percolator.Verify.AbstractOpenOwnerMatcherDefs
import Percolator.Verify.AbstractOpenOwnerTxRulesC
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerDelta

open LeanSVM LeanSVM.Verify
open Percolator TypedChainComposition TypedCoreNoninterference
open Core.TradeAndLiqOps AbstractCoreExactRules
open AbstractOpenOwnerBase AbstractOpenOwnerMatcherDefs
open AbstractOpenOwnerTxRulesA AbstractOpenOwnerTxRulesB AbstractOpenOwnerTxRulesC

/-- Shared identity-preservation predicate across all portfolio-mutating Core routes. -/
abbrev PflIdentity (before after : ChainAcct) : Prop :=
  after.owner = before.owner ∧ after.data.size = before.data.size ∧
  (pflOf after).magic = (pflOf before).magic ∧ (pflOf after).dex = (pflOf before).dex ∧
  (pflOf after).owner = (pflOf before).owner

theorem PflIdentity.ofReadback
    {before after : ChainAcct} {hAfter hBefore : PortfolioHeader}
    (ownerEq : after.owner = before.owner) (sizeEq : after.data.size = before.data.size)
    (hEq : pflOf after = hAfter) (hPre : pflOf before = hBefore)
    (magicEq : hAfter.magic = hBefore.magic) (dexEq : hAfter.dex = hBefore.dex)
    (pflOwnEq : hAfter.owner = hBefore.owner) : PflIdentity before after :=
  ⟨ownerEq, sizeEq,
    (congrArg PortfolioHeader.magic hEq).trans (magicEq.trans (congrArg PortfolioHeader.magic hPre).symm),
    (congrArg PortfolioHeader.dex hEq).trans (dexEq.trans (congrArg PortfolioHeader.dex hPre).symm),
    (congrArg PortfolioHeader.owner hEq).trans (pflOwnEq.trans (congrArg PortfolioHeader.owner hPre).symm)⟩

/-- Compiled open-portfolio effects retain handler execution, committed endpoints,
explicit rule witnesses, and the portfolio identity established by handler classification. -/
inductive OpenPortfolioRuleDeltaWith : Bool → ChainAcct → ChainAcct → Prop where
  | stutter {allowMatcher : Bool} {before after : ChainAcct} (same : after = before) :
      OpenPortfolioRuleDeltaWith allowMatcher before after
  | lamportCreditOnly {allowMatcher : Bool} {before after : ChainAcct} (credit : LamportCreditOnly before after) :
      OpenPortfolioRuleDeltaWith allowMatcher before after
  | unsignedDeposit {allowMatcher : Bool} {before after : ChainAcct} (amount : UInt64)
      (credit : PositiveCollateralDelta before after amount) : OpenPortfolioRuleDeltaWith allowMatcher before after
  | refreshSettlement {allowMatcher : Bool} {before after : ChainAcct} {c : AccountDb} {metas : List TxAccMeta}
      {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
      {post : SvmState} (b : TxSlotBundle c metas signers ix pid 3)
      (victim : before = b.acct 2)
      (run : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post)
      (committed : (commitTx c metas signers post).accts (b.key 2) = some after)
      (rules : RefreshTxRulesBody c metas signers ix pid cpi post)
      (identity : PflIdentity before after) : OpenPortfolioRuleDeltaWith allowMatcher before after
  | liquidation {allowMatcher : Bool} {before after : ChainAcct} {c : AccountDb} {metas : List TxAccMeta}
      {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
      {post : SvmState} (b : TxSlotBundle c metas signers ix pid 7)
      (victim : before = b.acct 2)
      (run : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post)
      (committed : (commitTx c metas signers post).accts (b.key 2) = some after)
      (rules : LiqTxRulesBody c metas signers ix pid cpi post)
      (identity : PflIdentity before after) : OpenPortfolioRuleDeltaWith allowMatcher before after
  | windDownClear {allowMatcher : Bool} {before after : ChainAcct} {c : AccountDb} {metas : List TxAccMeta}
      {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
      {post : SvmState} (b : TxSlotBundle c metas signers ix pid 3)
      (victim : before = b.acct 2)
      (run : handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post)
      (committed : (commitTx c metas signers post).accts (b.key 2) = some after)
      (rules : ClearTxRulesBody c metas signers ix pid cpi post)
      (identity : PflIdentity before after) : OpenPortfolioRuleDeltaWith allowMatcher before after
  | resolvedClaim {allowMatcher : Bool} {before after : ChainAcct} {c : AccountDb} {metas : List TxAccMeta}
      {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
      {post : SvmState} (b : TxSlotBundle c metas signers ix pid 3)
      (victim : before = b.acct 2)
      (run : handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post)
      (committed : (commitTx c metas signers post).accts (b.key 2) = some after)
      (rules : ClaimTxRulesBody c metas signers ix pid cpi post)
      (identity : PflIdentity before after) : OpenPortfolioRuleDeltaWith allowMatcher before after
  | matcherFill {before after : ChainAcct} {c : AccountDb} {metas : List TxAccMeta}
      {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
      {post : SvmState} (b : TxSlotBundle c metas signers ix pid 6)
      (victim : before = b.acct 3)
      (run : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) = .ok () post)
      (committed : (commitTx c metas signers post).accts (b.key 3) = some after)
      (delegated : (pflOf before).matcherCtx ≠ Pubkey.zero)
      (rules : ConcreteMatcherFillRules b post)
      (identity : PflIdentity before after) : OpenPortfolioRuleDeltaWith true before after

abbrev OpenPortfolioRuleDelta := OpenPortfolioRuleDeltaWith true

/-- A nondelegated portfolio has no matcher-fill constructor. -/
theorem OpenPortfolioRuleDelta.withoutMatcher
    {before after : ChainAcct} (delta : OpenPortfolioRuleDelta before after)
    (disabled : (pflOf before).matcherCtx = Pubkey.zero) :
    OpenPortfolioRuleDeltaWith false before after := by
  cases delta with
  | stutter same => exact .stutter same
  | lamportCreditOnly credit => exact .lamportCreditOnly credit
  | unsignedDeposit amount credit => exact .unsignedDeposit amount credit
  | refreshSettlement b victim run committed rules identity =>
    exact .refreshSettlement b victim run committed rules identity
  | liquidation b victim run committed rules identity =>
    exact .liquidation b victim run committed rules identity
  | windDownClear b victim run committed rules identity =>
    exact .windDownClear b victim run committed rules identity
  | resolvedClaim b victim run committed rules identity =>
    exact .resolvedClaim b victim run committed rules identity
  | matcherFill _ _ _ _ delegated _ _ => exact (delegated disabled).elim

/-- Every rule fixes both owners and transports the open portfolio's live identity. -/
theorem openPortfolioRuleDelta_preserves_owner
    {allowMatcher : Bool} {before after : ChainAcct}
    (delta : OpenPortfolioRuleDeltaWith allowMatcher before after) :
    after.owner = before.owner ∧ (pflOf after).owner = (pflOf before).owner ∧
    ∀ {p d o k : Pubkey} {c post : AccountDb}, OpenPortfolioAt p d o c k →
      c.accts k = some before → post.accts k = some after → OpenPortfolioAt p d o post k := by
  have transport (identity : PflIdentity before after) :
      after.owner = before.owner ∧ (pflOf after).owner = (pflOf before).owner ∧
      ∀ {p d o k : Pubkey} {c post : AccountDb}, OpenPortfolioAt p d o c k →
        c.accts k = some before → post.accts k = some after → OpenPortfolioAt p d o post k := by
    refine ⟨identity.1, identity.2.2.2.2, ?_⟩
    intro p d o k c post portfolio lookup committed
    obtain ⟨a, old, live, dex, owner⟩ := portfolio
    cases Option.some.inj (old.symm.trans lookup)
    exact ⟨after, committed, ⟨identity.1.trans live.1, identity.2.1.trans live.2.1,
      identity.2.2.1.trans live.2.2⟩, identity.2.2.2.1.trans dex, identity.2.2.2.2.trans owner⟩
  have dataTransport (data : after.data = before.data ∧ after.owner = before.owner) :=
    transport ⟨data.2, congrArg ByteArray.size data.1,
      congrArg (fun bytes => (PortfolioHeader.readBytes bytes).magic) data.1,
      congrArg (fun bytes => (PortfolioHeader.readBytes bytes).dex) data.1,
      congrArg (fun bytes => (PortfolioHeader.readBytes bytes).owner) data.1⟩
  cases delta with
  | stutter same =>
    exact dataTransport ⟨congrArg ChainAcct.data same, congrArg ChainAcct.owner same⟩
  | lamportCreditOnly credit => exact dataTransport ⟨credit.1, credit.2.1⟩
  | unsignedDeposit amount credit =>
    exact transport ⟨credit.2.1, credit.2.2.1,
      by simpa only using congrArg PortfolioHeader.magic credit.2.2.2.1,
      by simpa only using congrArg PortfolioHeader.dex credit.2.2.2.1,
      by simpa only using congrArg PortfolioHeader.owner credit.2.2.2.1⟩
  | refreshSettlement _ _ _ _ _ identity => exact transport identity
  | liquidation _ _ _ _ _ identity => exact transport identity
  | windDownClear _ _ _ _ _ identity => exact transport identity
  | resolvedClaim _ _ _ _ _ identity => exact transport identity
  | matcherFill _ _ _ _ _ _ identity => exact transport identity

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerDelta."
end Percolator.Verify.AbstractOpenOwnerDelta
