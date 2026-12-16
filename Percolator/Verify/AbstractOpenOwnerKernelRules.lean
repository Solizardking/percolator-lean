/-
  Percolator.Verify.AbstractOpenOwnerKernelRules — Liquidation fee/trigger,
  settlement/probe/claim/oracle kernel rules, close destination credits, and leg-release rules.
-/
import Percolator.Verify.AbstractOpenOwnerBase
import Percolator.Verify.AbstractCoreLiveOps
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerKernelRules

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open AbstractCoreExactRules AbstractVaultSpecs AbstractOpenOwnerBase

/-- The exact fee formula always respects the available capital-plus-lock bound. -/
theorem liquidation_exact_fee_bounded (closeEff mark feeBps available : Nat) :
    liqFeeExact closeEff mark feeBps available ≤ available :=
  Nat.min_le_right _ _

/-- The exact compiled liquidation trigger, including its shortfall alternative.
Replacing this disjunction by only `equity < MM` would drop a compiled branch. -/
def LiquidationTrigger (capital : UInt64) (leg : Leg) (shortfall : UInt64) : Prop :=
  0 < shortfall.toNat ∨
    capital.toNat + leg.lockedMm.toNat + leg.posPnl.toNat < leg.cachedMm.toNat

/-- Extract the trigger, exact fee, and its availability bound from the compiled liquidation.
The call states and fee transfer are those in `LiqHead` and `LiqExtras`. -/
theorem liquidation_trigger_fee_and_bound
    {input : Ptr} {s post : SvmState} (room : StackRoom s 2048)
    (frames : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid) s →
      AbstractLiqMode1Base.checkDMP dex mkt victim pid s = .ok () s →
      PFrame dex.dataPtr mkt.dataPtr victim.dataPtr)
    (run : handleLiquidate input s = .ok () post) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB idx slot mid sf freshCtx : UInt64)
      (sIn sSettle sD4 sFresh : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg ix pid mode side n rawB idx
        slot mid sf freshCtx sIn sSettle sD4 sFresh ∧
      LiqExtras dex mkt victim liqTok mint vault tokProg pid mode side n reqQty rawB idx slot mid
        sf freshCtx sSettle sFresh post ∧
      LiquidationTrigger (PortfolioHeader.read sSettle victim.dataPtr).capital
        (Leg.read sSettle (legPtrAt victim.dataPtr idx)) sf ∧
      (∀ closeEff : Nat, liqFeeExact
        closeEff (Market.read sFresh mkt.dataPtr).markPrice.toNat
        (Market.read sFresh mkt.dataPtr).liqFeeBps.toNat
        ((PortfolioHeader.read sSettle victim.dataPtr).capital.toNat +
          (Leg.read sSettle (legPtrAt victim.dataPtr idx)).lockedMm.toNat) ≤
        (PortfolioHeader.read sSettle victim.dataPtr).capital.toNat +
          (Leg.read sSettle (legPtrAt victim.dataPtr idx)).lockedMm.toNat) := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid, mode, side, n, reqQty,
    rawB, idx, slot, mid, sf, freshCtx, sIn, sSettle, sD4, sFresh, head, extras, _⟩ :=
    handleLiquidate_trigger_and_exact_fee room frames run
  exact ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid, mode, side, n, reqQty,
    rawB, idx, slot, mid, sf, freshCtx, sIn, sSettle, sD4, sFresh, head, extras,
    extras.1, fun _ => liquidation_exact_fee_bounded _ _ _ _⟩

/-- Settlement preserves every sibling leg even when the portfolio has eight open legs.
Bankruptcy permission is explicit, and the bookkeeping conclusion is the existing kernel spec. -/
theorem settlement_rule_and_sibling_frame
    {d m p idx : Ptr} (frame : PFrame d m p) (index : idx.toNat < 8)
    (slot : UInt64) (bankrupt : Bool) {s post : SvmState} {shortfall : UInt64}
    (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m p idx slot bankrupt s = .ok shortfall post) :
    MainConcl d m p (legPtrAt p idx) s post
      (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) shortfall ∧
    (shortfall ≠ 0 → bankrupt = true) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ idx →
      Leg.read post (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨loss, winner⟩ :=
    TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p idx bankrupt
  have core := settleAndRefreshLeg_core frame index slot bankrupt s post shortfall
    rfl rfl rfl rfl room loss winner run
  have spec := settleAndRefreshLeg_spec frame index slot bankrupt s post shortfall
    rfl rfl rfl rfl room loss winner run
  exact ⟨core.1, core.2, spec.2.2⟩

/-- Permissionless refreshes which disallow bankruptcy cannot return a positive shortfall. -/
theorem settlement_without_bankruptcy_has_zero_shortfall
    {d m p idx : Ptr} (frame : PFrame d m p) (index : idx.toNat < 8)
    (slot : UInt64) {s post : SvmState} {shortfall : UInt64} (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m p idx slot false s = .ok shortfall post) : shortfall = 0 := by
  have permission := (settlement_rule_and_sibling_frame frame index slot false room run).2.1
  by_cases zero : shortfall = 0
  · exact zero
  · exact Bool.noConfusion (permission zero)

/-- Exact writes of the `optFlag = 2` refresh tail. This branch does not call settlement.
The portfolio header is unchanged, and only the selected leg's two probe fields change. -/
theorem refresh_probe_exact_tail
    {d m p idx : Ptr} {slot : UInt64} {s marked post : SvmState}
    (frame : PFrame d m p) (index : idx.toNat < 8)
    (mark : Leg.set_bankruptMark (legPtrAt p idx) 1 s = .ok () marked)
    (stamp : Leg.set_lastRefreshSlot (legPtrAt p idx) slot marked = .ok () post) :
    PortfolioHeader.read post p = PortfolioHeader.read s p ∧
    Leg.read post (legPtrAt p idx) =
      {Leg.read s (legPtrAt p idx) with bankruptMark := 1, lastRefreshSlot := slot} ∧
    ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
      Leg.read post (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  have f := frame.leg index
  obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl mark
  obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl stamp
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p idx) _ _ _ _)
  have c1 := c.wL f (by decide) (by decide) (c.rl ▸ r1) w1
  have c2 := c1.wL f (by decide) (by decide) (c1.rl ▸ r2) w2
  refine ⟨c2.rh, ?_, ?_⟩
  · rw [r2, r1]
  · intro j hj ne
    exact Ctx.other_leg frame index hj (Ne.symm ne) c2

/-- The exact pro-rata resolved-claim payout, including the compiled zero-denominator branch. -/
def resolvedClaimPayout (positivePnl numerator denominator : UInt64) : Nat :=
  if denominator = 0 ∨ positivePnl = 0 then 0
  else positivePnl.toNat * numerator.toNat / denominator.toNat

/-- The payout expression used inside `handleClaimResolved` computes the floor pro-rata amount. -/
theorem resolved_claim_payout_exact
    {positivePnl numerator denominator pay : UInt64} {s post : SvmState}
    (room : 8 ≤ s.stackSp.toNat)
    (run : (if denominator == 0 || positivePnl == 0 then pure 0
      else LeanSVM.Math.mulDiv64 positivePnl numerator denominator) s = .ok pay post) :
    pay.toNat = resolvedClaimPayout positivePnl numerator denominator := by
  by_cases zero : denominator = 0 ∨ positivePnl = 0
  · have guard : (denominator == 0 || positivePnl == 0) = true := by simpa using zero
    simp only [guard, ↓reduceIte] at run
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp run
    simp only [resolvedClaimPayout, zero, ↓reduceIte, UInt64.toNat_zero]
  · have guard : (denominator == 0 || positivePnl == 0) = false := by simpa using zero
    simp only [guard, Bool.false_eq_true, ↓reduceIte] at run
    simpa only [resolvedClaimPayout, zero, ↓reduceIte] using
      (MathAuto.mulDiv64_lift room run).2.1

/-- Oracle-side funding updates are specified separately from portfolio settlement. -/
theorem oracle_funding_and_snap_rule
    {input : Ptr} {s post : SvmState}
    (room : StackRoom s 400) (nonzero : s.stackSp - 40 ≠ 0)
    (run : Core.SimpleOps.handleUpdateOracle input s = .ok () post) :
    ∃ (market authority : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      TypedAccounts.Lifecycle.UpdateOracleAccs.unpack input s = .ok (market, authority, ix, pid) s ∧
      (SpanValid market.dataPtr Market.size → SpanValid ix.ptr ix.len →
        OracleRules s ix (Market.read s market.dataPtr) (Market.read post market.dataPtr)) :=
  handleUpdateOracle_funding_and_snap input s post room.1 room.2 nonzero run

/-- A positive source balance makes a closeAccount destination fail whole-account stutter. -/
theorem closeAccount_destination_credit_not_stutter
    {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleCloseAccount ACC_MEM_LO
      (serializeTx c metas sg ix pid) = .ok () post) :
    ∃ b : Core.SimpleOps.CloseAccountAccs.Bundle c metas sg ix pid,
      b.authorityKey ∈ sg ∧ b.accKey ≠ b.destKey ∧
      ∀ before : ChainAcct, c.accts b.destKey = some before →
        0 < (c.acctOrEmpty b.accKey).lamports.toNat →
        (commitTx c metas sg post).accts b.destKey ≠ c.accts b.destKey := by
  obtain ⟨b, signed, distinct, ⟨src, dst, _, dest, _, credit⟩, _⟩ :=
    AbstractSimpleSpecs.handleCloseAccount_spec bounds run
  refine ⟨b, signed, distinct, ?_⟩
  intro before lookup positive equal
  have same : dst = before := Option.some.inj (dest.symm.trans (equal.trans lookup))
  have old : c.acctOrEmpty b.destKey = before := by simp only [Chain.acctOrEmpty, lookup]
  rw [same, old] at credit
  omega

/-- The compiled closure's destination gets an exact non-wrapping lamport credit. -/
theorem closeAccount_destination_lamportCreditOnly
    {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleCloseAccount ACC_MEM_LO
      (serializeTx c metas sg ix pid) = .ok () post) :
    ∃ b : Core.SimpleOps.CloseAccountAccs.Bundle c metas sg ix pid,
      b.authorityKey ∈ sg ∧ b.accKey ≠ b.destKey ∧
      ∀ before : ChainAcct, c.accts b.destKey = some before → ∃ after : ChainAcct,
        (commitTx c metas sg post).accts b.destKey = some after ∧
        LamportCreditOnly before after ∧
        after.lamports.toNat = (c.acctOrEmpty b.accKey).lamports.toNat + before.lamports.toNat := by
  obtain ⟨b, signed, distinct, _, wi, wj, _, size, sizes, len, fits, tail⟩ :=
    AbstractSimpleSpecs.closeAccount_effect bounds run
  obtain ⟨⟨_, dest, _, committed, _, amount⟩, mid, memory, lamports, _⟩ :=
    AbstractSimpleSpecs.closeTail b.tx b.acc_nonDup b.dest_canon_nonDup
      (fun eq => distinct ((congrArg b.tx.key eq).trans b.dest_canon_key)) wi wj len fits
      (sizes.elim (fun eq => eq ▸ by decide) (fun eq => eq ▸ by decide)) b.dest_canon_key tail
  have avoidData : AgaveAuto.SlotsAvoid c metas sg (· ≠ b.destKey) (b.tx.inDirtyDataSlots [0]) := by
    apply AgaveAuto.SlotsAvoid.of_dirtyDataSlots
    intro j member
    have eq : j = 0 := Fin.ext (List.mem_singleton.mp member)
    exact eq ▸ distinct
  have avoid := avoidData.union
    ((TypedSimpleWire.lamports_avoid b.tx b.dest_canon_nonDup).union
      (TypedSimpleWire.lamports_avoid b.tx b.acc_nonDup))
  have frame := AgaveAuto.accountFrame_of_avoid bounds rfl (memory.trans lamports) avoid
  refine ⟨b, signed, distinct, ?_⟩
  intro before lookup
  obtain ⟨after, committed', owner, data, _⟩ := frame.present b.destKey before (by simp) lookup
  have same : after = dest := Option.some.inj (committed'.symm.trans committed)
  have old : c.acctOrEmpty b.destKey = before := by simp only [Chain.acctOrEmpty, lookup]
  change dest.lamports.toNat =
    (c.acctOrEmpty b.accKey).lamports.toNat + (c.acctOrEmpty b.destKey).lamports.toNat at amount
  rw [← same, old] at amount
  exact ⟨after, committed', ⟨data, owner, UInt64.le_iff_toNat_le.mpr (by omega)⟩, amount⟩

/-- Closing a portfolio itself requires its owner's signature. -/
theorem closePortfolio_nonowner_impossible
    {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid key owner : Pubkey} {before : ChainAcct} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (lookup : c.accts key = some before)
    (portfolio : IsPflAcct pid before) (owned : (pflOf before).owner = owner) (absent : owner ∉ sg)
    (run : Core.SimpleOps.handleCloseAccount ACC_MEM_LO
      (serializeTx c metas sg ix pid) = .ok () post) :
    ∃ b : Core.SimpleOps.CloseAccountAccs.Bundle c metas sg ix pid,
      b.authorityKey ∈ sg ∧ b.accKey ≠ key := by
  obtain ⟨b, signed, _, _, kind⟩ := AbstractSimpleSpecs.handleCloseAccount_spec bounds run
  refine ⟨b, signed, ?_⟩
  intro equal
  have old : c.acctOrEmpty b.accKey = before := by simp only [equal, Chain.acctOrEmpty, lookup]
  rw [old] at kind
  rcases kind with pfl | market
  · exact absent ((owned.symm.trans pfl.2) ▸ signed)
  · exact (by decide : MAGIC_PORTFOLIO ≠ MAGIC_MARKET) (portfolio.2.2.symm.trans market.1)

/-- Successful withdrawal cannot select the victim as its withdrawing portfolio when owner did not sign. -/
theorem withdrawCollateral_nonowner_impossible
    {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid key owner : Pubkey} {before : ChainAcct} {post : SvmState} {cpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid cpi)
    (ne2022 : pid ≠ splToken2022ProgId) (lookup : c.accts key = some before)
    (owned : (pflOf before).owner = owner) (absent : owner ∉ sg)
    (run : Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid cpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas sg ix pid 7, b.key 2 ∈ sg ∧ b.key 1 ≠ key := by
  obtain ⟨b, auth, _, _, _, _, pre, _, _, _, own, _⟩ :=
    handleWithdrawCollateral_complete bounds policy ne2022 run
  refine ⟨b, auth.signer, ?_⟩
  intro equal
  have old : b.acct 1 = before := by simp only [TxSlotBundle.acct, equal, Chain.acctOrEmpty, lookup]
  exact absent ((owned.symm.trans (old ▸ (congrArg PortfolioHeader.owner pre.stRead).trans own)) ▸ auth.signer)

/-- A zero-PnL, side-flat leg can still be active and cleared by `freeLegIfEmpty`. -/
theorem empty_active_leg_release_changes_leg
    {d m p idx : Ptr} {s post : SvmState} (frame : PFrame d m p) (index : idx.toNat < 8)
    (empty : releasable (Leg.read s (legPtrAt p idx)))
    (run : freeLegIfEmpty p idx s = .ok () post) :
    PortfolioHeader.read post p = PortfolioHeader.read s p ∧
    Leg.read post (legPtrAt p idx) ≠ Leg.read s (legPtrAt p idx) := by
  obtain ⟨_, cleared, _, _, header, _⟩ := freeLegIfEmpty_spec frame idx index s post run
  refine ⟨header, ?_⟩
  intro equal
  exact empty.1 (congrArg Leg.active ((cleared empty).symm.trans equal)).symm

/-- An inactive slot makes `freeLegIfEmpty` an exact state stutter. -/
theorem inactive_leg_release_stutter
    {p idx : Ptr} {s post : SvmState} (valid : SpanValid (legPtrAt p idx) Leg.size)
    (inactive : (Leg.read s (legPtrAt p idx)).active = 0)
    (run : freeLegIfEmpty p idx s = .ok () post) : post = s :=
  (release_effect valid run).keep fun eligible => eligible.1 inactive

/-- A portfolio whose eight slots are inactive has no permissionlessly selectable market leg. -/
theorem inactive_findLegLoop_no_target
    {p mid result : UInt64} {s post : SvmState}
    (inactive : ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0)
    (run : findLegLoop p mid 0 s = .ok result post) :
    post = s ∧ result = MAX_LEGS := by
  obtain ⟨same, first⟩ := findLegLoop_spec p mid 0 result s post run
  refine ⟨same, ?_⟩
  rcases first with ⟨index, _, matched, _⟩ | ⟨last, _⟩
  · exact (matched.1 (inactive result index)).elim
  · exact last

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerKernelRules."
end Percolator.Verify.AbstractOpenOwnerKernelRules
