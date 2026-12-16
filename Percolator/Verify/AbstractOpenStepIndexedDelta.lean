/-
  Percolator.Verify.AbstractOpenStepIndexedDelta — Step-indexed dispatch, owner-scoped step, and
  finite-history value-trace closure for Issue #132 on `AbstractOpenStepDelta`.
-/
import Percolator.Verify.AbstractOpenStepDelta
import Percolator.Verify.AbstractOpenStepOracleMatcher
import Percolator.Verify.AbstractOpenStepClearTx
import Percolator.Verify.AbstractOpenStepClaimTx
import LeanSVM.Verify.Hygiene
import Percolator.Verify.AbstractOpenOwnerHistory
namespace Percolator.Verify.AbstractOpenStepIndexedDelta
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreNoninterference
open Percolator.Verify.TypedCoreOwnerScopedNi Percolator.Verify.AbstractCoreExactRules
open Percolator.Verify.AbstractOpenOwnerBase Percolator.Verify.AbstractOpenOwnerHistory
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedLiqPhases
open Percolator.Verify.AbstractLiqMode1HeadlineA Percolator.Verify.AbstractOpenStepDefs
open Percolator.Verify.AbstractOpenStepMatcherLoop Percolator.Verify.AbstractOpenStepReadback
open Percolator.Verify.AbstractOpenStepRefreshClaim Percolator.Verify.AbstractOpenStepLiqTx
open Percolator.Verify.AbstractOpenStepDelta Percolator.Verify.AbstractOpenStepOracleMatcher
open Percolator.Verify.AbstractOpenStepClearTx Percolator.Verify.AbstractOpenStepClaimTx
section
attribute [local irreducible] MarkSettleEquityRule

private theorem liveOp_code_ne {a b : LiveOp} (hne : a ≠ b) : a.code ≠ b.code := by
  cases a
  all_goals cases b
  all_goals first | exact absurd rfl hne | decide

private theorem dispatch_op_byte {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler}
    {n : UInt64} {acc0 : AccountView} {ixSl : LeanSVM.ByteSlice} {pid : Ptr} {s1 : SvmState} {op : LiveOp}
    (bounds : AgaveTxBounds c metas signers ix)
    (hP : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi) = .ok (n, acc0, ixSl, pid) s1)
    (hIxLen : 1 ≤ ixSl.len.toNat)
    (hCode : (serializeTxWithCpi c metas signers ix progId cpi).readU8 ixSl.ptr = op.code) :
    1 ≤ ix.size ∧ byteArrayRead ix 0 = op.code := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId cpi bounds
  cases hv.parseIxOnly_valid.symm.trans hP
  have hB2 := bounds.2.2
  have hLenN : (UInt64.ofNat ix.size).toNat = ix.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h1 : 1 ≤ ix.size := hLenN ▸ hIxLen
  rw [serializeTxWithCpi_readU8] at hCode
  have hRead := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 (by omega)
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at hRead
  exact ⟨h1, hRead.symm.trans hCode⟩

theorem core_dispatch_step_indexed_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState} {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (lookup : c.accts pKey = some pre)
    (absent : ownerKey ∉ signers) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId cpi) (token : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (exec : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after : ChainAcct, (commitTx c metas signers post).accts pKey = some after ∧
      CoreStepDelta w c (commitTx c metas signers post) metas signers ix cpi pKey pre after ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) pKey ∧
      (PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after) := by
  obtain ⟨_, _, _, hOpen'⟩ := open_core_dispatch_delta hOpen lookup absent bounds policy token exec
  obtain ⟨op, _, _, _, _, _, hP, hIxLen, hOpCode, run⟩ := dispatch_ok_exists_op exec
  obtain ⟨hLen1, hCodeEq⟩ := dispatch_op_byte bounds hP hIxLen hOpCode
  have mkUnc {after : ChainAcct} (hOr : op ≠ .updateOracle) (hTr : op ≠ .trade)
      (hOwn : after.owner = pre.owner) (hData : after.data = pre.data) :
      CoreStepDelta w c (commitTx c metas signers post) metas signers ix cpi pKey pre after :=
    .dataUnchanged hLen1 (hCodeEq ▸ liveOp_code_ne hOr) (hCodeEq ▸ liveOp_code_ne hTr)
      ⟨op, hOr, hTr, hCodeEq⟩ hOwn hData
  by_cases hOr : op = .updateOracle
  · subst hOr
    obtain ⟨b, mPre, mPost, hMPre, hMPost, hRule⟩ := updateOracle_real_market_rule (w := w) bounds run
    obtain ⟨after, hLk, hOwn, hData⟩ := updateOracle_open_data_unchanged hOpen lookup bounds run
    exact ⟨after, hLk, .oracleUpdate hLen1 hCodeEq hOwn hData b mPre mPost hMPre hMPost hRule,
      hOpen', clean_of_data_eq hData⟩
  · by_cases simple : op ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
        .resolveMarket, .closeAccount, .setPortfolioMatcher, .depositCollateral, .withdrawCollateral,
        .depositInsurance, .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer]
    · have hNotTrade : op ≠ .trade := fun h => by
        subst h
        simp at simple
      obtain ⟨after, hLk, hD⟩ := open_simple_and_vault_step_delta simple hOpen lookup absent bounds policy token run
      cases hD with
      | dataUnchanged hOwn hData => exact ⟨after, hLk, mkUnc hOr hNotTrade hOwn hData, hOpen', clean_of_data_eq hData⟩
      | unsignedDeposit hDep hCr =>
        subst hDep
        refine ⟨after, hLk, .unsignedDeposit hLen1 hCodeEq hCr, hOpen', fun hc => ⟨fun j ha => ?_, fun j ha hr => ?_⟩⟩
        · rw [hCr.2.2.2.2.2 j] at ha ⊢
          exact hc.1 j ha
        · rw [hCr.2.2.2.2.2 j] at ha hr ⊢
          exact hc.2 j ha hr
    · cases op
      case trade =>
        exact ⟨pre, handleTrade_unsigned_stutter hOpen lookup absent bounds run,
          .unsignedTrade hLen1 hCodeEq rfl rfl, hOpen', id⟩
      case liquidate =>
        obtain ⟨after, hLk, hCase⟩ := handleLiquidate_step_equity hOpen lookup absent bounds policy run
        rcases hCase with ⟨hOwn, hData⟩ | ⟨hM7, slotIdx, curSlot, sf, fee, sIn, sSettle, hi, hTgt, hClock, hFind,
            hSettle, hMode, hSfLe, hRawLe, hBaseLe, hEqP, hEqL, hTrig, hFee, hPostP, hPostL, hM1, hCl⟩
        · exact ⟨after, hLk, mkUnc (by decide) (by decide) hOwn hData, hOpen', clean_of_data_eq hData⟩
        · exact ⟨after, hLk, .liquidation hLen1 hCodeEq hM7 slotIdx curSlot sf fee sIn sSettle hi hTgt hClock hFind
            hSettle hMode hSfLe hRawLe hBaseLe hEqP hEqL hTrig hFee hPostP hPostL hM1, hOpen', hCl⟩
      case refreshLeg =>
        obtain ⟨after, hLk, hCase⟩ := handleRefreshLeg_step_equity hOpen lookup bounds run
        rcases hCase with rfl | ⟨hM3, i, hi, hTgt, hRule, hCl⟩
        · exact ⟨after, hLk, mkUnc (by decide) (by decide) rfl rfl, hOpen', id⟩
        · exact ⟨after, hLk, .refreshSettlement hLen1 hCodeEq hM3 i hi hTgt hRule, hOpen', hCl⟩
      case clearDeadLeg =>
        obtain ⟨after, hLk, hCase⟩ := handleClearDeadLeg_step_equity hOpen lookup bounds run
        rcases hCase with rfl | ⟨hM3, i, hi, sf, hTgt, hSfLe, hGate, hEqP, hEqL, hCl⟩
        · exact ⟨after, hLk, mkUnc (by decide) (by decide) rfl rfl, hOpen', id⟩
        · exact ⟨after, hLk, .windDownClear hLen1 hCodeEq hM3 i hi sf hTgt hSfLe hGate hEqP hEqL, hOpen', hCl⟩
      case claimResolved =>
        obtain ⟨after, hLk, hCase⟩ := handleClaimResolved_step_equity hOpen lookup bounds run
        rcases hCase with rfl | ⟨hM3, i, hi, hTgt, hRes, hEqP, hEqL, hCl⟩
        · exact ⟨after, hLk, mkUnc (by decide) (by decide) rfl rfl, hOpen', id⟩
        · exact ⟨after, hLk, .resolvedClaim hLen1 hCodeEq hM3 i hi hTgt hRes hEqP hEqL, hOpen', hCl⟩
      case tradeWithMatcher =>
        obtain ⟨after, hLk, hCase⟩ := handleTradeWithMatcher_step_equity hOpen lookup absent bounds policy run
        rcases hCase with rfl | ⟨hM7, hk1, hk8, hkM, hTgt, hDeleg, hBasket⟩
        · exact ⟨after, hLk, mkUnc (by decide) (by decide) rfl rfl, hOpen', id⟩
        · exact ⟨after, hLk, .matcherFill hLen1 hCodeEq hM7 hk1 hk8 hkM hTgt hDeleg post exec rfl
            (fun hc => (hBasket hc).1), hOpen', fun hc => (hBasket hc).2⟩
      all_goals exact (simple (by simp)).elim

private theorem execution_step_indexed_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (lookup : c.accts pKey = some pre)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId cpi)
    (token : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (scope : CoreTxDisjointFromPortfolio pKey metas signers ownerKey) :
    ∃ after : ChainAcct,
      (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix cpi).accts pKey = some after ∧
      CoreStepDelta w c (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix cpi)
        metas signers ix cpi pKey pre after ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey
        (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix cpi) pKey ∧
      (PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after) := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) with
  | err e s' => exact ⟨pre, lookup, .txReverted ⟨e, s', run⟩ rfl rfl, hOpen, id⟩
  | ok u post =>
    cases u
    rcases scope with absent | readonly
    · exact core_dispatch_step_indexed_delta hOpen lookup absent bounds policy token run
    · have committed : (commitTx c metas signers post).accts pKey = some pre := by
        have hRo := openPortfolio_readonly_delta readonly lookup
          (pid := w.progId) (sg := signers) (ix := ix) (cpi := cpi)
        unfold executeChainTxnWithCpi at hRo
        simp only [run] at hRo
        obtain ⟨_, hLk, rfl⟩ := hRo
        exact hLk
      obtain ⟨op, _, _, _, _, _, hP, hIxLen, hOpCode, hOpRun⟩ := dispatch_ok_exists_op run
      obtain ⟨hLen1, hCodeEq⟩ := dispatch_op_byte bounds hP hIxLen hOpCode
      have hOpen' := hOpen.of_lookup_eq (committed.trans lookup.symm)
      by_cases hOr : op = .updateOracle
      · subst hOr
        obtain ⟨b, mPre, mPost, hMPre, hMPost, hRule⟩ := updateOracle_real_market_rule (w := w) bounds hOpRun
        exact ⟨pre, committed, .oracleUpdate hLen1 hCodeEq rfl rfl b mPre mPost hMPre hMPost hRule, hOpen', id⟩
      · by_cases hTr : op = .trade
        · subst hTr
          exact ⟨pre, committed, .unsignedTrade hLen1 hCodeEq rfl rfl, hOpen', id⟩
        · exact ⟨pre, committed, .dataUnchanged hLen1 (hCodeEq ▸ liveOp_code_ne hOr)
            (hCodeEq ▸ liveOp_code_ne hTr) ⟨op, hOr, hTr, hCodeEq⟩ rfl rfl, hOpen', id⟩

theorem owner_scoped_step_indexed_delta
    {w : TypedWorld} {ownerKey pKey : Pubkey} {c c' : AccountDb} {sg : List Pubkey} {pre : ChainAcct}
    (step : OwnerScopedStep w ownerKey pKey c c' sg)
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (lookup : c.accts pKey = some pre) :
    ∃ after : ChainAcct, c'.accts pKey = some after ∧ OwnerScopedStepDelta step pre after ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey c' pKey ∧
      (PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after) := by
  cases step with
  | tick _ accounts => exact ⟨pre, accounts ▸ lookup, rfl, hOpen.of_lookup_eq (congrFun accounts _), id⟩
  | externalTx _ ne ext =>
    have ⟨_, old, live, _⟩ := hOpen
    cases Option.some.inj (old.symm.trans lookup)
    obtain ⟨after, committed, credit, _⟩ := openPortfolio_externalTx_delta ne ext lookup live.1
    exact ⟨after, committed, credit, OpenPortfolioAt.of_external hOpen ne ext, clean_of_data_eq credit.1⟩
  | targetTx metas sg ix bounds _ eq scope =>
    subst eq
    exact execution_step_indexed_delta hOpen lookup bounds (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _) scope
  | inboundCpi metas sg ix bounds _ eq scope =>
    subst eq
    exact execution_step_indexed_delta hOpen lookup bounds (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _) scope
  | matcherTx metas sg ix cpi policy token _ bounds _ eq scope =>
    subst eq
    exact execution_step_indexed_delta hOpen lookup bounds policy token scope

theorem owner_scoped_history_step_indexed_deltas
    {w : TypedWorld} {ownerKey pKey : Pubkey} {c0 cN : AccountDb} {pre : ChainAcct}
    (history : OwnerScopedHistory w ownerKey pKey c0 cN)
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c0 pKey) (lookup : c0.accts pKey = some pre) :
    ∃ after : ChainAcct, cN.accts pKey = some after ∧ OwnerScopedValueTrace w ownerKey pKey history pre after ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey cN pKey ∧
      (PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after) := by
  induction history with
  | refl => exact ⟨pre, lookup, .refl _ _, hOpen, id⟩
  | step hist st ih =>
    obtain ⟨_, hLk1, hTrace, hOpen1, hCl1⟩ := ih
    obtain ⟨after, hLk2, hDelta, hOpen2, hCl2⟩ := owner_scoped_step_indexed_delta st hOpen1 hLk1
    exact ⟨after, hLk2, .step hTrace hLk1 hLk2 hDelta, hOpen2, fun hc => hCl2 (hCl1 hc)⟩
end

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepIndexedDelta."
end Percolator.Verify.AbstractOpenStepIndexedDelta
