import Percolator.Verify.AbstractOpenOwnerSimpleVault
import Percolator.Verify.AbstractOpenOwnerSettle
import Percolator.Verify.AbstractOpenOwnerTrade
import Percolator.Verify.AbstractOpenOwnerLiq
import Percolator.Verify.AbstractOpenOwnerMatcherPrefix

/-!
Non-LP-matcher Core dispatch classification (`OpenPortfolioRuleDeltaWith false`), fixing Astra 6.3
P1-2 (Issue #150): when `ownerKey ∉ signers` and `hNoLpMatcherFill` excludes LP-slot Op 23 fills,
`Core.dispatch` NEVER invokes the `.matcherFill` constructor!
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpCoreNoMatcher

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.AbstractOpenOwnerBase Percolator.Verify.AbstractOpenOwnerDelta
open Percolator.Verify.AbstractOpenOwnerLiq Percolator.Verify.AbstractOpenOwnerMatcherPrefix
open Percolator.Verify.AbstractOpenOwnerSettle Percolator.Verify.AbstractOpenOwnerSimpleVault
open Percolator.Verify.AbstractOpenOwnerTrade

/-- Under `hNoLpMatcherFill`, any non-owner `Core.dispatch` produces `OpenPortfolioRuleDeltaWith false`
(syntactically excluding `.matcherFill`!). -/
theorem open_core_dispatch_noLpMatcherFill_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (portfolio : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (absent : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId cpi)
    (token : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (hNoLpFill : byteArrayRead ix 0 = IxOp.tradeWithMatcher →
      (metas[3]?).map TxAccMeta.key ≠ some pKey)
    (exec : Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDeltaWith false pre after ∧
      OpenPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers post) pKey := by
  obtain ⟨op, _, _, slice, _, _, parse, len, code, run⟩ := dispatch_ok_exists_op exec
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix w.progId cpi bounds
  have sliceEq : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8,
      UInt64.ofNat ix.size⟩ :=
    congrArg (fun t => t.2.2.1) (SvmStep.ok.inj (parse.symm.trans valid.parseIxOnly_valid)).1
  subst slice
  have positive : 0 < ix.size := Nat.lt_of_lt_of_le len (Nat.mod_le ..)
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix w.progId bounds 0 positive
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read
  have opcode := read.symm.trans code
  have classified : ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDeltaWith false pre after := by
    by_cases simple : op ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
        .resolveMarket, .closeAccount, .setPortfolioMatcher, .depositCollateral, .withdrawCollateral,
        .depositInsurance, .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer]
    · obtain ⟨before, after, old, committed, delta⟩ :=
        open_simple_and_vault_delta (allowMatcher := false) simple portfolio absent bounds policy token run
      cases Option.some.inj (old.symm.trans lookup)
      exact ⟨after, committed, delta⟩
    · by_cases settlement : op ∈ [.refreshLeg, .clearDeadLeg, .claimResolved]
      · exact open_refresh_clear_claim_delta (allowMatcher := false) portfolio lookup settlement
          bounds opcode exec
      · have trade : op = .trade ∨ op = .liquidate ∨ op = .tradeWithMatcher := by
          cases op
          all_goals simp_all
        rcases trade with rfl | rfl | rfl
        · exact open_trade_delta (allowMatcher := false) portfolio lookup absent bounds run
        · exact open_liquidate_delta (allowMatcher := false) portfolio lookup absent bounds policy
            token run
        · have hNe3 : ∀ b : TxSlotBundle c metas signers ix w.progId 6, pKey ≠ b.key 3 := by
            intro b hEq
            have h3Lt : 3 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
            have hGet : (metas[3]?).map TxAccMeta.key = some pKey := by
              rw [List.getElem?_eq_getElem h3Lt]
              exact congrArg some hEq.symm
            exact hNoLpFill opcode hGet
          exact open_matcher_other_delta (allowMatcher := false) portfolio lookup absent bounds
            policy hNe3 run
  obtain ⟨after, committed, delta⟩ := classified
  exact ⟨after, committed, delta,
    (openPortfolioRuleDelta_preserves_owner delta).2.2 portfolio lookup committed⟩

#print axioms open_core_dispatch_noLpMatcherFill_delta

end Percolator.Verify.AbstractVaultLpCoreNoMatcher

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpCoreNoMatcher."
