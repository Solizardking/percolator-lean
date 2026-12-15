import Percolator.Verify.TypedVaultLpStepProof2
import Percolator.Verify.TypedVaultLpCoreNoMatcher
import Percolator.Verify.AbstractOpenOwnerMatcherStep

/-!
Per-step proofs for `coreOracleAmmFill` (pinned to `cfg.allowedMatcherProg` and chain clock
`(c.slot, c.unixTimestamp)`) and tightened `coreDispatchNonOwner` (`OpenPortfolioRuleDeltaWith false`)
(Issues #131, #150, Astra 6.3 P1-2 & P1-3).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpStepProof3

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.AbstractOpenOwnerBase Percolator.Verify.AbstractOpenOwnerDelta
open Percolator.Verify.AbstractOpenOwnerMatcherStep
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedWithdrawQueueNiAgave
open Percolator.Verify.TypedVaultLpCoreNoMatcher
open Percolator.Verify.TypedVaultLpOracleAmmBound Percolator.Verify.TypedVaultLpOracleAmmHandler
open Percolator.Verify.TypedVaultLpOracleAmmWriteback
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultLpStepProof

/-- Linked `coreOracleAmmFill` step proof pinned to `cfg.allowedMatcherProg`, the Vault account's
immutable `allowedMatcherProg`, and chain clock `(c.slot, c.unixTimestamp)`. -/
theorem step_coreOracleAmmFill_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c : AccountDb} {prePfl preRec : ChainAcct}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (absent : cfg.vaultAuthPda ∉ signers) (bounds : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix cfg.w.progId 6) (target : cfg.lpPflKey = b.key 3)
    (hMatcherProg : b.key 4 = cfg.allowedMatcherProg)
    (hVaultMatcher : ∀ va, c.accts cfg.vaultKey = some va →
      byteArrayReadPubkey va.data PvOff.allowedMatcherProg.toNat = cfg.allowedMatcherProg)
    (hLen5Max : ((mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).acct 5).data.size ≤
      MAX_ACCOUNT_DATA_LEN.toNat)
    (coreRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix cfg.w.progId
        (oracleAmmCpiHandler cfg.allowedMatcherProg c.slot c.unixTimestamp)) = .ok () post)
    (hVaultRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.vaultKey)
    (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ otherRecKey)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) :
    let c' := commitTx c metas signers post
    (∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey ∧
      VaultLpPortfolioDelta cfg .marketOrTakeover c c' prePfl postPfl) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    (∃ postRec, c'.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) := by
  have policy := oracleAmmCpiHandler_satisfies_cpiPolicyAgave
    cfg.w.progId cfg.allowedMatcherProg c.slot c.unixTimestamp cfg.hMatcherNeSpl cfg.hMatcherNeSys
  obtain ⟨postPfl, hP', hDelta⟩ := open_tradeWithMatcher_delta hOpen hPflLk absent bounds policy coreRun
  have hOpen' := (openPortfolioRuleDelta_preserves_owner hDelta).2.2 hOpen hPflLk hP'
  have hAmmNeSpl : b.key 4 ≠ splTokenProgId := hMatcherProg ▸ cfg.hMatcherNeSpl
  have hAmmNeSys : b.key 4 ≠ systemProgId := hMatcherProg ▸ cfg.hMatcherNeSys
  have hRunB : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix cfg.w.progId
        (oracleAmmCpiHandler (b.key 4) c.slot c.unixTimestamp)) = .ok () post :=
    hMatcherProg.symm ▸ coreRun
  obtain ⟨hEnabled, hBandRules, f, sM, sC, settlePre, cs0, tQuote, ctxAcc, reqSeq, maxQty,
    hFront, hSys, hMarshal, hAmmRun, hBack, hLoop, hAmmBound, hkIx, hKLo, hKHi, hC16, hC24,
    hPtrEq, hCtxKey, hWrite32, hMagC, hStatC, hSeqC, hPxEq, hQtyEq, hQtyLe, hLim0, hLimAll⟩ :=
    composed_oracleAmm_core_lp_fill_rules hOpen hPflLk absent bounds b target hAmmNeSpl hAmmNeSys
      hLen5Max hRunB
  have hCanonK4 : (mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).key 4 = cfg.allowedMatcherProg :=
    hMatcherProg
  rw [hMatcherProg] at hFront
  rw [hCanonK4] at hMarshal
  obtain ⟨⟨va, hva, _, _, _⟩, _⟩ := id hLive
  have hV' := (receipt_readOnly_frame c metas signers post hVaultRO).trans hva
  obtain ⟨hLive', hTot⟩ := hLive.of_owner_data_eq hva hV' rfl rfl
  have hR' := (receipt_readOnly_frame c metas signers post hRecRO).trans hRecLk
  exact ⟨⟨postPfl, hP', hOpen', .oracleAmmFill hDelta hEnabled
      (.mk metas signers ix post (mkCanonBundle (progId := cfg.w.progId) bounds b.hLen)
        hCanonK4 hVaultMatcher coreRun rfl f sM sC settlePre cs0 tQuote ctxAcc reqSeq maxQty
        hFront hSys hMarshal hAmmRun hBack hLoop hAmmBound hkIx hKLo hKHi hC16 hC24 hPtrEq hCtxKey
        hWrite32 hMagC hStatC hSeqC hPxEq hQtyEq hQtyLe hLim0 hLimAll hBandRules) hTot⟩, hLive',
    ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩

theorem exec_acct_readonly (prog : Ptr → SvmState → SvmStep Unit) (pid : Pubkey)
    {k : Pubkey} {c : AccountDb} {metas : List TxAccMeta} (signers : List Pubkey)
    (ix : ByteArray) (cpi : VerifyCpiHandler) {a : ChainAcct} (hLk : c.accts k = some a)
    (hRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ k) :
    (executeChainTxnWithCpi c pid prog metas signers ix cpi).accts k = some a := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid cpi) with
  | err _ _ => exact hLk
  | ok _ post => exact (receipt_readOnly_frame c metas signers post hRO).trans hLk

/-- Non-owner `Core.dispatch` step proof producing `OpenPortfolioRuleDeltaWith false` (syntactically
excluding `.matcherFill` under `hNoLpFill`). -/
theorem step_coreDispatchNonOwner_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c : AccountDb} {prePfl preRec : ChainAcct}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave cfg.w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation cfg.w.progId cpi)
    (scope : CoreTxDisjointFromPortfolio cfg.lpPflKey metas signers cfg.vaultAuthPda)
    (hNoLpFill : byteArrayRead ix 0 = IxOp.tradeWithMatcher →
      (metas[3]?).map TxAccMeta.key ≠ some cfg.lpPflKey)
    (hVaultRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.vaultKey)
    (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ otherRecKey)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) :
    let c' := executeChainTxnWithCpi c cfg.w.progId Core.dispatch metas signers ix cpi
    (∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey ∧
      VaultLpPortfolioDelta cfg .marketOrTakeover c c' prePfl postPfl) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    (∃ postRec, c'.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) := by
  have hPflRes : ∃ postPfl,
      (executeChainTxnWithCpi c cfg.w.progId Core.dispatch metas signers ix cpi).accts cfg.lpPflKey =
        some postPfl ∧ OpenPortfolioRuleDeltaWith false prePfl postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda
        (executeChainTxnWithCpi c cfg.w.progId Core.dispatch metas signers ix cpi) cfg.lpPflKey := by
    rcases scope with absent | readonly
    · unfold executeChainTxnWithCpi
      dsimp only
      cases run : Core.dispatch ACC_MEM_LO
          (serializeTxWithCpi c metas signers ix cfg.w.progId cpi) with
      | err _ _ => exact ⟨prePfl, hPflLk, .stutter rfl, hOpen⟩
      | ok _ post =>
        exact open_core_dispatch_noLpMatcherFill_delta hOpen hPflLk absent bounds policy h22
          hNoLpFill run
    · obtain ⟨after, committed, same⟩ := openPortfolio_readonly_delta readonly hPflLk
          (pid := cfg.w.progId) (ix := ix) (cpi := cpi)
      exact ⟨after, committed, .stutter same,
        (openPortfolioRuleDelta_preserves_owner
          (.stutter same : OpenPortfolioRuleDeltaWith false prePfl after)).2.2 hOpen hPflLk committed⟩
  obtain ⟨postPfl, hP', hDelta, hOpen'⟩ := hPflRes
  obtain ⟨⟨va, hva, _, _, _⟩, _⟩ := id hLive
  have hV' := exec_acct_readonly Core.dispatch cfg.w.progId signers ix cpi hva hVaultRO
  obtain ⟨hLive', hTot⟩ := hLive.of_owner_data_eq hva hV' rfl rfl
  have hR' := exec_acct_readonly Core.dispatch cfg.w.progId signers ix cpi hRecLk hRecRO
  exact ⟨⟨postPfl, hP', hOpen', .ownerScopedCore metas signers ix cpi rfl hNoLpFill hDelta hTot⟩,
    hLive', ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩

#print axioms step_coreOracleAmmFill_ni
#print axioms exec_acct_readonly
#print axioms step_coreDispatchNonOwner_ni

end Percolator.Verify.TypedVaultLpStepProof3

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpStepProof3."
