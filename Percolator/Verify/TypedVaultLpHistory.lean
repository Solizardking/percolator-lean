import Percolator.Verify.TypedVaultLpStepProof3
/-! Headline multi-program non-interference, derived NAV non-dilution, and pinned AMM fills. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedVaultLpHistory
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedOpenOwnerScopedHistory
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedWithdrawQueueNiAgave
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpVaultGates
open Percolator.Verify.TypedVaultLpVaultLink Percolator.Verify.TypedVaultLpRequestLink
open Percolator.Verify.TypedVaultLpCoreCpi Percolator.Verify.TypedVaultLpCoreFrame
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultLpStepProof
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedVaultLpDeferredCpi
open Percolator.Verify.TypedVaultLpStepProof2 Percolator.Verify.TypedVaultLpStepProof3

/-- Single-step linked multi-program rule-bounded non-interference with **derived**
`NavPerShareNonDecreasing` on every `.capitalFlow` step and share-supply preservation on
`.marketOrTakeover` steps. -/
theorem vault_lp_step_rule_bounded_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {k : VaultStepKind} {c c' : AccountDb} {prePfl preRec : ChainAcct}
    (step : VaultLpStep cfg otherRecKey lpOwner k c c')
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) :
    (∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey ∧
      VaultLpPortfolioDelta cfg k c c' prePfl postPfl ∧
      ((k = .marketOrTakeover → VaultRealizedEquity prePfl ≤ VaultRealizedEquity postPfl) →
        NavPerShareNonDecreasing (VaultRealizedEquity prePfl) (VaultRealizedEquity postPfl)
          (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c' cfg.vaultKey))) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    (∃ postRec, c'.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) := by
  have wrap {k0 : VaultStepKind} {c1 : AccountDb} {postPfl : ChainAcct}
      (hP : c1.accts cfg.lpPflKey = some postPfl)
      (hO : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c1 cfg.lpPflKey)
      (d : VaultLpPortfolioDelta cfg k0 c c1 prePfl postPfl) :
      ∃ p, c1.accts cfg.lpPflKey = some p ∧
        OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c1 cfg.lpPflKey ∧
        VaultLpPortfolioDelta cfg k0 c c1 prePfl p ∧
        ((k0 = .marketOrTakeover → VaultRealizedEquity prePfl ≤ VaultRealizedEquity p) →
          NavPerShareNonDecreasing (VaultRealizedEquity prePfl) (VaultRealizedEquity p)
            (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c1 cfg.vaultKey)) :=
    ⟨postPfl, hP, hO, d, d.navPerShare_derived⟩
  cases step with
  | tick _ acctsEq =>
    have hP' : c'.accts cfg.lpPflKey = some prePfl := acctsEq ▸ hPflLk
    have hR' : c'.accts otherRecKey = some preRec := acctsEq ▸ hRecLk
    obtain ⟨⟨va, hva, _, _, _⟩, _⟩ := id hLive
    obtain ⟨hLive', hTot⟩ := hLive.of_owner_data_eq hva (acctsEq ▸ hva) rfl rfl
    exact ⟨wrap hP' (openPortfolio_of_owner_data hOpen hPflLk hP' rfl rfl) (.stutter rfl rfl hTot),
      hLive', ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | externalTx extProg neCore neVault _ _ _ run =>
    obtain ⟨a, old, live, _⟩ := id hOpen
    cases Option.some.inj (old.symm.trans hPflLk)
    obtain ⟨lamP', _, hP'⟩ := run.ownerRule cfg.lpPflKey prePfl hPflLk (live.1.symm ▸ neCore.symm)
    obtain ⟨⟨va, hva, vOwn, _, _⟩, _⟩ := id hLive
    obtain ⟨lamV', _, hV'⟩ := run.ownerRule cfg.vaultKey va hva (vOwn.symm ▸ neVault.symm)
    obtain ⟨hLive', hTot⟩ := hLive.of_owner_data_eq hva hV' rfl rfl
    obtain ⟨r, hr, rOwn, _⟩ := id hRec.1
    cases Option.some.inj (hr.symm.trans hRecLk)
    obtain ⟨lam', hLamLe, hR'⟩ := run.ownerRule otherRecKey preRec hRecLk (rOwn.symm ▸ neVault.symm)
    exact ⟨wrap hP' (openPortfolio_of_owner_data hOpen hPflLk hP' rfl rfl) (.stutter rfl rfl hTot),
      hLive', ⟨{ preRec with lamports := lam' }, hR', rfl, rfl,
        hRec.of_lamportCreditOnly hRecLk hR' ⟨rfl, rfl, hLamLe⟩⟩⟩
  | coreDispatchNonOwner _ _ _ _ bounds policy h22 scope hNoLpFill hVaultRO hRecRO =>
    obtain ⟨⟨postPfl, hP', hO', d⟩, hL', hR'⟩ :=
      step_coreDispatchNonOwner_ni bounds policy h22 scope hNoLpFill hVaultRO hRecRO
        hOpen hPflLk hLive hRec hRecLk
    exact ⟨wrap hP' hO' d, hL', hR'⟩
  | coreOracleAmmFill _ _ _ _ absent bounds b target hMatcherProg hVaultMatcher hLen5Max coreRun
      hVaultRO hRecRO =>
    obtain ⟨⟨postPfl, hP', hO', d⟩, hL', hR'⟩ :=
      step_coreOracleAmmFill_ni absent bounds b target hMatcherProg hVaultMatcher hLen5Max coreRun
        hVaultRO hRecRO hOpen hPflLk hLive hRec hRecLk
    exact ⟨wrap hP' hO' d, hL', hR'⟩
  | vaultRequestWithdraw metas signers ix hCpi post bounds hNonEmpty hOp5 hNoSign run =>
    obtain ⟨a, ha, live, _, _⟩ := id hOpen
    cases Option.some.inj (ha.symm.trans hPflLk)
    obtain ⟨⟨postPfl, hP', hPOwn, hPData⟩, hLive', hTot, hRecEq, hRec', hSh, hPend⟩ :=
      pv_request_withdraw_dispatch_ni bounds hNonEmpty hOp5 cfg.hVaultNeCore hPflLk live.1
        hLive hRec hNoSign run
    exact ⟨wrap hP' (openPortfolio_of_owner_data hOpen hPflLk hP' hPOwn hPData)
        (.stutter hPOwn hPData hTot), hLive', ⟨preRec, hRecEq.trans hRecLk, rfl, rfl, hRec', hSh, hPend⟩⟩
  | vaultCancelQueue metas signers ix post bounds hNoSign hPflRO run =>
    have hP' := (receipt_readOnly_frame c metas signers post hPflRO).trans hPflLk
    obtain ⟨hLive', hTot⟩ := pv_cancel_preserves_vault_live bounds hLive run
    obtain ⟨hRecEq, hRec', hSh, hPend⟩ := pv_cancel_withdraw_preserves_other_receipt bounds hRec hNoSign run
    exact ⟨wrap hP' (openPortfolio_of_owner_data hOpen hPflLk hP' rfl rfl) (.stutter rfl rfl hTot),
      hLive', ⟨preRec, hRecEq.trans hRecLk, rfl, rfl, hRec', hSh, hPend⟩⟩
  | vaultDispatchRO metas signers ix hCpi bounds _ hVaultRO hPflRO hRecRO =>
    have hP' := exec_acct_readonly PercolatorVault.dispatch cfg.vaultProgId signers ix hCpi hPflLk hPflRO
    obtain ⟨⟨va, hva, _, _, _⟩, _⟩ := id hLive
    have hV' := exec_acct_readonly PercolatorVault.dispatch cfg.vaultProgId signers ix hCpi hva hVaultRO
    obtain ⟨hLive', hTot⟩ := hLive.of_owner_data_eq hva hV' rfl rfl
    have hR' := exec_acct_readonly PercolatorVault.dispatch cfg.vaultProgId signers ix hCpi hRecLk hRecRO
    exact ⟨wrap hP' (openPortfolio_of_owner_data hOpen hPflLk hP' rfl rfl) (.stutter rfl rfl hTot),
      hLive', ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | vaultDepositCpi _ _ _ _ bPv hNd hPvK0 _ hPvK5 hw0 hIxLen hRecNe hMktCap pvRun
      _ _ _ _ coreBounds hCoreLink coreRun =>
    obtain ⟨⟨postPfl, hP', hO', d⟩, hL', hR'⟩ :=
      step_vaultDepositCpi_ni bPv hNd hPvK0 hPvK5 hw0 hIxLen hRecNe hMktCap pvRun
        coreBounds hCoreLink coreRun hOpen hPflLk hLive hRec hRecLk
    exact ⟨wrap hP' hO' d, hL', hR'⟩
  | vaultWithdrawCpi _ _ _ _ _ _ _ _ _ bPv hPvK0 _ hPvK5 _ hRecNe1 hRecNe2 hPre hCpiRun hCoreCpi =>
    obtain ⟨⟨postPfl, hP', hO', d⟩, hL', hR'⟩ :=
      step_vaultWithdrawCpi_ni bPv hPvK0 hPvK5 hRecNe1 hRecNe2 hPre hCpiRun hCoreCpi
        hOpen hPflLk hLive hRec hRecLk
    exact ⟨wrap hP' hO' d, hL', hR'⟩
  | vaultTakeoverCpi _ _ _ _ bPv hNd hPvK0 _ _ _ hw0 pvRun _ _ _ _ _ coreBounds policy
      h22 hSig hScope hCoreLink hNotVictim coreRun hPostTakeover =>
    obtain ⟨⟨postPfl, hP', hO', d⟩, hL', hR', _⟩ :=
      step_vaultTakeoverCpi_ni bPv hNd hPvK0 hw0 pvRun coreBounds policy h22 hSig hScope
        hCoreLink.2.1 hNotVictim coreRun hPostTakeover hOpen hPflLk hLive hRec hRecLk
    exact ⟨wrap hP' hO' d, hL', hR'⟩
  | vaultSetMatcherCpi _ _ _ _ bPv _ _ _ pvRun _ _ _ _ coreBounds hCoreLink coreRun =>
    obtain ⟨⟨postPfl, hP', hO', d⟩, hL', hR'⟩ :=
      step_vaultSetMatcherCpi_ni bPv pvRun coreBounds hCoreLink.2.2.2.2 coreRun
        hOpen hPflLk hLive hRec hRecLk
    exact ⟨wrap hP' hO' d, hL', hR'⟩
  | vaultInitPflCpi metas signers ix post bounds coreRun =>
    obtain ⟨hP', hOpen', hFor⟩ := core_initPortfolio_signed_stutter hOpen hPflLk bounds coreRun
    obtain ⟨⟨va, hva, _, _, vMag⟩, _⟩ := id hLive
    have hV' := hFor cfg.vaultKey va hva (vMag ▸ by decide)
    obtain ⟨hLive', hTot⟩ := hLive.of_owner_data_eq hva hV' rfl rfl
    obtain ⟨r, hr, _, hNz⟩ := hRec.initReceipt
    cases Option.some.inj (hr.symm.trans hRecLk)
    have hR' := hFor otherRecKey preRec hRecLk hNz
    exact ⟨wrap hP' hOpen' (.stutter rfl rfl hTot), hLive',
      ⟨preRec, hR', rfl, rfl, hRec.of_owner_data_eq hRecLk hR' rfl rfl⟩⟩
  | insRewCoreCpi op hOp metas signers ix post bounds coreRun =>
    obtain ⟨⟨postPfl, hP', hPOwn, hPData⟩, hOpen', hFor⟩ :=
      core_ins_rew_cpi_stutter cfg.hProgNeSpl hOp hOpen hPflLk bounds coreRun
    obtain ⟨hLive', hTot⟩ := vault_eq_of_foreign hLive (fun fk fa hFk hOwn =>
      hFor cfg.vaultProgId fk fa cfg.hVaultNeCore cfg.hVaultNeSpl cfg.hVaultNe2022 hFk hOwn)
    obtain ⟨r, hr, rOwn, _⟩ := id hRec.1
    cases Option.some.inj (hr.symm.trans hRecLk)
    obtain ⟨postRec, hR', hROwn, hRData⟩ :=
      hFor cfg.vaultProgId otherRecKey preRec cfg.hVaultNeCore cfg.hVaultNeSpl cfg.hVaultNe2022 hRecLk rOwn
    exact ⟨wrap hP' hOpen' (.stutter hPOwn hPData hTot), hLive',
      ⟨postRec, hR', hROwn, hRData, hRec.of_owner_data_eq hRecLk hR' hROwn hRData⟩⟩
/-- **Headline Multi-Program Non-Interference & Derived NAV Theorem (Issues #131, #150).** -/
theorem vault_lp_history_rule_bounded_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {onlyCap : Bool} {c0 cN : AccountDb} {prePfl preRec : ChainAcct}
    (hist : VaultLpHistory cfg otherRecKey lpOwner onlyCap c0 cN)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c0 cfg.lpPflKey)
    (hPflLk : c0.accts cfg.lpPflKey = some prePfl) (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c0)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c0)
    (hRecLk : c0.accts otherRecKey = some preRec) :
    (∃ postPfl, cN.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda cN cfg.lpPflKey ∧
      VaultLpPortfolioTrace cfg onlyCap c0 prePfl cN postPfl ∧
      (onlyCap = true →
        NavPerShareNonDecreasing (VaultRealizedEquity prePfl) (VaultRealizedEquity postPfl)
          (vaultTotalShares c0 cfg.vaultKey) (vaultTotalShares cN cfg.vaultKey))) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey cN ∧
    (∃ postRec, cN.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner cN ∧
      vaultSharesOf cN otherRecKey = vaultSharesOf c0 otherRecKey ∧
      vaultPendingOf cN otherRecKey = vaultPendingOf c0 otherRecKey) := by
  induction hist with
  | refl onlyCap c =>
    exact ⟨⟨prePfl, hPflLk, hOpen, .refl onlyCap c prePfl, fun _ => navPerShare_nonDecreasing_refl _ _⟩,
      hLive, ⟨preRec, hRecLk, rfl, rfl, hRec, rfl, rfl⟩⟩
  | snocCapital _ step ih =>
    obtain ⟨⟨midPfl, hMidPfl, hOpenMid, hTrMid, _⟩, hLiveMid,
      ⟨midRec, hMidRec, hOwnMid, hDataMid, hRecMid, hShMid, hPendMid⟩⟩ := ih hOpen hPflLk hLive hRec hRecLk
    obtain ⟨⟨postPfl, hPostPfl, hOpenPost, hDelta, _⟩, hLivePost,
      ⟨postRec, hPostRec, hOwnPost, hDataPost, hRecPost, hShPost, hPendPost⟩⟩ :=
      vault_lp_step_rule_bounded_ni step hOpenMid hMidPfl hLiveMid hRecMid hMidRec
    have hTr := VaultLpPortfolioTrace.snocCapital hTrMid hLiveMid.2 hDelta
    exact ⟨⟨postPfl, hPostPfl, hOpenPost, hTr, fun hTrue => (hTrue ▸ hTr).capitalFlow_navPerShare_nonDecreasing⟩,
      hLivePost, ⟨postRec, hPostRec, hOwnPost.trans hOwnMid, hDataPost.trans hDataMid, hRecPost,
        hShPost.trans hShMid, hPendPost.trans hPendMid⟩⟩
  | snocMarket _ step ih =>
    obtain ⟨⟨midPfl, hMidPfl, hOpenMid, hTrMid, _⟩, hLiveMid,
      ⟨midRec, hMidRec, hOwnMid, hDataMid, hRecMid, hShMid, hPendMid⟩⟩ := ih hOpen hPflLk hLive hRec hRecLk
    obtain ⟨⟨postPfl, hPostPfl, hOpenPost, hDelta, _⟩, hLivePost,
      ⟨postRec, hPostRec, hOwnPost, hDataPost, hRecPost, hShPost, hPendPost⟩⟩ :=
      vault_lp_step_rule_bounded_ni step hOpenMid hMidPfl hLiveMid hRecMid hMidRec
    exact ⟨⟨postPfl, hPostPfl, hOpenPost, .snocMarket hTrMid hLiveMid.2 hDelta, fun hF => Bool.noConfusion hF⟩,
      hLivePost, ⟨postRec, hPostRec, hOwnPost.trans hOwnMid, hDataPost.trans hDataMid, hRecPost,
        hShPost.trans hShMid, hPendPost.trans hPendMid⟩⟩
/-- **Headline Derived NAV-per-Share Non-Dilution Theorem across ALL step kinds.** -/
theorem vault_lp_nonNegPnl_history_nav_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c0 cN : AccountDb} {prePfl preRec : ChainAcct}
    (hist : VaultLpNonNegPnlHistory cfg otherRecKey lpOwner c0 cN)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c0 cfg.lpPflKey)
    (hPflLk : c0.accts cfg.lpPflKey = some prePfl) (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c0)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c0)
    (hRecLk : c0.accts otherRecKey = some preRec) :
    ∃ postPfl, cN.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda cN cfg.lpPflKey ∧
      VaultLpNonNegPnlTrace cfg c0 prePfl cN postPfl ∧
      NavPerShareNonDecreasing (VaultRealizedEquity prePfl) (VaultRealizedEquity postPfl)
        (vaultTotalShares c0 cfg.vaultKey) (vaultTotalShares cN cfg.vaultKey) ∧
      VaultLiveAt cfg.vaultProgId cfg.vaultKey cN ∧
      ∃ postRec, cN.accts otherRecKey = some postRec ∧
        postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
        ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner cN ∧
        vaultSharesOf cN otherRecKey = vaultSharesOf c0 otherRecKey ∧
        vaultPendingOf cN otherRecKey = vaultPendingOf c0 otherRecKey := by
  induction hist with
  | refl =>
    exact ⟨prePfl, hPflLk, hOpen, .refl c0 prePfl, navPerShare_nonDecreasing_refl _ _,
      hLive, preRec, hRecLk, rfl, rfl, hRec, rfl, rfl⟩
  | snocCapital _ step ih =>
    obtain ⟨midPfl, hMidPfl, hOpenMid, hTrMid, _, hLiveMid,
      midRec, hMidRec, hOwnMid, hDataMid, hRecMid, hShMid, hPendMid⟩ := ih
    obtain ⟨⟨postPfl, hPostPfl, hOpenPost, hDelta, _⟩, hLivePost,
      ⟨postRec, hPostRec, hOwnPost, hDataPost, hRecPost, hShPost, hPendPost⟩⟩ :=
      vault_lp_step_rule_bounded_ni step hOpenMid hMidPfl hLiveMid hRecMid hMidRec
    have hTr := VaultLpNonNegPnlTrace.snocCapital hTrMid hLiveMid.2 hDelta
    exact ⟨postPfl, hPostPfl, hOpenPost, hTr, hTr.navPerShare_nonDecreasing, hLivePost,
      postRec, hPostRec, hOwnPost.trans hOwnMid, hDataPost.trans hDataMid, hRecPost,
      hShPost.trans hShMid, hPendPost.trans hPendMid⟩
  | snocMarket _ step hPnl ih =>
    obtain ⟨midPfl, hMidPfl, hOpenMid, hTrMid, _, hLiveMid,
      midRec, hMidRec, hOwnMid, hDataMid, hRecMid, hShMid, hPendMid⟩ := ih
    obtain ⟨⟨postPfl, hPostPfl, hOpenPost, hDelta, _⟩, hLivePost,
      ⟨postRec, hPostRec, hOwnPost, hDataPost, hRecPost, hShPost, hPendPost⟩⟩ :=
      vault_lp_step_rule_bounded_ni step hOpenMid hMidPfl hLiveMid hRecMid hMidRec
    have hTr := VaultLpNonNegPnlTrace.snocMarket hTrMid hLiveMid.2 hDelta (hPnl midPfl postPfl hMidPfl hPostPfl)
    exact ⟨postPfl, hPostPfl, hOpenPost, hTr, hTr.navPerShare_nonDecreasing, hLivePost,
      postRec, hPostRec, hOwnPost.trans hOwnMid, hDataPost.trans hDataMid, hRecPost,
      hShPost.trans hShMid, hPendPost.trans hPendMid⟩
/-- Active AMM vaults (`ammCtx.paused = 0`) can NEVER execute `VaultTakeoverLiquidate` (Op 4). -/
theorem vault_lp_amm_takeover_excluded {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hActiveAmm : ∀ (ammCtx : AccountView),
      s.readU32 (ammCtx.dataPtr + 0) = MAGIC_MRET → s.readU8 (ammCtx.dataPtr + AmmOff.paused) = 0) :
    handleVaultTakeoverLiquidate input s ≠ .ok () t :=
  amm_vault_cannot_takeover room hi hActiveAmm
/-- No `VaultLpPortfolioDelta` allows an unpinned LP-side matcher fill (Issue #150). -/
theorem vault_lp_delta_no_unpinned_matcher_fill {cfg : VaultLpConfig} {k : VaultStepKind}
    {c c' : AccountDb} {before after : ChainAcct}
    (d : VaultLpPortfolioDelta cfg k c c' before after) :
    (∃ (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler),
      c' = executeChainTxnWithCpi c cfg.w.progId Core.dispatch metas signers ix cpi ∧
      (byteArrayRead ix 0 = IxOp.tradeWithMatcher → (metas[3]?).map TxAccMeta.key ≠ some cfg.lpPflKey) ∧
      OpenPortfolioRuleDeltaWith false before after) ∨
    OracleAmmLpFillCert cfg c c' ∨ (after.owner = before.owner ∧ after.data = before.data) ∨
    (∃ (amt sh : UInt64), PositiveCollateralDelta before after amt ∧
      vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey + sh.toNat) ∨
    (∃ burn pay, VaultWithdrawGateCert cfg c after burn pay) ∨
    (∃ ctx, MatcherBindDelta before after ctx ∧ VaultSetMatcherGateCert) ∨
    (∃ cPv, TypedVaultLpTakeoverCert.TakeoverKeeperDelta cfg.w cfg.vaultAuthPda cfg.lpPflKey cPv c' before after ∧
      (cfg.w.Inv c → cfg.w.Inv c') ∧ VaultTakeoverGateCert after) := by
  cases d with
  | stutter hO hD _ => exact Or.inr (Or.inr (Or.inl ⟨hO, hD⟩))
  | vaultDeposit amt sh hCr _ _ hTot => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨amt, sh, hCr, hTot⟩)))
  | vaultWithdraw burn pay _ _ _ _ _ _ hGate =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨burn, pay, hGate⟩))))
  | vaultSetMatcher ctx hB _ hG =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ctx, hB, hG⟩)))))
  | ownerScopedCore metas signers ix cpi hExec hNoLp hNoMatch _ =>
    exact Or.inl ⟨metas, signers, ix, cpi, hExec, hNoLp, hNoMatch⟩
  | oracleAmmFill _ _ hCert _ => exact Or.inr (Or.inl hCert)
  | vaultTakeover cPv hK _ hInv hG =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cPv, hK, hInv, hG⟩)))))
/-- Every accepted `VaultLpStep.vaultTakeoverCpi` preserves `cfg.w.Inv` end-to-end (P1-4). -/
theorem vault_lp_takeover_step_preserves_world_inv {cfg : VaultLpConfig} {c : AccountDb}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    {bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 13}
    {coreMetas : List TxAccMeta} {coreSigners : List Pubkey} {coreIx : ByteArray}
    {cpi : VerifyCpiHandler} {postCore : SvmState}
    (hNd : ∀ i : Fin 13, bPv.nonDup i = true) (hPvK0 : bPv.key 0 = cfg.vaultKey)
    (hw0 : TxCommitFrame.WritableSlot bPv 0) (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (pvRun : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) = .ok () tPv)
    (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
    (policy : CpiPolicyAgave cfg.w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation cfg.w.progId cpi)
    (hSig : ExtendedSignerOk cfg.w.isOffCurve cfg.w.allowedSigners cfg.w.allowedInboundPdas coreSigners)
    (hScope : cfg.w.VaultSeedScope .liquidate coreMetas)
    (coreRun : handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId cpi) =
        .ok () postCore) (hInv : cfg.w.Inv c) :
    cfg.w.Inv (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore) :=
  vault_takeover_cpi_preserves_world_inv bPv hNd hPvK0 hw0 hLive pvRun hInv coreBounds policy h22
    hSig hScope coreRun
#print axioms vault_lp_step_rule_bounded_ni
#print axioms vault_lp_history_rule_bounded_ni
#print axioms vault_lp_nonNegPnl_history_nav_ni
#print axioms vault_lp_amm_takeover_excluded
#print axioms vault_lp_delta_no_unpinned_matcher_fill
#print axioms vault_lp_takeover_step_preserves_world_inv
end Percolator.Verify.TypedVaultLpHistory
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpHistory."
