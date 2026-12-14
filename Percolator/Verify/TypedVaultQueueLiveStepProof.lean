import Percolator.Verify.TypedVaultQueueLiveStep
import LeanSVM.Verify.Hygiene

/-!
Single-step invariant preservation proof for `CompiledVaultLiveQueueStep` (Issue #152).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueLiveStepProof

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedWithdrawQueueNiAgave
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpCoreCpi
open Percolator.Verify.TypedVaultLpTakeoverCore Percolator.Verify.TypedVaultLpStep
open Percolator.Verify.TypedVaultLpStepProof Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpHistory Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiReadback Percolator.Verify.TypedVaultQueueLiveMath
open Percolator.Verify.TypedVaultQueueLivePin Percolator.Verify.TypedVaultQueueLiveQueueOp
open Percolator.Verify.TypedVaultQueueCpiDeposit Percolator.Verify.TypedVaultQueueCpiWithdraw
open Percolator.Verify.TypedVaultQueueLiveStep

private theorem step_of_vaultLp_sameShares {cfg : VaultLpConfig} {rKey lpOwner : Pubkey}
    {k : VaultStepKind} {c c' : Chain} {preRec : ChainAcct}
    (step : VaultLpStep cfg rKey lpOwner k c c')
    (hLive : VaultLiveBound cfg c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c)
    (hRecLk : c.accts rKey = some preRec)
    (hPin' : VaultConfigPinned cfg c')
    (hSlot : c.slot.toNat ≤ c'.slot.toNat)
    (hTotEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey) :
    VaultLiveBound cfg c' ∧
    (∃ postRec, c'.accts rKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c') ∧
    c.slot.toNat ≤ c'.slot.toNat ∧
    vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey := by
  obtain ⟨prePfl, hPflLk, _, _, _⟩ := hLive.1.2.1
  obtain ⟨⟨_, _, hOpen', _, _⟩, hLiveAt', ⟨postRec, hR', hROwn, hRData, hRec', _, _⟩⟩ :=
    vault_lp_step_rule_bounded_ni step hLive.2.1 hPflLk (vaultLiveBound_to_vaultLiveAt hLive) hRec hRecLk
  exact ⟨⟨vaultLive_of_open_and_liveAt hLiveAt' hOpen', hOpen', hPin'⟩,
    ⟨postRec, hR', hROwn, hRData, hRec'⟩, hSlot, hTotEq⟩

private theorem step_of_nonDilutive {cfg : VaultLpConfig} {rKey lpOwner : Pubkey}
    {c c' : Chain} {preRec : ChainAcct}
    (hLive' : VaultLiveBound cfg c') (hRecEq : c'.accts rKey = c.accts rKey)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c)
    (hRecLk : c.accts rKey = some preRec)
    (hSlot : c.slot.toNat ≤ c'.slot.toNat)
    (hRat : vaultCapNav c cfg.lpPflKey * vaultTotalShares c' cfg.vaultKey ≤
      vaultCapNav c' cfg.lpPflKey * vaultTotalShares c cfg.vaultKey) :
    VaultLiveBound cfg c' ∧
    (∃ postRec, c'.accts rKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c') ∧
    c.slot.toNat ≤ c'.slot.toNat ∧
    ((0 = 0 ∧ vaultCapNav c cfg.lpPflKey * vaultTotalShares c' cfg.vaultKey ≤
      vaultCapNav c' cfg.lpPflKey * vaultTotalShares c cfg.vaultKey) ∨
      (0 = vaultCapNav c cfg.lpPflKey - vaultCapNav c' cfg.lpPflKey ∧
        vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey)) :=
  ⟨hLive', ⟨preRec, hRecEq.trans hRecLk, rfl, rfl,
    (hRec.of_owner_data_eq hRecLk (hRecEq.trans hRecLk) rfl rfl).1⟩,
    hSlot, Or.inl ⟨rfl, hRat⟩⟩

private theorem vaultTotalShares_eq_of_data {k : Pubkey} {c c' : Chain} {a a' : ChainAcct}
    (hPre : c.accts k = some a) (hPost : c'.accts k = some a') (hData : a'.data = a.data) :
    vaultTotalShares c' k = vaultTotalShares c k := by
  unfold vaultTotalShares
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup hPre, AgaveAuto.acctOrEmpty_eq_of_lookup hPost, hData]

private theorem vaultTotalShares_eq_of_accts {k : Pubkey} {c c' : Chain}
    (hEq : c'.accts k = c.accts k) : vaultTotalShares c' k = vaultTotalShares c k := by
  unfold vaultTotalShares Chain.acctOrEmpty
  rw [hEq]

private theorem vaultCapNav_eq_of_accts {k : Pubkey} {c c' : Chain}
    (hEq : c'.accts k = c.accts k) : vaultCapNav c' k = vaultCapNav c k := by
  unfold vaultCapNav Chain.acctOrEmpty
  rw [hEq]

/-- Single-step invariant preservation and ratio/loss-delta dichotomy for
`CompiledVaultLiveQueueStep`. -/
theorem compiledVaultLiveQueueStep_preserves {cfg : VaultLpConfig} {rKey lpOwner : Pubkey}
    {c c' : Chain} {lossDelta : Nat} {preRec : ChainAcct}
    (hLive : VaultLiveBound cfg c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c)
    (hRecLk : c.accts rKey = some preRec)
    (step : CompiledVaultLiveQueueStep cfg rKey lpOwner c c' lossDelta) :
    VaultLiveBound cfg c' ∧
    (∃ postRec, c'.accts rKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c') ∧
    c.slot.toNat ≤ c'.slot.toNat ∧
    ((lossDelta = 0 ∧ vaultCapNav c cfg.lpPflKey * vaultTotalShares c' cfg.vaultKey ≤
        vaultCapNav c' cfg.lpPflKey * vaultTotalShares c cfg.vaultKey) ∨
      (lossDelta = vaultCapNav c cfg.lpPflKey - vaultCapNav c' cfg.lpPflKey ∧
        vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey)) := by
  cases step with
  | vaultDepositAuth metas sg ix linked bounds hIx hOp hVaultMeta hRecRO =>
    obtain ⟨hL', hREq, hSl, hRat⟩ :=
      vault_deposit_dispatch_authentic (linked := linked) bounds hIx hOp hVaultMeta hRecRO hLive
    exact step_of_nonDilutive hL' hREq hRec hRecLk (hSl ▸ Nat.le_refl _) hRat
  | vaultWithdrawAuth metas sg ix linked bounds hIx hOp hVaultMeta hRecRO =>
    obtain ⟨hL', hREq, hSl, hRat⟩ :=
      vault_withdraw_dispatch_authentic (linked := linked) bounds hIx hOp hVaultMeta hRecRO hLive
    exact step_of_nonDilutive hL' hREq hRec hRecLk (hSl ▸ Nat.le_refl _) hRat
  | vaultQueueOp metas sg ix hCpi bounds kind hRecRO =>
    obtain ⟨hL', hSh, hNav⟩ := vault_queue_dispatch_preserves_bound (hCpi := hCpi) bounds kind hLive
    have hREq := TypedQueueNiMath.executeChainTxnWithCpi_readOnly_eq c cfg.vaultProgId
      PercolatorVault.dispatch metas sg ix hCpi hRecRO
    exact step_of_nonDilutive hL' hREq hRec hRecLk
      (executeChainTxnWithCpi_slot_eq c cfg.vaultProgId PercolatorVault.dispatch metas sg ix hCpi ▸
        Nat.le_refl _)
      (hSh ▸ hNav ▸ Nat.le_refl _)
  | vaultCancelQueue metas sg ix post bounds hNoSign hPflRO run =>
    have hPin' := vault_cancel_preserves_pin (hCpi := defaultCpiHandler) bounds hLive run
    obtain ⟨_, hTotEq⟩ :=
      TypedVaultLpVaultLink.pv_cancel_preserves_vault_live bounds (vaultLiveBound_to_vaultLiveAt hLive) run
    obtain ⟨hL', hR', hSl', _⟩ := step_of_vaultLp_sameShares
      (.vaultCancelQueue metas sg ix post bounds hNoSign hPflRO run)
      hLive hRec hRecLk hPin' (Nat.le_refl _) hTotEq
    exact ⟨hL', hR', hSl', Or.inl ⟨rfl,
      hTotEq ▸ vaultCapNav_eq_of_accts (receipt_readOnly_frame c metas sg post hPflRO) ▸ Nat.le_refl _⟩⟩
  | vaultSetMatcher pvMetas pvSg pvIx pvCpi tPv bPv hPvK0 hPvK2 hPvK3 hw0 hPflROPv hRecROPv pvRun
      hHdr0 hData104 hMag0 hTotSame coreMetas coreSg coreIx postCore coreBounds hCoreLink coreRun =>
    have hPinPv := vaultConfigPinned_of_slot0_unchanged bPv (by decide) hPvK0 hw0 hHdr0 hData104 hLive
    obtain ⟨prePfl, hPflLk, _, _, _⟩ := hLive.1.2.1
    have hPPv := (receipt_readOnly_frame c pvMetas pvSg tPv hPflROPv).trans hPflLk
    have hRPv := (receipt_readOnly_frame c pvMetas pvSg tPv hRecROPv).trans hRecLk
    have hOpenPv := openPortfolio_of_owner_data hLive.2.1 hPflLk hPPv rfl rfl
    obtain ⟨hRecPv, _, _⟩ := hRec.of_owner_data_eq hRecLk hRPv rfl rfl
    obtain ⟨after, hLkA, hPflRes, hOpen', hFor⟩ :=
      core_setPortfolioMatcher_signed_delta hOpenPv hPPv coreBounds coreRun
    have hTotNat := TypedVaultLpVaultLink.vault_slot0_pre_totalShares bPv (by decide) hPvK0 hw0.1
      (vaultLiveBound_to_vaultLiveAt hLive)
    obtain ⟨hLiveAtPv, hTotPv⟩ :=
      TypedVaultLpVaultLink.vault_slot0_commit_readback bPv (by decide) hPvK0 hw0 hHdr0
        (vaultLiveBound_to_vaultLiveAt hLive) hMag0 hTotSame (hTotNat.symm ▸ hLive.1.2.2)
    obtain ⟨⟨vaPv, hvaPv, vOwnPv, _, _⟩, _⟩ := id hLiveAtPv
    have hVP' := hFor cfg.vaultProgId cfg.vaultKey vaPv cfg.hVaultNeCore hvaPv vOwnPv
    have hPin' := vaultConfigPinned_of_acct_data_eq hPinPv hvaPv hVP' rfl
    obtain ⟨hLiveAt', _⟩ := vault_eq_of_foreign hLiveAtPv (fun fk fa hFk hOwn =>
      ⟨fa, hFor cfg.vaultProgId fk fa cfg.hVaultNeCore hFk hOwn, rfl, rfl⟩)
    obtain ⟨r, hr, rOwn, _⟩ := id hRecPv.1
    cases Option.some.inj (hr.symm.trans hRPv)
    have hR' := hFor cfg.vaultProgId rKey preRec cfg.hVaultNeCore hRPv rOwn
    obtain ⟨hRec', _, _⟩ := hRecPv.of_owner_data_eq hRPv hR' rfl rfl
    have hTotEq := (vaultTotalShares_eq_of_data hvaPv hVP' rfl).trans (hTotPv.trans hTotNat)
    have hNavEq : vaultCapNav (commitTx (commitTx c pvMetas pvSg tPv) coreMetas coreSg postCore)
        cfg.lpPflKey = vaultCapNav c cfg.lpPflKey := by
      have hNavPv := vaultCapNav_eq_of_acct_data_eq hPflLk hPPv rfl
      rw [← hNavPv]
      rcases hPflRes with hEq | hBind
      · exact vaultCapNav_eq_of_acct_data_eq hPPv hLkA (congrArg ChainAcct.data hEq)
      · exact vaultCapNav_eq_of_matcherBind hPPv hLkA hBind
    exact ⟨⟨vaultLive_of_open_and_liveAt hLiveAt' hOpen', hOpen', hPin'⟩,
      ⟨preRec, hR', rfl, rfl, hRec'⟩, Nat.le_refl _, Or.inl ⟨rfl, hTotEq ▸ hNavEq ▸ Nat.le_refl _⟩⟩
  | vaultTakeover pvMetas pvSg pvIx pvCpi tPv bPv hPvK0 hPvK2 hPvK9 hw0 hPflROPv hRecROPv pvRun
      hHdr0 hData104 hMag0 hTotSame coreMetas coreSg coreIx cpi postCore _ coreBounds policy _ _ _ _
      hNotVictim coreRun =>
    have hPinPv := vaultConfigPinned_of_slot0_unchanged bPv (by decide) hPvK0 hw0 hHdr0 hData104 hLive
    obtain ⟨prePfl, hPflLk, _, _, _⟩ := hLive.1.2.1
    have hPPv := (receipt_readOnly_frame c pvMetas pvSg tPv hPflROPv).trans hPflLk
    have hRPv := (receipt_readOnly_frame c pvMetas pvSg tPv hRecROPv).trans hRecLk
    have hOpenPv := openPortfolio_of_owner_data hLive.2.1 hPflLk hPPv rfl rfl
    obtain ⟨hRecPv, _, _⟩ := hRec.of_owner_data_eq hRecLk hRPv rfl rfl
    obtain ⟨⟨after, hLkA, hDelta⟩, hFor⟩ := core_liquidate_takeover_keeper_delta hOpenPv hPPv
      coreBounds policy cfg.hProgNeSpl coreRun hNotVictim
    have hOpen' := hDelta.elim
      (fun ⟨hO, hD⟩ => openPortfolio_of_owner_data hOpenPv hPPv hLkA hO hD) (·.preserves_open.1)
    have hTotNat := TypedVaultLpVaultLink.vault_slot0_pre_totalShares bPv (by decide) hPvK0 hw0.1
      (vaultLiveBound_to_vaultLiveAt hLive)
    obtain ⟨hLiveAtPv, hTotPv⟩ :=
      TypedVaultLpVaultLink.vault_slot0_commit_readback bPv (by decide) hPvK0 hw0 hHdr0
        (vaultLiveBound_to_vaultLiveAt hLive) hMag0 hTotSame (hTotNat.symm ▸ hLive.1.2.2)
    obtain ⟨⟨vaPv, hvaPv, vOwnPv, _, _⟩, _⟩ := id hLiveAtPv
    obtain ⟨va', hva', _, hVData'⟩ := hFor cfg.vaultKey vaPv hvaPv
      (vOwnPv.symm ▸ cfg.hVaultNeCore) (vOwnPv.symm ▸ cfg.hVaultNeSpl) (vOwnPv.symm ▸ cfg.hVaultNe2022)
    have hPin' := vaultConfigPinned_of_acct_data_eq hPinPv hvaPv hva' hVData'
    obtain ⟨hLiveAt', _⟩ := vault_eq_of_foreign hLiveAtPv (fun fk fa hFk hOwn =>
      hFor fk fa hFk (hOwn.symm ▸ cfg.hVaultNeCore) (hOwn.symm ▸ cfg.hVaultNeSpl)
        (hOwn.symm ▸ cfg.hVaultNe2022))
    obtain ⟨r, hr, rOwn, _⟩ := id hRecPv.1
    cases Option.some.inj (hr.symm.trans hRPv)
    obtain ⟨postRec, hR', hROwn, hRData⟩ := hFor rKey preRec hRPv
      (rOwn.symm ▸ cfg.hVaultNeCore) (rOwn.symm ▸ cfg.hVaultNeSpl) (rOwn.symm ▸ cfg.hVaultNe2022)
    obtain ⟨hRec', _, _⟩ := hRecPv.of_owner_data_eq hRPv hR' hROwn hRData
    have hTotEq := (vaultTotalShares_eq_of_data hvaPv hva' hVData').trans (hTotPv.trans hTotNat)
    exact ⟨⟨vaultLive_of_open_and_liveAt hLiveAt' hOpen', hOpen', hPin'⟩,
      ⟨postRec, hR', hROwn, hRData, hRec'⟩, Nat.le_refl _, Or.inr ⟨rfl, hTotEq⟩⟩
  | coreOracleAmmFill metas sg ix cpi post absent bounds policy _ _ coreRun _ _ _ _ _
      hVaultRO hRecRO =>
    obtain ⟨prePfl, hPflLk, _, _, _⟩ := hLive.1.2.1
    obtain ⟨_, hP', hDelta⟩ := open_tradeWithMatcher_delta hLive.2.1 hPflLk absent bounds policy coreRun
    have hOpen' := (openPortfolioRuleDelta_preserves_owner hDelta).2.2 hLive.2.1 hPflLk hP'
    have hVEq := receipt_readOnly_frame c metas sg post hVaultRO
    have hREq := receipt_readOnly_frame c metas sg post hRecRO
    obtain ⟨va, hva, _, _, _⟩ := hLive.1.1
    obtain ⟨hLiveAt', hTotEq⟩ :=
      (vaultLiveBound_to_vaultLiveAt hLive).of_owner_data_eq hva (hVEq.trans hva) rfl rfl
    exact ⟨⟨vaultLive_of_open_and_liveAt hLiveAt' hOpen', hOpen',
      vaultConfigPinned_of_accts_eq hLive.2.2 hVEq⟩,
      ⟨preRec, hREq.trans hRecLk, rfl, rfl,
        (hRec.of_owner_data_eq hRecLk (hREq.trans hRecLk) rfl rfl).1⟩,
      Nat.le_refl _, Or.inr ⟨rfl, hTotEq⟩⟩
  | coreDispatchNonOwner metas sg ix cpi bounds policy h22 scope hVaultRO hRecRO =>
    let c' := executeChainTxnWithCpi c cfg.w.progId Core.dispatch metas sg ix cpi
    obtain ⟨prePfl, hPflLk, _, _, _⟩ := hLive.1.2.1
    have hOpen' : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey := by
      rcases scope with absent | readonly
      · dsimp only [c', executeChainTxnWithCpi]
        cases run : Core.dispatch ACC_MEM_LO
            (serializeTxWithCpi c metas sg ix cfg.w.progId cpi) with
        | err _ _ => exact hLive.2.1
        | ok _ post =>
          exact (TypedOpenOwnerScopedHistory.open_core_dispatch_delta hLive.2.1 hPflLk
            absent bounds policy h22 run).choose_spec.2.2
      · obtain ⟨after, committed, same⟩ :=
          openPortfolio_readonly_delta readonly hPflLk (pid := cfg.w.progId) (ix := ix) (cpi := cpi)
        exact openPortfolio_of_owner_data hLive.2.1 hPflLk committed
          (congrArg ChainAcct.owner same) (congrArg ChainAcct.data same)
    have hVEq := TypedQueueNiMath.executeChainTxnWithCpi_readOnly_eq c cfg.w.progId
      Core.dispatch metas sg ix cpi hVaultRO
    have hREq := TypedQueueNiMath.executeChainTxnWithCpi_readOnly_eq c cfg.w.progId
      Core.dispatch metas sg ix cpi hRecRO
    obtain ⟨va, hva, _, _, _⟩ := hLive.1.1
    obtain ⟨hLiveAt', hTotEq⟩ :=
      (vaultLiveBound_to_vaultLiveAt hLive).of_owner_data_eq hva (hVEq.trans hva) rfl rfl
    exact ⟨⟨vaultLive_of_open_and_liveAt hLiveAt' hOpen', hOpen',
      vaultConfigPinned_of_accts_eq hLive.2.2 hVEq⟩,
      ⟨preRec, hREq.trans hRecLk, rfl, rfl,
        (hRec.of_owner_data_eq hRecLk (hREq.trans hRecLk) rfl rfl).1⟩,
      executeChainTxnWithCpi_slot_eq c cfg.w.progId Core.dispatch metas sg ix cpi ▸ Nat.le_refl _,
      Or.inr ⟨rfl, hTotEq⟩⟩
  | vaultDispatchRO metas sg ix hCpi bounds env hVaultRO hPflRO hRecRO =>
    have hVEq := TypedQueueNiMath.executeChainTxnWithCpi_readOnly_eq c cfg.vaultProgId
      PercolatorVault.dispatch metas sg ix hCpi hVaultRO
    have hPEq := TypedQueueNiMath.executeChainTxnWithCpi_readOnly_eq c cfg.vaultProgId
      PercolatorVault.dispatch metas sg ix hCpi hPflRO
    have hTotEq := vaultTotalShares_eq_of_accts hVEq
    obtain ⟨hL', hR', hSl', _⟩ := step_of_vaultLp_sameShares
      (.vaultDispatchRO metas sg ix hCpi bounds env hVaultRO hPflRO hRecRO)
      hLive hRec hRecLk (vaultConfigPinned_of_accts_eq hLive.2.2 hVEq)
      (executeChainTxnWithCpi_slot_eq c cfg.vaultProgId PercolatorVault.dispatch metas sg ix hCpi ▸
        Nat.le_refl _) hTotEq
    exact ⟨hL', hR', hSl', Or.inl ⟨rfl, hTotEq ▸ vaultCapNav_eq_of_accts hPEq ▸ Nat.le_refl _⟩⟩
  | vaultInitPflCpi metas sg ix post bounds coreRun =>
    obtain ⟨prePfl, hPflLk, _, _, _⟩ := hLive.1.2.1
    obtain ⟨hP', _, hFor⟩ := core_initPortfolio_signed_stutter hLive.2.1 hPflLk bounds coreRun
    obtain ⟨va, hva, _, _, vMag⟩ := hLive.1.1
    have hV' := hFor cfg.vaultKey va hva (vMag.symm ▸ by decide)
    have hTotEq := vaultTotalShares_eq_of_data hva hV' rfl
    obtain ⟨hL', hR', hSl', _⟩ := step_of_vaultLp_sameShares
      (.vaultInitPflCpi metas sg ix post bounds coreRun) hLive hRec hRecLk
      (vaultConfigPinned_of_acct_data_eq hLive.2.2 hva hV' rfl) (Nat.le_refl _) hTotEq
    exact ⟨hL', hR', hSl', Or.inl ⟨rfl,
      hTotEq ▸ vaultCapNav_eq_of_acct_data_eq hPflLk hP' rfl ▸ Nat.le_refl _⟩⟩
  | insRewCoreCpi op hOp metas sg ix post bounds _ coreRun =>
    obtain ⟨prePfl, hPflLk, _, _, _⟩ := hLive.1.2.1
    obtain ⟨⟨afterP, hP', _, hPData'⟩, _, hFor⟩ :=
      core_ins_rew_cpi_stutter cfg.hProgNeSpl hOp hLive.2.1 hPflLk bounds coreRun
    obtain ⟨va, hva, vOwn, _, _⟩ := hLive.1.1
    obtain ⟨va', hV', _, hVData'⟩ :=
      hFor cfg.vaultProgId cfg.vaultKey va cfg.hVaultNeCore cfg.hVaultNeSpl cfg.hVaultNe2022 hva vOwn
    have hPin' := vaultConfigPinned_of_acct_data_eq hLive.2.2 hva hV' hVData'
    have hTotEq := vaultTotalShares_eq_of_data hva hV' hVData'
    have hNavEq := vaultCapNav_eq_of_acct_data_eq hPflLk hP' hPData'
    obtain ⟨hL', hR', hSl', _⟩ := step_of_vaultLp_sameShares
      (.insRewCoreCpi op hOp metas sg ix post bounds coreRun)
      hLive hRec hRecLk hPin' (Nat.le_refl _) hTotEq
    exact ⟨hL', hR', hSl', Or.inl ⟨rfl, hTotEq ▸ hNavEq ▸ Nat.le_refl _⟩⟩
  | externalTx extProg neCore neVault isOffCurve isProgPda allowedSigners run =>
    obtain ⟨prePfl, hPflLk, pOwn, _, _⟩ := hLive.1.2.1
    obtain ⟨va, hva, vOwn, _, _⟩ := hLive.1.1
    obtain ⟨_, _, hV'⟩ := run.ownerRule cfg.vaultKey va hva (vOwn.symm ▸ neVault.symm)
    obtain ⟨_, _, hP'⟩ := run.ownerRule cfg.lpPflKey prePfl hPflLk (pOwn.symm ▸ neCore.symm)
    have hTotEq := vaultTotalShares_eq_of_data hva hV' rfl
    obtain ⟨hL', hR', hSl', _⟩ := step_of_vaultLp_sameShares
      (.externalTx extProg neCore neVault isOffCurve isProgPda allowedSigners run) hLive hRec hRecLk
      (vaultConfigPinned_of_acct_data_eq hLive.2.2 hva hV' rfl) run.slotMono hTotEq
    exact ⟨hL', hR', hSl', Or.inl ⟨rfl,
      hTotEq ▸ vaultCapNav_eq_of_acct_data_eq hPflLk hP' rfl ▸ Nat.le_refl _⟩⟩
  | slotTick hSlot hAccts =>
    have hTotEq := vaultTotalShares_eq_of_accts (congrFun hAccts cfg.vaultKey)
    obtain ⟨hL', hR', hSl', _⟩ := step_of_vaultLp_sameShares
      (.tick hSlot hAccts) hLive hRec hRecLk
      (vaultConfigPinned_of_accts_eq hLive.2.2 (congrFun hAccts cfg.vaultKey)) hSlot hTotEq
    exact ⟨hL', hR', hSl', Or.inl ⟨rfl,
      hTotEq ▸ vaultCapNav_eq_of_accts (congrFun hAccts cfg.lpPflKey) ▸ Nat.le_refl _⟩⟩

#print axioms compiledVaultLiveQueueStep_preserves

end Percolator.Verify.TypedVaultQueueLiveStepProof

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueLiveStepProof."
