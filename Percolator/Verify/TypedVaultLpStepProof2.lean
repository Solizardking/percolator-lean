import Percolator.Verify.TypedVaultLpStepProof
/-! Per-step proofs for linked `vaultTakeoverCpi` and `vaultSetMatcherCpi` (Issues #131, #150). -/
set_option autoImplicit false
namespace Percolator.Verify.TypedVaultLpStepProof2
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.VaultOps Percolator.Core.SimpleOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedOpenOwnerScopedHistory
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedWithdrawQueueNiAgave
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpVaultGates
open Percolator.Verify.TypedVaultLpVaultLink Percolator.Verify.TypedVaultLpTakeoverLink
open Percolator.Verify.TypedVaultLpCoreFrame Percolator.Verify.TypedVaultLpCoreCpi
open Percolator.Verify.TypedVaultLpTakeoverCert Percolator.Verify.TypedVaultLpTakeoverCore
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultLpStepProof
open Percolator.Verify.TypedVaultLpDeferredCpi

/-- Linked `vaultTakeoverCpi` step proof with derived `cfg.w.Inv` preservation and post-Core
takeover fee & 10% IM entry gates (Issue #150). -/
theorem step_vaultTakeoverCpi_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c : AccountDb} {prePfl preRec : ChainAcct}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 13)
    (hNd : ∀ i : Fin 13, bPv.nonDup i = true)
    (hPvK0 : bPv.key 0 = cfg.vaultKey) (hw0 : TxCommitFrame.WritableSlot bPv 0)
    (pvRun : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
        .ok () tPv)
    {coreMetas : List TxAccMeta} {coreSigners : List Pubkey} {coreIx : ByteArray}
    {cpi : VerifyCpiHandler} {postCore : SvmState}
    (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
    (policy : CpiPolicyAgave cfg.w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation cfg.w.progId cpi)
    (hSig : ExtendedSignerOk cfg.w.isOffCurve cfg.w.allowedSigners cfg.w.allowedInboundPdas coreSigners)
    (hScope : cfg.w.VaultSeedScope .liquidate coreMetas)
    (hCoreLen9 : 9 ≤ coreMetas.length)
    (hNotVictim : ∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
      coreIx cfg.w.progId 7, cfg.lpPflKey ≠ bC.key 2)
    (coreRun : handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId cpi) =
        .ok () postCore)
    (hPostTakeoverGates :
      (∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
          coreIx cfg.w.progId 9,
        ∀ (ammCtx mkt feed : AccountView) (gap : UInt64) (sGap : SvmState),
          pvTakeoverSpotGap ammCtx.dataPtr mkt.dataPtr feed
            ((serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId
              deferredCoreCpiHandler).readU64 (mkt.dataPtr + MktOff.marketId))
            (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
              .ok gap sGap →
          ∃ preRaw postFee sFee,
            pvLegRawByMid (bPv.dataPtr 4)
              ((serializeTx c pvMetas pvSigners pvIx cfg.vaultProgId).readU64
                (bPv.dataPtr 3 + MktOff.marketId)) 0
              (serializeTx c pvMetas pvSigners pvIx cfg.vaultProgId) =
                .ok preRaw (serializeTx c pvMetas pvSigners pvIx cfg.vaultProgId) ∧
            pvCheckTakeoverFee (bC.slotPtr 3) (bC.dataPtr 2)
              (postCore.readU64 (bC.dataPtr 1 + MktOff.marketId)) gap
              ((serializeTx c pvMetas pvSigners pvIx cfg.vaultProgId).readU64 (bPv.dataPtr 5 + 64))
              preRaw postCore = .ok postFee sFee) ∧
      (∀ postPfl,
        (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore).accts cfg.lpPflKey =
          some postPfl →
        (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 10))
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) :
    let c' := commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore
    (∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey ∧
      VaultLpPortfolioDelta cfg .marketOrTakeover c c' prePfl postPfl) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    (∃ postRec, c'.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) ∧
    (cfg.w.Inv c → cfg.w.Inv c') := by
  obtain ⟨hLivePv, hTotPv, hOtherPv, _⟩ := pv_takeover_commit_frame bPv hNd hPvK0 hw0 hLive pvRun
  have hInvPres : cfg.w.Inv c →
      cfg.w.Inv (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore) :=
    fun hInv => vault_takeover_cpi_preserves_world_inv bPv hNd hPvK0 hw0 hLive pvRun hInv
      coreBounds policy h22 hSig hScope coreRun
  have hPPv := (hOtherPv cfg.lpPflKey prePfl hPflLk (lpPfl_ne_vaultKey hOpen hPflLk hLive)).trans hPflLk
  have hRPv := (hOtherPv otherRecKey preRec hRecLk (otherRec_ne_vaultKey hLive hRec hRecLk)).trans hRecLk
  have hOpenPv := openPortfolio_of_owner_data hOpen hPflLk hPPv rfl rfl
  obtain ⟨hRecPv, hShPv, hPendPv⟩ := hRec.of_owner_data_eq hRecLk hRPv rfl rfl
  obtain ⟨⟨after, hLkA, hDelta⟩, hFor⟩ := core_liquidate_takeover_keeper_delta hOpenPv hPPv
    coreBounds policy cfg.hProgNeSpl coreRun hNotVictim
  obtain ⟨hLive', hTotCore⟩ := vault_eq_of_foreign hLivePv (fun fk fa hFk hOwn =>
    hFor fk fa hFk (hOwn.symm ▸ cfg.hVaultNeCore) (hOwn.symm ▸ cfg.hVaultNeSpl) (hOwn.symm ▸ cfg.hVaultNe2022))
  obtain ⟨r, hr, rOwn, _⟩ := id hRecPv.1
  cases Option.some.inj (hr.symm.trans hRPv)
  obtain ⟨postRec, hR', hROwn, hRData⟩ := hFor otherRecKey preRec hRPv
    (rOwn.symm ▸ cfg.hVaultNeCore) (rOwn.symm ▸ cfg.hVaultNeSpl) (rOwn.symm ▸ cfg.hVaultNe2022)
  obtain ⟨hRec', hSh', hPend'⟩ := hRecPv.of_owner_data_eq hRPv hR' hROwn hRData
  have hSpRoom : 256 ≤ (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId
      deferredCoreCpiHandler).stackSp.toNat := by
    change 256 ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨vault, ammCtx, mkt, _, _, pfl, feed, _, gap, _, _, _, _,
    sGap, _, _, _, _, hMatcherEq, _, _, _, hPaused, _, _, hSpotGap, _, _, _⟩ :=
    takeoverLiquidate_compiled_gates hSpRoom (Nat.le_refl _) pvRun
  let bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId 9 :=
    mkCanonBundle coreBounds hCoreLen9
  obtain ⟨preRaw, postFee, sFee, _, hPostFeeCore⟩ :=
    hPostTakeoverGates.1 bC ammCtx mkt feed gap sGap hSpotGap
  have hGate : VaultTakeoverGateCert after := .mk ACC_MEM_LO _ tPv postCore vault ammCtx mkt pfl
    feed (bC.slotPtr 3) (bC.dataPtr 2) (postCore.readU64 (bC.dataPtr 1 + MktOff.marketId)) gap
    ((serializeTx c pvMetas pvSigners pvIx cfg.vaultProgId).readU64 (bPv.dataPtr 5 + 64))
    preRaw postFee sGap sFee pvRun hPaused hMatcherEq hSpotGap hPostFeeCore
    (hPostTakeoverGates.2 after hLkA)
  have hTotAll := hTotCore.trans hTotPv
  refine ⟨?_, hLive', ⟨postRec, hR', hROwn, hRData, hRec', hSh'.trans hShPv, hPend'.trans hPendPv⟩,
    hInvPres⟩
  rcases hDelta with ⟨hOwnA, hDataA⟩ | hKeeper
  · exact ⟨after, hLkA, openPortfolio_of_owner_data hOpenPv hPPv hLkA hOwnA hDataA,
      .stutter hOwnA hDataA hTotAll⟩
  · exact ⟨after, hLkA, hKeeper.preserves_open.1, .vaultTakeover _ hKeeper hTotAll hInvPres hGate⟩

/-- Linked `vaultSetMatcherCpi` step proof: writable `lpPflKey` allowed under `deferredCoreCpiHandler`,
exact 3-account Core Op 22 linkage. -/
theorem step_vaultSetMatcherCpi_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c : AccountDb} {prePfl preRec : ChainAcct}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 6)
    (pvRun : handleSetVaultMatcher ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
        .ok () tPv)
    {coreMetas : List TxAccMeta} {coreSigners : List Pubkey} {coreIx : ByteArray} {postCore : SvmState}
    (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
    (hCoreK2 : (coreMetas[2]?).map TxAccMeta.key = some (bPv.key 5))
    (coreRun : handleSetPortfolioMatcher ACC_MEM_LO
      (serializeTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId) =
        .ok () postCore)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) :
    let c' := commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore
    (∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey ∧
      VaultLpPortfolioDelta cfg .capitalFlow c c' prePfl postPfl) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    (∃ postRec, c'.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) := by
  have hPvFrame := pv_setMatcher_commit_frame bPv.hB pvRun
  obtain ⟨⟨va, hva, _, _, _⟩, _⟩ := id hLive
  obtain ⟨hLivePv, hTotPv⟩ := hLive.of_owner_data_eq hva ((hPvFrame cfg.vaultKey va hva).trans hva) rfl rfl
  have hPPv := (hPvFrame cfg.lpPflKey prePfl hPflLk).trans hPflLk
  have hRPv := (hPvFrame otherRecKey preRec hRecLk).trans hRecLk
  have hOpenPv := openPortfolio_of_owner_data hOpen hPflLk hPPv rfl rfl
  obtain ⟨hRecPv, hShPv, hPendPv⟩ := hRec.of_owner_data_eq hRecLk hRPv rfl rfl
  obtain ⟨after, hLkA, hPflRes, hOpen', hFor⟩ :=
    core_setPortfolioMatcher_signed_delta hOpenPv hPPv coreBounds coreRun
  obtain ⟨hLive', hTotCore⟩ := vault_eq_of_foreign hLivePv (fun fk fa hFk hOwn =>
    ⟨fa, hFor cfg.vaultProgId fk fa cfg.hVaultNeCore hFk hOwn, rfl, rfl⟩)
  obtain ⟨r, hr, rOwn, _⟩ := id hRecPv.1
  cases Option.some.inj (hr.symm.trans hRPv)
  have hR' := hFor cfg.vaultProgId otherRecKey preRec cfg.hVaultNeCore hRPv rOwn
  obtain ⟨hRec', hSh', hPend'⟩ := hRecPv.of_owner_data_eq hRPv hR' rfl rfl
  obtain ⟨_, vault, payer, vaultPfl, vaultAuthPda, percProg, mc, _, _, _, _, _, _, _, _, _, _,
    _, _, hWasZero, _, hMcSize, hMcMagic, _⟩ := setVaultMatcher_compiled_one_shot_gates pvRun
  have hGate : VaultSetMatcherGateCert :=
    .mk ACC_MEM_LO _ tPv vault payer vaultPfl vaultAuthPda percProg mc pvRun hWasZero hMcSize hMcMagic
  have hTotAll := hTotCore.trans hTotPv
  refine ⟨?_, hLive', preRec, hR', rfl, rfl, hRec', hSh'.trans hShPv, hPend'.trans hPendPv⟩
  rcases hPflRes with hEqA | hBind
  · exact ⟨after, hLkA, hOpen',
      .stutter (congrArg ChainAcct.owner hEqA) (congrArg ChainAcct.data hEqA) hTotAll⟩
  · exact ⟨after, hLkA, hOpen', .vaultSetMatcher (bPv.key 5)
      (by simpa only [hCoreK2, Option.getD_some] using hBind) hTotAll hGate⟩

#print axioms step_vaultTakeoverCpi_ni
#print axioms step_vaultSetMatcherCpi_ni

end Percolator.Verify.TypedVaultLpStepProof2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpStepProof2."
