import Percolator.Verify.TypedVaultLpStepProof
import Percolator.Verify.TypedVaultLpTakeoverAuth
import Percolator.Verify.TypedVaultQueueCpiTakeover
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
open Percolator.Verify.TypedVaultLpDeferredCpi Percolator.Verify.TypedVaultLpTakeoverAuth
open Percolator.Verify.TypedVaultQueueLiveMath Percolator.Verify.TypedVaultQueueCpiTakeover
open Percolator.Verify.TypedVaultQueueCpiTakeoverPre

/-- Authentic linked-CPI `vaultTakeoverCpi` step proof: single atomic `PercolatorVault.dispatch`
Op 4 under `vaultLinkedPre` deriving `VaultTakeoverGateCert` (paused AMM, matched ctx, spot gap,
Op 12 liquidation CPI, fee check, conditional Op 6 sweep, 10% IM entry cap), `OpenPortfolioAt`,
`VaultLiveAt`, share-supply preservation, and receipt NI with ZERO assumed `hPostTakeoverGates`. -/
theorem step_vaultTakeoverCpi_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c : AccountDb} {prePfl preRec : ChainAcct}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 13)
    (hIx : 0 < pvIx.size) (hOp : byteArrayRead pvIx 0 = 4)
    (hPvK0 : bPv.key 0 = cfg.vaultKey) (hPvK9 : bPv.key 9 = cfg.lpPflKey)
    (hPvK11 : bPv.key 11 = cfg.w.progId)
    (hw9 : metaIsWritable pvMetas cfg.lpPflKey = true)
    (hRecRO : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ otherRecKey)
    (hPin : VaultConfigPinned cfg c)
    (pvRun : PercolatorVault.dispatch ACC_MEM_LO (vaultLinkedPre cfg c pvMetas pvSigners pvIx) =
      .ok () tPv)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) :
    let c' := commitTx c pvMetas pvSigners tPv
    (∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey ∧
      VaultLpPortfolioDelta cfg .marketOrTakeover c c' prePfl postPfl) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    (∃ postRec, c'.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) := by
  have hHand := takeover_dispatch_to_handler bPv.hB hIx hOp pvRun
  have hPflMeta : prePfl.owner = cfg.w.progId ∧ prePfl.data.size = PflOff.size.toNat := by
    obtain ⟨pa, ha, live, _, _⟩ := hOpen
    cases Option.some.inj (ha.symm.trans hPflLk)
    exact ⟨live.1, live.2.1⟩
  obtain ⟨postPfl, accs, qty, count, gap, preRaw, trail, bump, sGap, s0, s1, hLkPost,
      hPaused, hMatcherEq, hGapRun, hRawRun, _, hLiqRun, hFeeLe, _, _, _, hImCap⟩ :=
    takeover_authentic_full_refinement bPv hPvK9 hPvK11 hw9 hPflLk hPflMeta.1 hPflMeta.2 hHand
  have hVaultMeta : ∀ m0, pvMetas.head? = some m0 → m0.key = cfg.vaultKey := by
    intro m0 hm0
    cases pvMetas with
    | nil => cases hm0
    | cons m ms =>
      cases Option.some.inj hm0
      exact hPvK0
  have hRecRO' : ∀ m ∈ pvMetas, m.key = otherRecKey → m.isWritable = false := by
    intro m hm hEq
    cases hW : m.isWritable with
    | false => rfl
    | true => exact False.elim (hRecRO m hm hW hEq)
  have hAuth := vault_takeover_dispatch_authentic (cfg := cfg) (linked := [pubkeyToBytes cfg.w.progId])
    (rKey := otherRecKey) bPv.hB hIx hOp hVaultMeta hRecRO'
    ⟨vaultLive_of_open_and_liveAt hLive hOpen, hOpen, hPin⟩
  have hExecEq : TypedVaultQueueNiReadback.executeChainTxnWithLinkedCpi c cfg.vaultProgId
      PercolatorVault.dispatch pvMetas pvSigners pvIx (vaultLinkedCpi cfg)
      [pubkeyToBytes cfg.w.progId] = commitTx c pvMetas pvSigners tPv := by
    unfold TypedVaultQueueNiReadback.executeChainTxnWithLinkedCpi
    dsimp only
    have hEqS : TypedVaultQueueNiReadback.serializeTxWithLinkedCpi c pvMetas pvSigners pvIx
        cfg.vaultProgId (vaultLinkedCpi cfg) [pubkeyToBytes cfg.w.progId] =
        vaultLinkedPre cfg c pvMetas pvSigners pvIx := rfl
    rw [hEqS, pvRun]
  dsimp only at hAuth
  rw [hExecEq] at hAuth
  obtain ⟨hBound', hRecEq, _, hTotEq⟩ := hAuth
  have hR' := hRecEq.trans hRecLk
  obtain ⟨hRec', hSh', hPend'⟩ := hRec.of_owner_data_eq hRecLk hR' rfl rfl
  have hGate : VaultTakeoverGateCert cfg c postPfl :=
    .mk pvMetas pvSigners pvIx _ tPv bPv accs qty count gap preRaw trail bump sGap s0 s1
      rfl hHand hPaused hMatcherEq hGapRun hRawRun hLiqRun hFeeLe hImCap
  exact ⟨⟨postPfl, hLkPost, hBound'.2.1, .vaultTakeover hTotEq.1 hGate⟩,
    vaultLiveBound_to_vaultLiveAt hBound',
    ⟨preRec, hR', rfl, rfl, hRec', hSh', hPend'⟩⟩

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
