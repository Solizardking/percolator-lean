import Percolator.Verify.TypedVaultLpStep
import Percolator.Verify.TypedVaultLpWdAuthGate
/-! Per-step proofs for linked `vaultDepositCpi`, `vaultWithdrawCpi`, and takeover `w.Inv`. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedVaultLpStepProof
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.VaultOps Percolator.Core.SimpleOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedWithdrawQueueNiAgave
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpVaultGates
open Percolator.Verify.TypedVaultLpVaultLink Percolator.Verify.TypedVaultLpDepositLink
open Percolator.Verify.TypedVaultLpWithdrawLink Percolator.Verify.TypedVaultLpTakeoverLink
open Percolator.Verify.TypedVaultLpCoreFrame Percolator.Verify.TypedVaultLpCoreCpi
open Percolator.Verify.TypedVaultLpTakeoverCert Percolator.Verify.TypedVaultLpTakeoverCore
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultLpDeferredCpi
open Percolator.Verify.TypedVaultLpWithdrawPre Percolator.Verify.TypedVaultLpWdAuthGate

theorem openPortfolio_of_owner_data {p d o k : Pubkey} {c c' : AccountDb}
    {before after : ChainAcct}
    (hOpen : OpenPortfolioAt p d o c k) (hPre : c.accts k = some before)
    (hPost : c'.accts k = some after) (hOwn : after.owner = before.owner)
    (hData : after.data = before.data) : OpenPortfolioAt p d o c' k := by
  obtain ⟨a, ha, live, dex, own⟩ := hOpen
  cases Option.some.inj (ha.symm.trans hPre)
  have hPfl : pflOf after = pflOf before := by simp only [pflOf, hData]
  exact ⟨after, hPost, ⟨hOwn.trans live.1, hData ▸ live.2.1, hPfl ▸ live.2.2⟩,
    hPfl ▸ dex, hPfl ▸ own⟩

theorem vault_eq_of_foreign {cfg : VaultLpConfig} {c c' : AccountDb}
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hFor : ∀ fk fa, c.accts fk = some fa → fa.owner = cfg.vaultProgId →
      ∃ fa', c'.accts fk = some fa' ∧ fa'.owner = fa.owner ∧ fa'.data = fa.data) :
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey := by
  obtain ⟨⟨va, hva, vOwn, _, _⟩, _⟩ := id hLive
  obtain ⟨va', hva', hOwn', hData'⟩ := hFor cfg.vaultKey va hva vOwn
  exact hLive.of_owner_data_eq hva hva' hOwn' hData'

theorem otherRec_ne_vaultKey {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey} {c : AccountDb}
    {preRec : ChainAcct}
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) : otherRecKey ≠ cfg.vaultKey := by
  intro hEq
  obtain ⟨⟨va, hva, _, _, vMag⟩, _⟩ := hLive
  obtain ⟨r, hr, _, _, rMag, _⟩ := hRec.1
  rw [hEq] at hRecLk hr
  have h1 : va = preRec := Option.some.inj (hva.symm.trans hRecLk)
  have h2 : r = preRec := Option.some.inj (hr.symm.trans hRecLk)
  rw [h1] at vMag
  rw [h2] at rMag
  exact (by decide : MAGIC_PVAULT ≠ MAGIC_PVREC) (vMag.symm.trans rMag)

theorem lpPfl_ne_vaultKey {cfg : VaultLpConfig} {c : AccountDb} {prePfl : ChainAcct}
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c) : cfg.lpPflKey ≠ cfg.vaultKey := by
  intro hEq
  obtain ⟨a, ha, live, _, _⟩ := hOpen
  obtain ⟨⟨va, hva, vOwn, _, _⟩, _⟩ := hLive
  cases Option.some.inj (ha.symm.trans hPflLk)
  rw [hEq] at hPflLk
  cases Option.some.inj (hva.symm.trans hPflLk)
  exact cfg.hVaultNeCore (vOwn.symm.trans live.1)

/-- Linked `vaultDepositCpi` step proof (writable `lpPflKey` allowed in `pvMetas`, non-vacuous
`hMktCap`, exact 7-account Core Op 6 linkage). -/
theorem step_vaultDepositCpi_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c : AccountDb} {prePfl preRec : ChainAcct}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 10)
    (hNd : ∀ i : Fin 10, bPv.nonDup i = true)
    (hPvK0 : bPv.key 0 = cfg.vaultKey) (hPvK5 : bPv.key 5 = cfg.lpPflKey)
    (hw0 : TxCommitFrame.WritableSlot bPv 0) (hIxLen : 9 ≤ pvIx.size)
    (hRecNe : bPv.key 1 ≠ otherRecKey)
    (hMktCap : ∀ prePfl, c.accts cfg.lpPflKey = some prePfl →
      ((pflOf prePfl).totalIm = 0 → pvMetas.length ≤ 18) ∧ pvMetas.length ≤ 27)
    (pvRun : handleDepositVault ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
        .ok () tPv)
    {coreMetas : List TxAccMeta} {coreSigners : List Pubkey} {coreIx : ByteArray} {postCore : SvmState}
    (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
    (hCoreLink : bPv.key 2 ∈ coreSigners ∧
      TxBuilderAuto.byteArrayReadU8 coreIx 0 = IxOp.depositCollateral ∧
      byteArrayReadU64 coreIx 1 = byteArrayReadU64 pvIx 1 ∧
      ∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
        coreIx cfg.w.progId 7,
        bC.key 0 = bPv.key 4 ∧ bC.key 1 = bPv.key 5 ∧ bC.key 2 = bPv.key 2 ∧
        bC.key 3 = bPv.key 3 ∧ bC.key 4 = bPv.key 6 ∧ bC.key 5 = bPv.key 7 ∧
        bC.key 6 = bPv.key 8)
    (coreRun : handleDepositCollateral ACC_MEM_LO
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
  have hPflSz : prePfl.data.size = PflOff.size.toNat := by
    obtain ⟨a, ha, live, _, _⟩ := hOpen
    cases Option.some.inj (ha.symm.trans hPflLk)
    exact live.2.1
  obtain ⟨mintSh, hMintC, hLivePv, hTotPv, _, hPflPvEq, hOtherPvEq⟩ :=
    pv_deposit_commit_supply_and_nav bPv hNd hPvK0 hPvK5 hw0 hIxLen hLive hPflLk hPflSz
      (hMktCap prePfl hPflLk) pvRun
  have hPPv := hPflPvEq.trans hPflLk
  have hRPv := (hOtherPvEq otherRecKey preRec hRecLk
    (otherRec_ne_vaultKey hLive hRec hRecLk) hRecNe.symm).trans hRecLk
  have hOpenPv := openPortfolio_of_owner_data hOpen hPflLk hPPv rfl rfl
  obtain ⟨hRecPv, hShPv, hPendPv⟩ := hRec.of_owner_data_eq hRecLk hRPv rfl rfl
  obtain ⟨after, hLkA, hPflRes, hOpen', hFor⟩ :=
    core_depositCollateral_signed_delta cfg.hProgNeSpl hOpenPv hPPv coreBounds coreRun
  obtain ⟨hLive', hTotCore⟩ := vault_eq_of_foreign hLivePv (fun fk fa hFk hOwn =>
    hFor cfg.vaultProgId fk fa cfg.hVaultNeCore cfg.hVaultNeSpl cfg.hVaultNe2022 hFk hOwn)
  obtain ⟨r, hr, rOwn, _⟩ := id hRecPv.1
  cases Option.some.inj (hr.symm.trans hRPv)
  obtain ⟨postRec, hR', hROwn, hRData⟩ :=
    hFor cfg.vaultProgId otherRecKey preRec cfg.hVaultNeCore cfg.hVaultNeSpl cfg.hVaultNe2022 hRPv rOwn
  obtain ⟨hRec', hSh', hPend'⟩ := hRecPv.of_owner_data_eq hRPv hR' hROwn hRData
  refine ⟨?_, hLive', postRec, hR', hROwn, hRData, hRec', hSh'.trans hShPv, hPend'.trans hPendPv⟩
  rcases hPflRes with ⟨hNoHit, _⟩ | hPos
  · exact False.elim (hNoHit (fun bC => hPvK5.symm.trans (hCoreLink.2.2.2 bC).2.1.symm))
  · have hLock : (pflOf after).totalLockedMm = (pflOf prePfl).totalLockedMm := by
      simpa only using congrArg PortfolioHeader.totalLockedMm hPos.2.2.2.1
    have hEq : VaultRealizedEquity after = VaultRealizedEquity prePfl + (byteArrayReadU64 pvIx 1).toNat := by
      unfold VaultRealizedEquity
      have hCap := hPos.2.2.2.2.1
      rw [hCoreLink.2.2.1] at hCap
      rw [hLock]
      omega
    exact ⟨after, hLkA, hOpen', .vaultDeposit (byteArrayReadU64 pvIx 1) mintSh
      (hCoreLink.2.2.1 ▸ hPos) hEq hMintC (hTotCore.trans hTotPv)⟩

/-- Authentic linked-CPI `vaultWithdrawCpi` step proof: single atomic `pvWithdrawPreCpi` + `hwCpi`
under `vaultLinkedPre` handling BOTH `payout = 0` and positive-payout Core Op 7 debits with ZERO
`deferredCoreCpiHandler` and ZERO assumed `pvRequireExitGate`. -/
theorem step_vaultWithdrawCpi_ni {cfg : VaultLpConfig} {otherRecKey lpOwner : Pubkey}
    {c : AccountDb} {prePfl preRec : ChainAcct}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray}
    {a : AbstractVaultWithdrawExists.Accs} {payout mk nm : UInt64} {uB2 tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 11)
    (hPvK0 : bPv.key 0 = cfg.vaultKey) (hPvK5 : bPv.key 5 = cfg.lpPflKey)
    (hPvK10 : bPv.key 10 = cfg.w.progId)
    (hWr5 : ∀ m5, pvMetas[5]? = some m5 → m5.isWritable = true)
    (hRecRO : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ otherRecKey)
    (hRoom : 1265 ≤ uB2.stackSp.toNat)
    (hFit : 11 + nm.toNat ≤ pvMetas.length) (hNmLe : nm.toNat ≤ 8)
    (hTrailNd : ∀ j : Fin pvMetas.length, 11 ≤ j.val → j.val < 11 + nm.toNat →
      ((txAccSpecs c pvMetas pvSigners)[j.val]'(by
        rw [txAccSpecs_length]
        exact j.isLt)).isDup = false)
    (hTrailMk : 0 < nm → mk = accPtr ACC_MEM_LO (txAccSpecs c pvMetas pvSigners) 11)
    (hPre : pvWithdrawPreCpi ACC_MEM_LO (vaultLinkedPre cfg c pvMetas pvSigners pvIx) =
      .ok (a, payout, mk, nm) uB2)
    (hCpiRun : AbstractVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () tPv)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) :
    let c' := commitTx c pvMetas pvSigners tPv
    (∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey ∧
      VaultLpPortfolioDelta cfg .capitalFlow c c' prePfl postPfl) ∧
    VaultLiveAt cfg.vaultProgId cfg.vaultKey c' ∧
    (∃ postRec, c'.accts otherRecKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) := by
  have hPflMeta : prePfl.owner = cfg.w.progId ∧ prePfl.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 prePfl.data 0 = MAGIC_PORTFOLIO := by
    obtain ⟨pa, ha, live, _, _⟩ := hOpen
    cases Option.some.inj (ha.symm.trans hPflLk)
    exact ⟨live.1, live.2.1, live.2.2⟩
  have hK0 : (pvMetas[0]?).map TxAccMeta.key = some cfg.vaultKey := by
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) bPv.hLen)]
    exact congrArg some hPvK0
  have hK5 : (pvMetas[5]?).map TxAccMeta.key = some cfg.lpPflKey := by
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) bPv.hLen)]
    exact congrArg some hPvK5
  have hK10 : (pvMetas[10]?).map TxAccMeta.key = some cfg.w.progId := by
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) bPv.hLen)]
    exact congrArg some hPvK10
  obtain ⟨postPfl, hLkPost, hZeroOrDeb, hEqPost, hBurnPos, hBurnLe, hDead, hPayLe, hProRata,
      hTotPost, hGatePos, _, hLive'⟩ :=
    withdraw_authentic_pos_post_gate bPv.hB hK0 hK5 hK10 hWr5 hLive hPflLk
      hPflMeta.1 hPflMeta.2.1 hPflMeta.2.2 hRoom hFit hNmLe hTrailNd hTrailMk hPre hCpiRun
  have hOpen' : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda
      (commitTx c pvMetas pvSigners tPv) cfg.lpPflKey := by
    rcases hZeroOrDeb with ⟨_, hOwnEq, hDataEq⟩ | ⟨_, hDeb⟩
    · exact openPortfolio_of_owner_data hOpen hPflLk hLkPost hOwnEq hDataEq
    · obtain ⟨pa, ha, live, dex, own⟩ := hOpen
      cases Option.some.inj (ha.symm.trans hPflLk)
      have hHdr := hDeb.2.2.2.2.1
      have hMag : byteArrayReadU32 postPfl.data 0 = MAGIC_PORTFOLIO :=
        (congrArg PortfolioHeader.magic hHdr).trans live.2.2
      exact ⟨postPfl, hLkPost, ⟨hDeb.2.2.1.trans live.1, hDeb.2.2.2.1.trans live.2.1, hMag⟩,
        (congrArg PortfolioHeader.dex hHdr).trans dex,
        (congrArg PortfolioHeader.owner hHdr).trans own⟩
  have hGate : VaultWithdrawGateCert cfg c postPfl (byteArrayReadU64 pvIx 1) payout :=
    .mk pvMetas pvSigners pvIx a mk nm uB2 tPv hPre hCpiRun
      (handleWithdrawVault_of_preCpi hPre hCpiRun) rfl hBurnPos hDead
      (if h0 : payout = 0 then Or.inl h0 else Or.inr (hGatePos (by
        have hNe : payout.toNat ≠ 0 := fun hZ => h0 (UInt64.toNat_inj.mp hZ)
        omega)))
  have hR' := (receipt_readOnly_frame c pvMetas pvSigners tPv hRecRO).trans hRecLk
  obtain ⟨hRec', hSh', hPend'⟩ := hRec.of_owner_data_eq hRecLk hR' rfl rfl
  exact ⟨⟨postPfl, hLkPost, hOpen', .vaultWithdraw (byteArrayReadU64 pvIx 1) payout hZeroOrDeb
      hEqPost hBurnLe hPayLe hTotPost hProRata hGate⟩,
    hLive', preRec, hR', rfl, rfl, hRec', hSh', hPend'⟩

/-- Derived end-to-end `cfg.w.Inv` preservation across BOTH outer `handleVaultTakeoverLiquidate`
and inner Core Op 12 `handleLiquidate` (from `cfg.w.Inv c`, ZERO assumed intermediate `hInv`!
Issue #150). -/
theorem vault_takeover_cpi_preserves_world_inv {cfg : VaultLpConfig} {c : AccountDb}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 13)
    (hNd : ∀ i : Fin 13, bPv.nonDup i = true)
    (hPvK0 : bPv.key 0 = cfg.vaultKey) (hw0 : TxCommitFrame.WritableSlot bPv 0)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (pvRun : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
        .ok () tPv)
    {coreMetas : List TxAccMeta} {coreSigners : List Pubkey} {coreIx : ByteArray}
    {cpi : VerifyCpiHandler} {postCore : SvmState}
    (hInv : cfg.w.Inv c)
    (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
    (policy : CpiPolicyAgave cfg.w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation cfg.w.progId cpi)
    (hSig : ExtendedSignerOk cfg.w.isOffCurve cfg.w.allowedSigners cfg.w.allowedInboundPdas coreSigners)
    (hScope : cfg.w.VaultSeedScope .liquidate coreMetas)
    (coreRun : handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId cpi) =
        .ok () postCore) :
    cfg.w.Inv (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore) := by
  have hInvPv := pv_takeover_preserves_world_inv cfg.hVaultNeCore cfg.hVaultNeSpl bPv hNd hPvK0 hw0
    hLive pvRun hInv
  exact (TypedTradeWire2.handleLiquidate_pres cfg.w _ coreMetas coreSigners coreIx cpi postCore
    coreBounds hInvPv policy h22 hSig coreRun hScope).1

#print axioms openPortfolio_of_owner_data
#print axioms vault_eq_of_foreign
#print axioms otherRec_ne_vaultKey
#print axioms lpPfl_ne_vaultKey
#print axioms step_vaultDepositCpi_ni
#print axioms step_vaultWithdrawCpi_ni
#print axioms vault_takeover_cpi_preserves_world_inv

end Percolator.Verify.TypedVaultLpStepProof

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpStepProof."
