import Percolator.Verify.TypedInsResolvedExitEndToEnd
import Percolator.Verify.TypedGenesisViewBacking
import LeanSVM.Verify.Hygiene

/-!
# Genesis-Backed Resolved-Market Insurance Delayed Exit (Issue #163)

Discharges `CorePoolBacking` from clean `InitDex` genesis + `VaultScopedTrace` on top of
`ins_resolved_delayed_exit_end_to_end`, closing the `STATUS_RESOLVED` gap in
`TypedInsDelayedExitGenesis` with ZERO `actB`, ZERO assumed `InsPoolTrace`, ZERO assumed
`MarketDebtHistory`, and ZERO `InsCrossTxSync`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitGenesis

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.TypedAccounts Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedInsQueueNiTrace
open Percolator.Verify.TypedInsRequestCloseExists Percolator.Verify.TypedInsWithdrawExists
open Percolator.Verify.TypedCoreCpiDischarge Percolator.Verify.TypedGenesisReachable
open Percolator.Verify.TypedGenesisNonFlatBacking Percolator.Verify.TypedGenesisViewBacking
open Percolator.Verify.TypedResolveDebtBase Percolator.Verify.TypedResolveDebtSteps
open Percolator.Verify.TypedInsDelayedExitBridge
open Percolator.Verify.TypedInsResolvedExitEndToEnd
open Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedAdlSafety

/-- **Headline 1B (`ins_resolved_delayed_exit_from_genesis`):**
    Genesis-backed resolved-market delayed exit discharging `CorePoolBacking` from clean
    `InitDex` genesis + `VaultScopedTrace`, alongside derived `InsPoolTrace` and derived
    `DebtChainTrace` bad-debt bounds. -/
theorem ins_resolved_delayed_exit_from_genesis (w : TypedWorld)
    {c0 c1 : AccountDb} {initSigners : List Pubkey} {mintKey payer : Pubkey}
    {debtLog : List DebtStepRec} {t : Tracking w}
    {cPre : Chain} {metasR metasRes metasW : List TxAccMeta} {sgR sgRes sgW : List Pubkey}
    {ixR ixRes ixW : ByteArray} {hCpiR : VerifyCpiHandler}
    {rInsKey rBufKey ownerKey : Pubkey} {a pre postRes b : Snapshot t}
    {preLog postLog : List (Snapshot t × Snapshot t)} {sRes : SvmState}
    {genTrace : w.AgaveTrace c1 b.chain} (scope : VaultScopedTrace w genTrace)
    {nR nRes nW : UInt64} {firstRes : AccountView}
    {poolR recR ownerR mktR ownerW dexW mktW destW mintW vaultW tokW percW : AccountView}
    {ixSliceR sliceRes ixSliceW : LeanSVM.ByteSlice} {progIdR progRes progIdW : Ptr}
    {d vlt : ChainAcct}
    (genesis : CleanGenesis w c0 mintKey payer)
    (initStep : InitDexStep w c0 initSigners mintKey payer c1)
    (boundsR : AgaveTxBounds cPre metasR sgR ixR)
    (Hreq : ReqHyps (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) 0 ACC_MEM_LO
      poolR recR ownerR mktR ixSliceR progIdR)
    (hLiveReq : reqLive (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) poolR mktR = true)
    (hpeekR : peekPoolKind ACC_MEM_LO (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) =
      .ok 0 (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR))
    (hIxR : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) =
      .ok (nR, poolR, ixSliceR, progIdR) (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR))
    (hLenR : decide (ixSliceR.len ≥ 1) = true)
    (hopR : (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR).readU8 (ixSliceR.ptr + 0) = 4)
    (hPoolAt0R : (metasR[0]?).map TxAccMeta.key = some t.insPool)
    (hRecAt1R : (metasR[1]?).map TxAccMeta.key = some rInsKey)
    (hOwnAt2R : (metasR[2]?).map TxAccMeta.key = some ownerKey)
    (hMktAt3R : (metasR[3]?).map TxAccMeta.key = some t.key)
    (hCommitA : ∀ s1, InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) = .ok () s1 →
      a.chain = commitTx cPre metasR sgR s1)
    (goodA : a.nav.Good)
    (actA : acctMktStatus a.nav.market ≠ STATUS_RESOLVED)
    (preTrace : CompiledInsBufQueueTrace t rInsKey rBufKey a preLog pre)
    (actPre : acctMktStatus pre.nav.market ≠ STATUS_RESOLVED)
    (debtTr : DebtChainTrace w debtLog c1 pre.chain)
    (boundsRes : AgaveTxBounds pre.chain metasRes sgRes ixRes)
    (parseRes : LeanSVM.Input.parseIxOnly ACC_MEM_LO
      (serializeTx pre.chain metasRes sgRes ixRes w.progId) =
      .ok (nRes, firstRes, sliceRes, progRes)
        (serializeTx pre.chain metasRes sgRes ixRes w.progId))
    (lenRes : 1 ≤ sliceRes.len.toNat)
    (opRes : (serializeTx pre.chain metasRes sgRes ixRes w.progId).readU8 sliceRes.ptr = 16)
    (runRes : Core.dispatch ACC_MEM_LO (serializeTx pre.chain metasRes sgRes ixRes w.progId) =
      .ok () sRes)
    (hMktAt1Res : (metasRes[1]?).map TxAccMeta.key = some t.key)
    (hCommitRes : postRes.chain = commitTx pre.chain metasRes sgRes sRes)
    (postTrace : CompiledInsBufQueueTrace t rInsKey rBufKey postRes postLog b)
    (boundsW : AgaveTxBounds b.chain metasW sgW ixW) (hLenW10 : 10 ≤ metasW.length)
    (hPoolAt0W : (metasW[0]'(Nat.lt_of_lt_of_le (by decide) hLenW10)).key = t.insPool)
    (hRecAt1W : (metasW[1]'(Nat.lt_of_lt_of_le (by decide) hLenW10)).key = rInsKey)
    (hNd0W : ((txAccSpecs b.chain metasW sgW)[0]'(txAccSpecs_length b.chain metasW sgW ▸
      Nat.lt_of_lt_of_le (by decide) hLenW10)).isDup = false)
    (hNd1W : ((txAccSpecs b.chain metasW sgW)[1]'(txAccSpecs_length b.chain metasW sgW ▸
      Nat.lt_of_lt_of_le (by decide) hLenW10)).isDup = false)
    (hMatured : (cPre.slot + (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR).readU64
      (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat ≤ b.chain.slot.toNat)
    (hBurnLeReq : ((serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId).readU64
      (ixSliceW.ptr + 1)).toNat ≤
      ((serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR).readU64 (ixSliceR.ptr + 1)).toNat)
    (hopW : (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId).readU8
      (ixSliceW.ptr + 0) = 2)
    (sDex : AcctViewSync b.chain (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
      dexW w.dexKey d)
    (sMkt : AcctViewSync b.chain (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
      mktW t.key b.nav.market)
    (sVlt : AcctViewSync b.chain (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
      vaultW w.vaultKey vlt)
    (hMktDex : (mktOf b.nav.market).dex = w.dexKey)
    (g : WdGuards (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
      (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0)
      (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1)
      ownerW dexW mktW destW mintW vaultW tokW percW progIdW ixSliceW)
    (mktCash : (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId).readU64
      (mktW.dataPtr + MktOff.insurance) = acctMktInsurance b.nav.market)
    (Hw : DelayedReady (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
      (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0)
      (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1) ixSliceW →
      (∀ payout : UInt64,
        payout.toNat = wdPayNat (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
          ixSliceW (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1))
          (acctMktInsurance b.nav.market) →
        CorePoolBacking 0 (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
          dexW mktW vaultW payout) →
      EndToEndPoolHyps 0 (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
        ACC_MEM_LO nW (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0)
        (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1) ownerW dexW mktW destW mintW
        vaultW tokW percW progIdW ixSliceW (acctMktInsurance b.nav.market))
    (kindByteW : (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId).readU8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0) +
        InsPoolOff.poolKind) = 0) :
    let sR := serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR
    let sW := serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId
    let poolW : AccountView := accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0
    let recW : AccountView := accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1
    let req := (sR.readU64 (ixSliceR.ptr + 1)).toNat
    let burn := (sW.readU64 (ixSliceW.ptr + 1)).toNat
    let i0 := (acctMktInsurance a.nav.market).toNat
    let f0 := (acctMktInsFronted a.nav.market).toNat
    let s0Sh := a.nav.insuranceShares
    let sPre := pre.nav.insuranceShares
    let i1 := (acctMktInsurance b.nav.market).toNat
    let s1Sh := b.nav.insuranceShares
    let xCap := req * (i0 + f0) / s0Sh
    let pay := wdPayNat sW ixSliceW poolW.dataPtr recW.dataPtr (acctMktInsurance b.nav.market)
    ∃ s1 sPost,
      InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 ∧
      a.chain = commitTx cPre metasR sgR s1 ∧
      ProtectedInsReceipt b.chain t.moduleId t.insPool rInsKey ownerKey
        (sR.readU64 (recR.dataPtr + InsRecOff.shares)).toNat req
        (cPre.slot + sR.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat
        xCap (sR.readU64 (recR.dataPtr + InsRecOff.lastDepositSlot)).toNat ∧
      acctMktStatus b.nav.market = STATUS_RESOLVED ∧
      acctMktInsFronted b.nav.market = 0 ∧
      0 < sPre ∧
      InsuranceModule.dispatch ACC_MEM_LO sW = .ok () sPost ∧
      sPost.readU64 (poolW.dataPtr + InsPoolOff.totalShares) =
        sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares) - sW.readU64 (ixSliceW.ptr + 1) ∧
      sPost.readU64 (recW.dataPtr + InsRecOff.shares) =
        sW.readU64 (recW.dataPtr + InsRecOff.shares) - sW.readU64 (ixSliceW.ptr + 1) ∧
      proratedClaimPayout burn i1 s1Sh xCap req ≤ pay ∧
      (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 →
        pay = proratedClaimPayout burn i1 s1Sh xCap req) ∧
      burn * xCap / req - ceilDivN (burn * traceTotalDebt debtLog t.key) sPre ≤ pay ∧
      (burn = req → xCap - ceilDivN (burn * traceTotalDebt debtLog t.key) sPre ≤ pay) ∧
      ((∀ r ∈ debtLog, AllActiveNoSatLoss w.progId r.pre) →
        burn * xCap / req - ceilDivN (burn * traceUncoveredDebt debtLog t.key) sPre ≤ pay ∧
        (burn = req → xCap - ceilDivN (burn * traceUncoveredDebt debtLog t.key) sPre ≤ pay) ∧
        (traceUncoveredDebt debtLog t.key = 0 →
          burn * xCap / req ≤ pay ∧ (burn = req → xCap ≤ pay))) ∧
      (0 < pay → ∃ payout : UInt64,
        payout.toNat = pay ∧
        splBalance sPost destW = splBalance sW destW + payout ∧
        splBalance sPost vaultW = splBalance sW vaultW - payout ∧
        sPost.readU64 (mktW.dataPtr + MktOff.insurance) =
          sW.readU64 (mktW.dataPtr + MktOff.insurance) - payout ∧
        (∃ destAcct,
          (commitTx b.chain metasW sgW sPost).accts (metasW[5]'(by omega)).key = some destAcct ∧
          (72 ≤ destAcct.data.size →
            byteArrayReadU64 destAcct.data 64 = splBalance sW destW + payout)) ∧
        (∃ vaultAcct,
          (commitTx b.chain metasW sgW sPost).accts (metasW[7]'(by omega)).key = some vaultAcct ∧
          (72 ≤ vaultAcct.data.size →
            byteArrayReadU64 vaultAcct.data 64 = splBalance sW vaultW - payout))) :=
  ins_resolved_delayed_exit_end_to_end w genesis initStep boundsR Hreq hLiveReq hpeekR hIxR hLenR
    hopR hPoolAt0R hRecAt1R hOwnAt2R hMktAt3R hCommitA goodA actA preTrace actPre debtTr
    boundsRes parseRes lenRes opRes runRes hMktAt1Res hCommitRes postTrace boundsW hLenW10
    hPoolAt0W hRecAt1W hNd0W hNd1W hMatured hBurnLeReq hopW
    (fun hDel => Hw hDel fun _ hPay =>
      corePoolBacking_from_genesis w genesis initStep scope sDex sMkt sVlt
        ⟨b.bound.live, hMktDex⟩ g mktCash hPay)
    kindByteW

#print axioms ins_resolved_delayed_exit_from_genesis

end Percolator.Verify.TypedInsResolvedExitGenesis

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitGenesis."
