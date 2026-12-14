import Percolator.Verify.TypedBufDelayedExitEndToEnd
import Percolator.Verify.TypedGenesisViewBacking
import LeanSVM.Verify.Hygiene

/-!
# Genesis-Backed Buffer Delayed Exit Across Other-Users Trace (Issue #167)

Kind-1 (`poolKind = 1`, bankruptcy-buffer pool) counterpart of
`ins_delayed_exit_from_genesis_other_users` with ZERO `InsCrossTxSync`:
discharges `CorePoolBacking 1` from clean `InitDex` genesis + `VaultScopedTrace`, AND
discharges `DelayedReady` + exact SPL payout floor `payout ≥ floor(burn * exitCap / req)`
(and `payout = exitCap` on full burn) from `#134`'s `CompiledInsBufQueueTrace` whenever
`b.nav.buffer.cumCharged = a.nav.buffer.cumCharged` (no bankruptcy charges during the delay).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedBufDelayedExitGenesis

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedInsQueueNiTrace Percolator.Verify.TypedInsRequestCloseExists
open Percolator.Verify.TypedInsWithdrawExists
open Percolator.Verify.TypedCoreCpiDischarge Percolator.Verify.TypedGenesisNonFlatBacking
open Percolator.Verify.TypedGenesisViewBacking Percolator.Verify.TypedInsDelayedExitBridge
open Percolator.Verify.TypedBufDelayedExitEndToEnd

/-- **Headline (`buf_delayed_exit_from_genesis_other_users`, ZERO `InsCrossTxSync`):**
    Discharges both `CorePoolBacking 1` from clean `InitDex` genesis and `DelayedReady` + exact
    SPL `payout ≥ floor(burn * exitCap / req)` across arbitrary other-users
    `CompiledInsBufQueueTrace` when no bankruptcy charges hit the buffer during the delay
    (`b.nav.buffer.cumCharged = a.nav.buffer.cumCharged`). -/
theorem buf_delayed_exit_from_genesis_other_users (w : TypedWorld)
    {c0 c1 : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {t : Tracking w} {cPre : Chain} {metasR metasW : List TxAccMeta} {sgR sgW : List Pubkey}
    {ixR ixW : ByteArray} {hCpiR : VerifyCpiHandler}
    {rInsKey rBufKey ownerKey : Pubkey} {a b : Snapshot t} {log : List (Snapshot t × Snapshot t)}
    {genTrace : w.AgaveTrace c1 b.chain} (scope : VaultScopedTrace w genTrace)
    {nR nW : UInt64} {poolR recR ownerR mktR ownerW dexW mktW destW mintW vaultW tokW percW : AccountView}
    {ixSliceR ixSliceW : LeanSVM.ByteSlice} {progIdR progIdW : Ptr} {d vlt : ChainAcct}
    (boundsR : AgaveTxBounds cPre metasR sgR ixR)
    (Hreq : ReqHyps (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) 1 ACC_MEM_LO
      poolR recR ownerR mktR ixSliceR progIdR)
    (hLiveReq : reqLive (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) poolR mktR = true)
    (hpeekR : peekPoolKind ACC_MEM_LO (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) =
      .ok 1 (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR))
    (hIxR : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) =
      .ok (nR, poolR, ixSliceR, progIdR) (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR))
    (hLenR : decide (ixSliceR.len ≥ 1) = true)
    (hopR : (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR).readU8 (ixSliceR.ptr + 0) = 4)
    (hPoolAt0R : (metasR[0]?).map TxAccMeta.key = some t.bufPool)
    (hRecAt1R : (metasR[1]?).map TxAccMeta.key = some rBufKey)
    (hOwnAt2R : (metasR[2]?).map TxAccMeta.key = some ownerKey)
    (hMktAt3R : (metasR[3]?).map TxAccMeta.key = some t.key)
    (hCommitA : ∀ s1, InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) = .ok () s1 →
      a.chain = commitTx cPre metasR sgR s1)
    (trace : CompiledInsBufQueueTrace t rInsKey rBufKey a log b)
    (goodA : a.nav.Good)
    (boundsW : AgaveTxBounds b.chain metasW sgW ixW)
    (hLenW10 : 10 ≤ metasW.length)
    (hPoolAt0W : (metasW[0]'(Nat.lt_of_lt_of_le (by decide) hLenW10)).key = t.bufPool)
    (hRecAt1W : (metasW[1]'(Nat.lt_of_lt_of_le (by decide) hLenW10)).key = rBufKey)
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
      (mktW.dataPtr + MktOff.buffer) = acctMktBuffer b.nav.market)
    (Hw : DelayedReady (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
      (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0)
      (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1) ixSliceW →
      (∀ payout : UInt64,
        payout.toNat = wdPayNat (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
          ixSliceW (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1))
          (acctMktBuffer b.nav.market) →
        CorePoolBacking 1 (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
          dexW mktW vaultW payout) →
      EndToEndPoolHyps 1 (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId)
        ACC_MEM_LO nW (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0)
        (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1) ownerW dexW mktW destW mintW
        vaultW tokW percW progIdW ixSliceW (acctMktBuffer b.nav.market))
    (kindByteW : (serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId).readU8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0) +
        InsPoolOff.poolKind) = 1) :
    let sR := serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR
    let sW := serializeLinkedInsTx b.chain metasW sgW ixW t.moduleId w.progId
    let poolW : AccountView := accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 0
    let recW : AccountView := accPtr ACC_MEM_LO (txAccSpecs b.chain metasW sgW) 1
    let req := (sR.readU64 (ixSliceR.ptr + 1)).toNat
    let burn := (sW.readU64 (ixSliceW.ptr + 1)).toNat
    let b0 := a.nav.buffer.cash
    let s0Sh := a.nav.buffer.totalShares
    let b1 := b.nav.buffer.cash
    let s1Sh := b.nav.buffer.totalShares
    let xCap := req * b0 / s0Sh
    let pay := wdPayNat sW ixSliceW poolW.dataPtr recW.dataPtr (acctMktBuffer b.nav.market)
    ∃ s1 sPost,
      InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 ∧
      a.chain = commitTx cPre metasR sgR s1 ∧
      b.chain.accts rBufKey = a.chain.accts rBufKey ∧
      ProtectedInsReceipt b.chain t.moduleId t.bufPool rBufKey ownerKey
        (sR.readU64 (recR.dataPtr + InsRecOff.shares)).toNat req
        (cPre.slot + sR.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat
        xCap (sR.readU64 (recR.dataPtr + InsRecOff.lastDepositSlot)).toNat ∧
      InsuranceModule.dispatch ACC_MEM_LO sW = .ok () sPost ∧
      sPost.readU64 (poolW.dataPtr + InsPoolOff.totalShares) =
        sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares) - sW.readU64 (ixSliceW.ptr + 1) ∧
      sPost.readU64 (recW.dataPtr + InsRecOff.shares) =
        sW.readU64 (recW.dataPtr + InsRecOff.shares) - sW.readU64 (ixSliceW.ptr + 1) ∧
      proratedClaimPayout burn b1 s1Sh xCap req ≤ pay ∧
      (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 →
        pay = proratedClaimPayout burn b1 s1Sh xCap req) ∧
      (b.nav.buffer.cumCharged = a.nav.buffer.cumCharged →
        burn * xCap / req ≤ pay ∧
        (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 →
          pay = burn * xCap / req) ∧
        (burn = req → xCap ≤ pay ∧
          (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 → pay = xCap))) ∧
      (0 < pay → ∃ payout : UInt64,
        payout.toNat = pay ∧
        splBalance sPost destW = splBalance sW destW + payout ∧
        splBalance sPost vaultW = splBalance sW vaultW - payout ∧
        sPost.readU64 (mktW.dataPtr + MktOff.buffer) =
          sW.readU64 (mktW.dataPtr + MktOff.buffer) - payout) :=
  buf_delayed_exit_end_to_end boundsR Hreq hLiveReq hpeekR hIxR hLenR hopR hPoolAt0R hRecAt1R
    hOwnAt2R hMktAt3R hCommitA trace goodA boundsW hLenW10 hPoolAt0W hRecAt1W
    hNd0W hNd1W hMatured hBurnLeReq hopW
    (fun hDel => Hw hDel fun _ hPay =>
      corePoolBacking_from_genesis w genesis step scope sDex sMkt sVlt
        ⟨b.bound.live, hMktDex⟩ g mktCash hPay)
    kindByteW

#print axioms buf_delayed_exit_from_genesis_other_users

end Percolator.Verify.TypedBufDelayedExitGenesis

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBufDelayedExitGenesis."
