import Percolator.Verify.AbstractCoreCpiEndToEnd
import Percolator.Verify.AbstractVaultCpiEndToEnd
import Percolator.Verify.AbstractVaultWithdrawFullM
import Percolator.Verify.AbstractVaultWithdrawSpotSafetyE
import Percolator.Verify.AbstractVaultOpenPay
import Percolator.Verify.TypedInsResolvedExitEndToEnd
import Percolator.Verify.TypedGenesisViewBacking
import LeanSVM.Verify.Hygiene
/-!
Discharged delayed exits for:
1. Flat vault (`mkts = []`, `withdrawDelaySlots > 0`) without assuming `PayContractTrail` (#141).
2. Genesis-backed resolved-market Insurance exit (`ins_resolved_delayed_exit_from_genesis`, #163).
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsAndVaultDelayedExit
section VaultDelayedFlat
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto Percolator Percolator.PercolatorVault
  Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
  Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
  Percolator.Verify.AbstractVaultCpiDischarge
open LeanSVM.AccountView (dataPtr)
structure FlatPaymentHyps (a : Accs) (pay : UInt64) (s : SvmState) : Prop where
  clear : CoreClear a
  percMem : CpiBufAuto.inAccMem a.percProg 88
  room : StackRoom s 2000
  handler : ∃ fb, s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s a.percProg) Core.dispatch fb
  core : CoreVaultCpiPremises s a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg pay
theorem paymentContract_nil {s : SvmState}
    {percProg dex vaultPfl pda destTok mint dexVault tokProg : AccountView} {amount : UInt64}
    (h : CoreVaultWithdrawPaymentContract s percProg dex vaultPfl pda destTok mint dexVault tokProg amount) :
    CoreVaultWithdrawTrailPaymentContract s percProg dex vaultPfl pda destTok mint dexVault tokProg [] amount := h
theorem flat_pay_contract {a : Accs} {pay : UInt64} {s : SvmState} (H : FlatPaymentHyps a pay s) :
    PayContractTrail a [] pay s := by
  intro P fr pl step
  have hi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := H.room.2
    unfold StackStep at step
    omega
  have hpk := (H.clear a.percProg (by simp)).sub ABI.accKeyOffset 32 (by decide)
  have pk : accKey P a.percProg = accKey s a.percProg :=
    CpiBufAuto.readPubkey_outside_writes fr hpk.1 fun x hx hw => hpk.2 x hx hw
  obtain ⟨fb, handler⟩ := H.handler
  have cfg : P.cpiHandler = s.cpiHandler := pl.elim fun _ ⟨_, h⟩ => h ▸ rfl
  exact paymentContract_nil (core_discharges_CoreVaultWithdrawPaymentContract hi H.percMem
    (by rw [cfg, pk, handler]) (corePremises_frame H.core H.clear fr pl))
theorem flat_posPnl_zero {a : Accs} {s : SvmState} (fresh : FreshHyp a s) :
    posPnlFrom a.vaultPfl.dataPtr s 0 = 0 := by
  have go : ∀ (k i : Nat), i + k = 8 → posPnlFrom a.vaultPfl.dataPtr s i = 0 := by
    intro k
    induction k with
    | zero => exact fun i hk => posPnlFrom_ge8 a.vaultPfl.dataPtr s (by omega)
    | succ k ih =>
      intro i hk
      have hz := fresh.inact (UInt64.ofNat i) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                                                  omega)
      rw [posPnlFrom_lt8 a.vaultPfl.dataPtr s (by omega), hz, ite_eq_right (by decide : ¬ ((0 : UInt8) != 0)),
        ih (i + 1) (by omega)]
  exact go 8 0 (by omega)
theorem flat_fresh_nil {a : Accs} {ix : LeanSVM.ByteSlice} {s : SvmState}
    (fresh : FreshHyp a s) (bh : B1HypFull a ix s) :
    FreshHypN a.vault a.vaultPfl a.percProg a.percProg [] s.slot 0 s := by
  have hsum : posPnlSumAt s a.vaultPfl.dataPtr = 0 := flat_posPnl_zero fresh
  refine FreshHypN.mk fresh.k1 fresh.k2 fresh.k3 fresh.k4 (by simp) trivial
    (fun m hm => absurd hm (by simp)) (fun j hj hne => absurd (fresh.inact j hj) hne)
    (hsum.symm ▸ by decide) bh.fit (hsum.symm ▸ bh.fit)
theorem flat_layout_nil {a : Accs} {ix : LeanSVM.ByteSlice} (lay : Lay a ix) : LayTrail a ix [] :=
  ⟨lay, by simp, by simp, by simp, by simp⟩
theorem flat_safety_nil {a : Accs} {ix : LeanSVM.ByteSlice} {s : SvmState}
    (lay : Lay a ix) (fresh : FreshHyp a s) : WithdrawSafety a [] 11 s :=
  AbstractVaultWithdrawSpotSafety.flat_withdraw_safety
    (fun w hw => flat_count a 11 w (fresh.heap lay hw)) (fun w hw => (fresh.heap lay hw).flat)
    (by decide) (by decide) (by decide)
structure DelayedFlatHyps (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState) : Prop where
  delay : s.readU64 (dataPtr a.vault + PvOff.withdrawDelaySlots) > 0
  pending : s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0
  burnLe : s.readU64 (ix.ptr + 1) ≤ s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
  matured : s.readU64 (dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot
  (hdr : Hdr input a ix progId s) (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
  (lay : Lay a ix) (nav : NavHyp a ix s.slot s) (fresh : FreshHyp a s) (burn : B1HypFull a ix s) (balances : BalHyps a)
  payment : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a [] s
  core : 0 < (payoutOfFull a ix s).toNat → FlatPaymentHyps a (payoutOfFull a ix s) s
abbrev DelayedFlatPost (a : Accs) (ix : LeanSVM.ByteSlice) (s v : SvmState) : Prop :=
  WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a []) x) ∧
  payoutOfFull a ix s = (let live := payoutOf a ix s
    let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
      (s.readU64 (dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
      (s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
    if live ≤ capLim then live else capLim) ∧
  (s.readU64 (ix.ptr + 1) = s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) →
    (payoutOfFull a ix s = (let live := payoutOf a ix s
      let exitCap := s.readU64 (dataPtr a.receipt + PvRecOff.exitCapPayout)
      if live ≤ exitCap then live else exitCap)) ∧
    v.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
    v.readU64 (dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
    v.readU64 (dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
    v.readU64 (dataPtr a.receipt + PvRecOff.exitCapPayout) = 0)
theorem vault_withdraw_delayed_flat_exists {input : Ptr} {a : Accs} {ix : LeanSVM.ByteSlice}
    {progId : Ptr} {s : SvmState} (H : DelayedFlatHyps input a ix progId s) :
    ∃ v, PercolatorVault.handleWithdrawVault input s = .ok () v ∧ DelayedFlatPost a ix s v :=
  handleWithdrawVault_delayed_exists input a [] ix progId s H.delay H.pending H.burnLe H.matured
    (flat_safety_nil H.lay H.fresh) (HdrN.ofHdr H.hdr) H.room H.align (flat_layout_nil H.lay) H.nav
    (flat_fresh_nil H.fresh H.burn) H.burn H.balances H.payment (fun hpos => flat_pay_contract (H.core hpos))
theorem vault_withdraw_delayed_flat_dispatch {input : Ptr} {a : Accs} {ix : LeanSVM.ByteSlice}
    {progId : Ptr} {s : SvmState} (H : DelayedFlatHyps input a ix progId s) (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧ DelayedFlatPost a ix s v := by
  obtain ⟨v, hrun, hpost⟩ := vault_withdraw_delayed_flat_exists H
  exact ⟨v, AbstractVaultOpenPay.vault_dispatch_op3_of_handle (HdrN.ofHdr H.hdr) opcode hrun, hpost⟩
end VaultDelayedFlat
section InsResolvedExitGenesis
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.AccountView (dataPtr)
open LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts Percolator.InsuranceModule
  Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractInsuranceSpecs
  Percolator.Verify.AbstractCorePoolHistory Percolator.Verify.AbstractInsQueueNiTrace
  Percolator.Verify.AbstractInsRequestCloseExists Percolator.Verify.AbstractInsWithdrawExists
  Percolator.Verify.AbstractCoreCpiDischarge Percolator.Verify.AbstractGenesisReachable
  Percolator.Verify.TypedGenesisViewBacking Percolator.Verify.TypedGenesisNonFlatBacking
  Percolator.Verify.AbstractResolveDebtBase Percolator.Verify.AbstractResolveDebtSteps
  Percolator.Verify.AbstractInsDelayedBridge Percolator.Verify.TypedInsResolvedExitEndToEnd
  Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.TypedQueueNiMath Percolator.Verify.TypedAdlSafety
local notation "rTx" => serializeTxWithCpi
local notation "wTx" => serializeLinkedInsTx
local notation "sTx" => serializeTx
local notation "wAcc" => accPtr ACC_MEM_LO
local notation "wSp" => txAccSpecs
local notation "insM" => acctMktInsurance
local notation "frM" => acctMktInsFronted
theorem ins_resolved_delayed_exit_from_genesis (w : TypedWorld)
    {c0 c1 : AccountDb} {initSigners : List Pubkey} {mintKey payer : Pubkey} {debtLog : List DebtStepRec}
    {t : Tracking w} {cPre : Chain} {metasR metasRes metasW : List TxAccMeta} {sgR sgRes sgW : List Pubkey}
    {ixR ixRes ixW : ByteArray} {hCpiR : VerifyCpiHandler} {rInsKey rBufKey ownerKey : Pubkey}
    {a pre postRes b : Snapshot t} {preLog postLog : List (Snapshot t × Snapshot t)} {sRes : SvmState}
    {genTrace : w.AgaveTrace c1 b.chain} (scope : VaultScopedTrace w genTrace)
    {nR nRes nW : UInt64} {firstRes : AccountView}
    {poolR recR ownerR mktR ownerW dexW mktW destW mintW vaultW tokW percW : AccountView}
    {ixSliceR sliceRes ixSliceW : LeanSVM.ByteSlice} {progIdR progRes progIdW : Ptr} {d vlt : ChainAcct}
    (genesis : CleanGenesis w c0 mintKey payer) (initStep : InitDexStep w c0 initSigners mintKey payer c1)
    (boundsR : AgaveTxBounds cPre metasR sgR ixR)
    (Hreq : ReqHyps (rTx cPre metasR sgR ixR t.moduleId hCpiR) 0 ACC_MEM_LO poolR recR ownerR mktR ixSliceR progIdR)
    (hLiveReq : reqLive (rTx cPre metasR sgR ixR t.moduleId hCpiR) poolR mktR = true)
    (hpeekR : peekPoolKind ACC_MEM_LO (rTx cPre metasR sgR ixR t.moduleId hCpiR) =
      .ok 0 (rTx cPre metasR sgR ixR t.moduleId hCpiR))
    (hIxR : Input.parseIxOnly ACC_MEM_LO (rTx cPre metasR sgR ixR t.moduleId hCpiR) =
      .ok (nR, poolR, ixSliceR, progIdR) (rTx cPre metasR sgR ixR t.moduleId hCpiR))
    (hLenR : decide (ixSliceR.len ≥ 1) = true)
    (hopR : (rTx cPre metasR sgR ixR t.moduleId hCpiR).readU8 (ixSliceR.ptr + 0) = 4)
    (hPoolAt0R : (metasR[0]?).map TxAccMeta.key = some t.insPool)
    (hRecAt1R : (metasR[1]?).map TxAccMeta.key = some rInsKey)
    (hOwnAt2R : (metasR[2]?).map TxAccMeta.key = some ownerKey) (hMktAt3R : (metasR[3]?).map TxAccMeta.key = some t.key)
    (hCommitA : ∀ s1, InsuranceModule.dispatch ACC_MEM_LO (rTx cPre metasR sgR ixR t.moduleId hCpiR) = .ok () s1 →
      a.chain = commitTx cPre metasR sgR s1)
    (goodA : a.nav.Good) (actA : acctMktStatus a.nav.market ≠ STATUS_RESOLVED)
    (preTrace : CompiledInsBufQueueTrace t rInsKey rBufKey a preLog pre)
    (actPre : acctMktStatus pre.nav.market ≠ STATUS_RESOLVED) (debtTr : DebtChainTrace w debtLog c1 pre.chain)
    (boundsRes : AgaveTxBounds pre.chain metasRes sgRes ixRes)
    (parseRes : LeanSVM.Input.parseIxOnly ACC_MEM_LO (sTx pre.chain metasRes sgRes ixRes w.progId) =
      .ok (nRes, firstRes, sliceRes, progRes) (sTx pre.chain metasRes sgRes ixRes w.progId))
    (lenRes : 1 ≤ sliceRes.len.toNat) (opRes : (sTx pre.chain metasRes sgRes ixRes w.progId).readU8 sliceRes.ptr = 16)
    (runRes : Core.dispatch ACC_MEM_LO (sTx pre.chain metasRes sgRes ixRes w.progId) = .ok () sRes)
    (hMktAt1Res : (metasRes[1]?).map TxAccMeta.key = some t.key)
    (hCommitRes : postRes.chain = commitTx pre.chain metasRes sgRes sRes)
    (postTrace : CompiledInsBufQueueTrace t rInsKey rBufKey postRes postLog b)
    (boundsW : AgaveTxBounds b.chain metasW sgW ixW) (hLenW10 : 10 ≤ metasW.length)
    (hPoolAt0W : (metasW[0]'(by omega)).key = t.insPool) (hRecAt1W : (metasW[1]'(by omega)).key = rInsKey)
    (hNd0W : ((wSp b.chain metasW sgW)[0]'(txAccSpecs_length b.chain metasW sgW ▸ by omega)).isDup = false)
    (hNd1W : ((wSp b.chain metasW sgW)[1]'(txAccSpecs_length b.chain metasW sgW ▸ by omega)).isDup = false)
    (hMatured : (cPre.slot + (rTx cPre metasR sgR ixR t.moduleId hCpiR).readU64
      (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat ≤ b.chain.slot.toNat)
    (hBurnLeReq : ((wTx b.chain metasW sgW ixW t.moduleId w.progId).readU64 (ixSliceW.ptr + 1)).toNat ≤
      ((rTx cPre metasR sgR ixR t.moduleId hCpiR).readU64 (ixSliceR.ptr + 1)).toNat)
    (hopW : (wTx b.chain metasW sgW ixW t.moduleId w.progId).readU8 (ixSliceW.ptr + 0) = 2)
    (sDex : AcctViewSync b.chain (wTx b.chain metasW sgW ixW t.moduleId w.progId) dexW w.dexKey d)
    (sMkt : AcctViewSync b.chain (wTx b.chain metasW sgW ixW t.moduleId w.progId) mktW t.key b.nav.market)
    (sVlt : AcctViewSync b.chain (wTx b.chain metasW sgW ixW t.moduleId w.progId) vaultW w.vaultKey vlt)
    (hMktDex : (mktOf b.nav.market).dex = w.dexKey)
    (g : WdGuards (wTx b.chain metasW sgW ixW t.moduleId w.progId)
      (wAcc (wSp b.chain metasW sgW) 0) (wAcc (wSp b.chain metasW sgW) 1)
      ownerW dexW mktW destW mintW vaultW tokW percW progIdW ixSliceW)
    (mktCash : (wTx b.chain metasW sgW ixW t.moduleId w.progId).readU64
      (mktW.dataPtr + MktOff.insurance) = insM b.nav.market)
    (Hw : DelayedReady (wTx b.chain metasW sgW ixW t.moduleId w.progId)
      (wAcc (wSp b.chain metasW sgW) 0) (wAcc (wSp b.chain metasW sgW) 1) ixSliceW →
      (∀ payout : UInt64, payout.toNat = wdPayNat (wTx b.chain metasW sgW ixW t.moduleId w.progId) ixSliceW
          (dataPtr (wAcc (wSp b.chain metasW sgW) 0)) (dataPtr (wAcc (wSp b.chain metasW sgW) 1))
          (insM b.nav.market) →
        CorePoolBacking 0 (wTx b.chain metasW sgW ixW t.moduleId w.progId) dexW mktW vaultW payout) →
      EndToEndPoolHyps 0 (wTx b.chain metasW sgW ixW t.moduleId w.progId) ACC_MEM_LO nW
        (wAcc (wSp b.chain metasW sgW) 0) (wAcc (wSp b.chain metasW sgW) 1)
        ownerW dexW mktW destW mintW vaultW tokW percW progIdW ixSliceW (insM b.nav.market))
    (kindByteW : (wTx b.chain metasW sgW ixW t.moduleId w.progId).readU8
      (dataPtr (wAcc (wSp b.chain metasW sgW) 0) + InsPoolOff.poolKind) = 0) :
    let sR := rTx cPre metasR sgR ixR t.moduleId hCpiR
    let sW := wTx b.chain metasW sgW ixW t.moduleId w.progId
    let poolW : AccountView := wAcc (wSp b.chain metasW sgW) 0
    let recW : AccountView := wAcc (wSp b.chain metasW sgW) 1
    let req := (sR.readU64 (ixSliceR.ptr + 1)).toNat
    let burn := (sW.readU64 (ixSliceW.ptr + 1)).toNat
    let i0 := (insM a.nav.market).toNat
    let f0 := (frM a.nav.market).toNat
    let s0Sh := a.nav.insuranceShares
    let sPre := pre.nav.insuranceShares
    let i1 := (insM b.nav.market).toNat
    let s1Sh := b.nav.insuranceShares
    let xCap := req * (i0 + f0) / s0Sh
    let pay := wdPayNat sW ixSliceW poolW.dataPtr recW.dataPtr (insM b.nav.market)
    ∃ s1 sPost,
      InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 ∧ a.chain = commitTx cPre metasR sgR s1 ∧
      ProtectedInsReceipt b.chain t.moduleId t.insPool rInsKey ownerKey
        (sR.readU64 (recR.dataPtr + InsRecOff.shares)).toNat req
        (cPre.slot + sR.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat
        xCap (sR.readU64 (recR.dataPtr + InsRecOff.lastDepositSlot)).toNat ∧
      acctMktStatus b.nav.market = STATUS_RESOLVED ∧ frM b.nav.market = 0 ∧ 0 < sPre ∧
      InsuranceModule.dispatch ACC_MEM_LO sW = .ok () sPost ∧
      sPost.readU64 (poolW.dataPtr + InsPoolOff.totalShares) =
        sW.readU64 (poolW.dataPtr + InsPoolOff.totalShares) - sW.readU64 (ixSliceW.ptr + 1) ∧
      sPost.readU64 (recW.dataPtr + InsRecOff.shares) =
        sW.readU64 (recW.dataPtr + InsRecOff.shares) - sW.readU64 (ixSliceW.ptr + 1) ∧
      proratedClaimPayout burn i1 s1Sh xCap req ≤ pay ∧
    (sW.readU64 (poolW.dataPtr + InsPoolOff.withdrawDelaySlots) > 0 → pay = proratedClaimPayout burn i1 s1Sh xCap req) ∧
      burn * xCap / req - ceilDivN (burn * traceTotalDebt debtLog t.key) sPre ≤ pay ∧
      (burn = req → xCap - ceilDivN (burn * traceTotalDebt debtLog t.key) sPre ≤ pay) ∧
      ((∀ r ∈ debtLog, AllActiveNoSatLoss w.progId r.pre) →
        burn * xCap / req - ceilDivN (burn * traceUncoveredDebt debtLog t.key) sPre ≤ pay ∧
        (burn = req → xCap - ceilDivN (burn * traceUncoveredDebt debtLog t.key) sPre ≤ pay) ∧
        (traceUncoveredDebt debtLog t.key = 0 → burn * xCap / req ≤ pay ∧ (burn = req → xCap ≤ pay))) ∧
      (0 < pay → ∃ payout : UInt64, payout.toNat = pay ∧ splBalance sPost destW = splBalance sW destW + payout ∧
        splBalance sPost vaultW = splBalance sW vaultW - payout ∧
        sPost.readU64 (mktW.dataPtr + MktOff.insurance) = sW.readU64 (mktW.dataPtr + MktOff.insurance) - payout ∧
        (∃ destAcct, (commitTx b.chain metasW sgW sPost).accts (metasW[5]'(by omega)).key = some destAcct ∧
          (72 ≤ destAcct.data.size → byteArrayReadU64 destAcct.data 64 = splBalance sW destW + payout)) ∧
        (∃ vaultAcct, (commitTx b.chain metasW sgW sPost).accts (metasW[7]'(by omega)).key = some vaultAcct ∧
          (72 ≤ vaultAcct.data.size → byteArrayReadU64 vaultAcct.data 64 = splBalance sW vaultW - payout))) :=
  let h := fun (hDel : DelayedReady _ _ _ _) => Hw hDel fun _ hPay =>
    corePoolBacking_from_genesis w genesis initStep scope sDex sMkt sVlt ⟨b.bound.live, hMktDex⟩ g mktCash hPay
  ins_resolved_delayed_exit_end_to_end w genesis initStep boundsR Hreq hLiveReq hpeekR hIxR hLenR hopR hPoolAt0R
    hRecAt1R hOwnAt2R hMktAt3R hCommitA goodA actA preTrace actPre debtTr boundsRes parseRes lenRes opRes runRes
    hMktAt1Res hCommitRes postTrace boundsW hLenW10 hPoolAt0W hRecAt1W hNd0W hNd1W hMatured hBurnLeReq hopW h kindByteW
end InsResolvedExitGenesis
end Percolator.Verify.AbstractInsAndVaultDelayedExit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsAndVaultDelayedExit."
