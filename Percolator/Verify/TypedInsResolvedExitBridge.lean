import Percolator.Verify.AbstractInsDelayedBridge
import Percolator.Verify.AbstractResolveDebtTrace
import LeanSVM.Verify.Hygiene

/-!
# Op 16 `ResolveMarket` + `commitTx` Snapshot Bridge & SPL Readback (Issue #163)

Bridges compiled `Core.dispatch` Op 16 (`ResolveMarket`) + `commitTx` into `Snapshot`
invariants using `Market.readBytes_commitTx` and `AgaveAuto.AccountFrame`, plus pre-request
pool/market reads and post-withdraw `commitTx` SPL token balance readback.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitBridge

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.TypedAccounts Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractInsuranceSpecs
open Percolator.Verify.AbstractCorePoolNav Percolator.Verify.AbstractCorePoolHistory
open Percolator.Verify.AbstractInsRequestCloseExists Percolator.Verify.AbstractInsWithdrawExists
open Percolator.Verify.AbstractGenesisReachable Percolator.Verify.AbstractResolveFrontedDebt
open Percolator.Verify.AbstractResolveDebtBase Percolator.Verify.AbstractResolveDebtSteps
open Percolator.Verify.AbstractResolveDebtTrace Percolator.Verify.AbstractResolveDebtTraceNoSat
open Percolator.Verify.AbstractInsDelayedBridge

/-- Connect pre-request insurance pool shares and market NAV to post-request `Snapshot`. -/
theorem preReq_ins_mkt_reads {w : TypedWorld} {t : Tracking w} {cPre : Chain}
    {metasR : List TxAccMeta} {sgR : List Pubkey} {ixR : ByteArray} {hCpiR : VerifyCpiHandler}
    {a : Snapshot t} {rKey : Pubkey} {poolR recR ownerR mktR : AccountView}
    {ixSlice : LeanSVM.ByteSlice} {progIdR : Ptr}
    (boundsR : AgaveTxBounds cPre metasR sgR ixR)
    (Hreq : ReqHyps (serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR) 0 ACC_MEM_LO
      poolR recR ownerR mktR ixSlice progIdR)
    (hFr : AgaveAuto.AccountFrame cPre a.chain (fun k => k = rKey))
    (hPoolAt0 : (metasR[0]?).map TxAccMeta.key = some t.insPool)
    (hMktAt3 : (metasR[3]?).map TxAccMeta.key = some t.key)
    (hRecSz : ∃ ra, a.chain.accts rKey = some ra ∧ ra.data.size = InsRecOff.size.toNat) :
    let sR := serializeTxWithCpi cPre metasR sgR ixR t.moduleId hCpiR
    (sR.readU64 (poolR.dataPtr + InsPoolOff.totalShares)).toNat = a.nav.insuranceShares ∧
    (sR.readU64 (mktR.dataPtr + MktOff.insurance)).toNat = (acctMktInsurance a.nav.market).toNat ∧
    (sR.readU64 (mktR.dataPtr + MktOff.insFronted)).toNat = (acctMktInsFronted a.nav.market).toNat := by
  intro sR
  have valid := serializeTxWithCpi_valid_input_of_bounds cPre metasR sgR ixR t.moduleId hCpiR boundsR
  obtain ⟨_, count, rfl, rfl, rfl, rfl, _, rfl, nd0, _, _, nd3⟩ := valid.parseStrict4_ok Hreq.parsed
  have hLen4 : 4 ≤ metasR.length := by simpa only [txAccSpecs_length] using count
  have h0 : 0 < metasR.length := by omega
  have h3 : 3 < metasR.length := by omega
  have hK0 : (metasR[0]'h0).key = t.insPool := by
    simpa only [List.getElem?_eq_getElem h0, Option.map_some, Option.some.injEq] using hPoolAt0
  have hK3 : (metasR[3]'h3).key = t.key := by
    simpa only [List.getElem?_eq_getElem h3, Option.map_some, Option.some.injEq] using hMktAt3
  obtain ⟨ra, hRa, hRaSz⟩ := hRecSz
  have neRec {k : Pubkey} {acct : ChainAcct} (hk : a.chain.accts k = some acct)
      (hSz : acct.data.size ≠ InsRecOff.size.toNat) : k ≠ rKey := fun eq => by
    subst eq
    exact hSz ((congrArg (fun x : ChainAcct => x.data.size)
      (Option.some.inj (hk.symm.trans hRa))).trans hRaSz)
  have hMktNe : t.key ≠ rKey := neRec a.bound.market (by
    have hL := a.bound.live.2.1
    change a.nav.market.data.size = 464 at hL
    change a.nav.market.data.size ≠ 136
    omega)
  obtain ⟨mPre, hMPre, hMData⟩ := accountFrame_rev_data hFr hMktNe a.bound.market (by
    have hL := a.bound.live.2.1
    change a.nav.market.data.size = 464 at hL
    omega)
  have hMPreSz : mPre.data.size = 464 := hMData ▸ a.bound.live.2.1
  let p0V : AccountView := accPtr ACC_MEM_LO (txAccSpecs cPre metasR sgR) 0
  let m3V : AccountView := accPtr ACC_MEM_LO (txAccSpecs cPre metasR sgR) 3
  have rdM (off : UInt64) (ho : off.toNat + 8 ≤ 464) :
      sR.readU64 (m3V.dataPtr + off) =
        byteArrayReadU64 a.nav.market.data off.toNat := by
    rw [serializeTxWithCpi_readU64]
    exact (ChainLiveness.serializeTx_slot_readU64_at cPre metasR sgR ixR t.moduleId boundsR h3
      nd3 (hK3.symm ▸ hMPre) off (by omega)).trans
      (congrArg (fun d => byteArrayReadU64 d off.toNat) hMData)
  obtain ⟨pA, hpA, _, hpSz, _, _, _, _, hpSh⟩ := a.bound.insurancePool
  have hPNe : t.insPool ≠ rKey := neRec hpA (by
    change 168 ≤ pA.data.size at hpSz
    change pA.data.size ≠ 136
    omega)
  obtain ⟨pPre, hPPre, hPData⟩ := accountFrame_rev_data hFr hPNe hpA (by
    change 168 ≤ pA.data.size at hpSz
    omega)
  have hPoolTot : (sR.readU64 (p0V.dataPtr + InsPoolOff.totalShares)).toNat =
      a.nav.insuranceShares := by
    rw [serializeTxWithCpi_readU64]
    have h := ChainLiveness.serializeTx_slot_readU64_at cPre metasR sgR ixR t.moduleId boundsR h0
      nd0 (hK0.symm ▸ hPPre) InsPoolOff.totalShares (by
        rw [hPData]
        change 168 ≤ pA.data.size at hpSz
        have : InsPoolOff.totalShares.toNat = 16 := rfl
        omega)
    exact (congrArg UInt64.toNat (h.trans (congrArg
      (fun d => byteArrayReadU64 d InsPoolOff.totalShares.toNat) hPData))).trans hpSh
  exact ⟨hPoolTot, congrArg UInt64.toNat (rdM MktOff.insurance (by decide)),
    congrArg UInt64.toNat (rdM MktOff.insFronted (by decide))⟩

/-- Committed SPL destination token account balance readback after `commitTx`. -/
theorem commitTx_withdraw_spl_dest_credit {c : Chain} {metasW : List TxAccMeta}
    {sgW : List Pubkey} {sPost : SvmState} {destKey : Pubkey} {destAcct : ChainAcct}
    {preBal payout : UInt64}
    (h5 : 5 < metasW.length) (hK5 : (metasW[5]'h5).key = destKey)
    (hNd5 : ((txAccSpecs c metasW sgW)[5]'(txAccSpecs_length c metasW sgW ▸ h5)).isDup = false)
    (hWrt5 : metaIsWritable metasW destKey = true)
    (hGet : (commitTx c metasW sgW sPost).accts destKey = some destAcct)
    (hSz : 72 ≤ destAcct.data.size)
    (hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metasW sgW) 5)).toNat + 64 + 8 ≤
      2 ^ 64)
    (hSpl : splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metasW sgW) 5) = preBal + payout) :
    byteArrayReadU64 destAcct.data 64 = preBal + payout := by
  have hRd := commitTx_slot_readU64 c metasW sgW sPost h5 hK5 hNd5 hWrt5 hGet 64 (by omega) hNW
  exact hRd.trans hSpl

/-- Composes `genesis_dispatch_resolveMarket_fronted_le_trace_debt` with `commitTx` readback
    via `Market.readBytes_commitTx` and `AgaveAuto.AccountFrame`, deriving all post-resolve
    `Snapshot` invariants with ZERO extra read-only or no-orphan hypotheses. -/
theorem resolveMarket_commit_post_facts (w : TypedWorld)
    {c0 c1 : AccountDb} {initSigners : List Pubkey} {mintKey payer : Pubkey}
    {debtLog : List DebtStepRec} {t : Tracking w} {pre postRes : Snapshot t}
    {rInsKey : Pubkey} {ra : ChainAcct} {metasRes : List TxAccMeta} {sgRes : List Pubkey}
    {ixRes : ByteArray} {sRes : SvmState}
    {nRes : UInt64} {firstRes : AccountView} {sliceRes : LeanSVM.ByteSlice} {progRes : Ptr}
    (genesis : CleanGenesis w c0 mintKey payer)
    (initStep : InitDexStep w c0 initSigners mintKey payer c1)
    (debtTr : DebtChainTrace w debtLog c1 pre.chain)
    (goodPre : pre.nav.Good)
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
    (hRecGet : pre.chain.accts rInsKey = some ra)
    (hRecMag : byteArrayReadU32 ra.data 0 = MAGIC_INS_RECPT) :
    postRes.nav.Good ∧
    (∃ ra', postRes.chain.accts rInsKey = some ra' ∧ ra'.owner = ra.owner ∧ ra'.data = ra.data) ∧
    postRes.nav.insuranceShares = pre.nav.insuranceShares ∧
    acctMktStatus postRes.nav.market = STATUS_RESOLVED ∧
    acctMktInsFronted postRes.nav.market = 0 ∧
    (acctMktInsurance pre.nav.market).toNat ≤ (acctMktInsurance postRes.nav.market).toNat ∧
    (acctMktInsFronted pre.nav.market).toNat ≤ traceTotalDebt debtLog t.key ∧
    ((∀ r ∈ debtLog, AllActiveNoSatLoss w.progId r.pre) →
      (acctMktInsFronted pre.nav.market).toNat ≤ traceUncoveredDebt debtLog t.key) := by
  obtain ⟨b0, _, m0, _, _, hm0, hLe, _, hNoSat, _, hFr0, _⟩ :=
    genesis_dispatch_resolveMarket_fronted_le_trace_debt w genesis initStep debtTr
      boundsRes parseRes lenRes opRes runRes
  have hRun' : Core.SimpleOps.handleResolveMarket ACC_MEM_LO
      (serializeTx pre.chain metasRes sgRes ixRes w.progId) = .ok () sRes := by
    rw [TypedChainComposition.dispatch_eq_route parseRes lenRes, opRes] at runRes
    exact runRes
  obtain ⟨b, d, m, mid, hd, hm, dl, ml, _, pf, mem, _, rm, tail⟩ :=
    (AbstractSimpleSpecs.resolveMarket_effect boundsRes hRun').2
  have hMktKeyEq : b.mktKey = t.key := by
    have h1 := b.tx.hLen
    have hLt : 1 < metasRes.length := by omega
    have hGet : (metasRes[1]?).map TxAccMeta.key = some (metasRes[1]'hLt).key := by
      simp [List.getElem?_eq_getElem hLt]
    exact Option.some.inj (hGet.symm.trans hMktAt1Res)
  have hMktKeyEq0 : b0.mktKey = t.key := by
    have h1 := b0.tx.hLen
    have hLt : 1 < metasRes.length := by omega
    have hGet : (metasRes[1]?).map TxAccMeta.key = some (metasRes[1]'hLt).key := by
      simp [List.getElem?_eq_getElem hLt]
    exact Option.some.inj (hGet.symm.trans hMktAt1Res)
  have hmPre : m = pre.nav.market := Option.some.inj ((hMktKeyEq ▸ hm).symm.trans pre.bound.market)
  have hm0Eq : m0 = pre.nav.market := Option.some.inj ((hMktKeyEq0 ▸ hm0).symm.trans pre.bound.market)
  subst m0
  have frTail := (AbstractTradeWire1.sweepResolvedDust_frame pf tail).weaken fun _ hx =>
    hx.imp (Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
      (Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide))
  have frame := ((mem.weaken fun _ => Or.inr).trans_same frTail).weaken
    (AbstractResolveDebtSimpleC.dirty01 b.tx (i := 0) (j := 1) (b.allNonDup 0) (b.allNonDup 1)
      hd hm dl.2.1 ml.2.1)
  have fr := AbstractMarketSumsTransport.avoid_frame boundsRes frame
    (AgaveAuto.SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0, 1])
      (dirty := fun k => k = b.dexKey ∨ k = b.mktKey) fun i hi => by
        rcases List.mem_cons.mp hi with e | e
        · exact Or.inl (congrArg b.tx.key (Fin.ext e))
        · exact Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp e))))
  obtain ⟨aM, haM, _, _, _, readM⟩ := Market.readBytes_commitTx b.tx rfl frame (b.allNonDup 1) hm
    (ml.2.1 ▸ Nat.le_refl _) b.mkt_writable
  have haMEq : aM = postRes.nav.market := by
    change (commitTx pre.chain metasRes sgRes sRes).accts b.mktKey = some aM at haM
    rw [← hCommitRes, hMktKeyEq] at haM
    exact Option.some.inj (haM.symm.trans postRes.bound.market)
  subst aM
  have hMidSt : (Market.read mid b.mktData).status = STATUS_RESOLVED := by rw [rm]
  have hSwSt : (Market.read sRes b.mktData).status = STATUS_RESOLVED := by
    by_cases hTot0 : (Market.read mid b.mktData).totalPosPnl = 0
    · have hT := (TypedDustRouting.resolved_dust_routing_exhaustive pf rfl rfl rfl hTot0 hMidSt tail).1.2
      rw [hT]
      exact (AbstractResolveDebtDust.dustSweep_fields _ _ _ _ _).2.1.trans hMidSt
    · have hNoOp : sRes = mid := by
        unfold Core.Kernels.sweepResolvedDust at tail
        obtain ⟨v, s1, hGet, tail⟩ := (bind_ok_iff ..).mp tail
        obtain ⟨hv, hs⟩ := (Market.get_totalPosPnl_ok_iff ..).mp hGet
        subst hv
        subst s1
        have hNe : ((Market.read mid b.mktData).totalPosPnl == 0) = false := beq_false_of_ne hTot0
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at tail
        exact ((pure_ok_iff ..).mp tail).2
      rw [hNoOp]
      exact hMidSt
  have hMidAuthNZ : (Market.read mid b.mktData).insuranceAuth ≠ Pubkey.zero := by
    rw [rm]
    change (mktOf m).insuranceAuth ≠ Pubkey.zero
    rw [hmPre]
    have hAuth := pre.bound.insuranceAuthority
    change (mktOf pre.nav.market).insuranceAuth = t.insPool at hAuth
    rw [hAuth]
    exact t.insNonzero
  have hInsNondec : (mktOf m).insurance.toNat ≤ (Market.read sRes b.mktData).insurance.toNat := by
    have hMidIns : (Market.read mid b.mktData).insurance = (mktOf m).insurance := by rw [rm]
    exact hMidIns ▸ sweepResolvedDust_ins_nondec pf (Or.inl hMidAuthNZ) tail
  have hPostSt : acctMktStatus postRes.nav.market = STATUS_RESOLVED := by
    change (Market.readBytes postRes.nav.market.data).status = STATUS_RESOLVED
    rw [readM]
    exact hSwSt
  have hPostFr : acctMktInsFronted postRes.nav.market = 0 := by
    change (Market.readBytes postRes.nav.market.data).insFronted = 0
    rw [readM]
    exact hFr0
  have hPostIns : (acctMktInsurance pre.nav.market).toNat ≤ (acctMktInsurance postRes.nav.market).toNat := by
    change (Market.readBytes pre.nav.market.data).insurance.toNat ≤
      (Market.readBytes postRes.nav.market.data).insurance.toNat
    rw [readM, ← hmPre]
    exact hInsNondec
  have hCleanMagic {k : Pubkey} {a : ChainAcct} (hGet : pre.chain.accts k = some a)
      (hNeD : byteArrayReadU32 a.data 0 ≠ MAGIC_DEX)
      (hNeM : byteArrayReadU32 a.data 0 ≠ MAGIC_MARKET) :
      ∃ a', postRes.chain.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
    have hClean : ¬ (k = b.dexKey ∨ k = b.mktKey) := by
      intro hOr
      rcases hOr with hD | hM
      · rw [hD] at hGet
        exact hNeD ((congrArg (fun x : ChainAcct => byteArrayReadU32 x.data 0)
          (Option.some.inj (hGet.symm.trans hd))).trans dl.2.2)
      · rw [hM] at hGet
        exact hNeM ((congrArg (fun x : ChainAcct => byteArrayReadU32 x.data 0)
          (Option.some.inj (hGet.symm.trans hm))).trans ml.2.2)
    obtain ⟨a', hGet', hOwn', hData'⟩ := fr.present k a hClean hGet
    exact ⟨a', hCommitRes ▸ hGet', hOwn', hData'⟩
  have hRecPres := hCleanMagic hRecGet (hRecMag ▸ by decide) (hRecMag ▸ by decide)
  obtain ⟨pI, hpI, _, _, hpIMag, _, _, _, hpISh⟩ := pre.bound.insurancePool
  obtain ⟨pI', hpI', _, _, _, _, _, _, hpI'Sh⟩ := postRes.bound.insurancePool
  obtain ⟨pIC, hpIC, _, hpIData⟩ := hCleanMagic hpI (hpIMag ▸ by decide) (hpIMag ▸ by decide)
  have hShEq : postRes.nav.insuranceShares = pre.nav.insuranceShares := by
    have hP : pI' = pIC := Option.some.inj (hpI'.symm.trans hpIC)
    rw [← hpI'Sh, hP, hpIData, hpISh]
  obtain ⟨pB, hpB, _, _, hpBMag, _, _, _, hpBSh⟩ := pre.bound.bufferPool
  obtain ⟨pB', hpB', _, _, _, _, _, _, hpB'Sh⟩ := postRes.bound.bufferPool
  obtain ⟨pBC, hpBC, _, hpBData⟩ := hCleanMagic hpB (hpBMag ▸ by decide) (hpBMag ▸ by decide)
  have hBufShEq : postRes.nav.buffer.totalShares = pre.nav.buffer.totalShares := by
    have hP : pB' = pBC := Option.some.inj (hpB'.symm.trans hpBC)
    rw [← hpB'Sh, hP, hpBData, hpBSh]
  have hGoodPost : postRes.nav.Good :=
    ⟨fun _ => hPostFr, postRes.bound.cash, hShEq ▸ goodPre.2.2.1, hBufShEq ▸ goodPre.2.2.2⟩
  refine ⟨hGoodPost, hRecPres, hShEq, hPostSt, hPostFr, hPostIns,
    hMktKeyEq0 ▸ hLe, fun hNo => hMktKeyEq0 ▸ (hNoSat hNo).1⟩

#print axioms preReq_ins_mkt_reads
#print axioms commitTx_withdraw_spl_dest_credit
#print axioms resolveMarket_commit_post_facts

end Percolator.Verify.TypedInsResolvedExitBridge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitBridge."
