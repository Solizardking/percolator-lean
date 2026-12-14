import Percolator.Verify.TypedInsNoDilutionWitnessStepsB
import Percolator.Verify.TypedAuthenticPoolWitnessMarshal

/-!
Closed compiled concrete 7-step non-vacuity witness for Issue #149 on `concreteTypedWorld`:
LP A holds BOTH a live insurance receipt (`200` shares on `witInsPool`) AND a live buffer receipt
(`200` shares on `witBufPool`) while LP B and LP C execute real compiled `InsuranceModule.dispatch`
transactions in `.committed` CPI mode under `AuthenticCpi` (`witCpi`), interleaved with an Agave
clock `tick`:
1. LP B Op 4 `RequestWithdraw(1)` on `witBufPool` + `ndBufRecB` (`slot = 0`),
2. LP B Op 5 `CancelWithdraw` on `ndBufRecB` (`slot = 0`),
3. LP B Op 4 `RequestWithdraw(1)` on `witBufPool` + `ndBufRecB` (`slot = 0`),
4. Agave `tick` (`slot: 0 → 10`),
5. LP B Op 2 `bufWithdraw(1)` on `witBufPool` + `ndBufRecB` (`totalShares: 1000 → 999`, `shares: 50 → 49`),
6. LP C Op 3 `CloseReceipt` on `ndRecC` + `ndOwnerC` (`magic → MAGIC_CLOSED`),
7. LP B Op 1 `insDeposit(100)` via `wit_dispatch_ok` (`dex.vaultBalance: 4000 → 4100`,
   `vault.splAmount: 4000 → 4100`, `userTok.splAmount: 1000 → 900`, `mkt.insurance: 500 → 600`,
   `witInsPool.totalShares: 500 → 600`).

Applies `lp_no_dilution_over_full_interleaved_trace` end-to-end with ZERO assumed post-invariants,
ZERO assumed post-snapshots, and strictly `[propext, Classical.choice, Quot.sound]`.
-/
namespace Percolator.Verify.TypedInsNoDilutionWitness

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedBufferExitLiveness Percolator.Verify.TypedCoreLiveOpsDischarge
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticPoolWitnessSetup Percolator.Verify.TypedAuthenticPoolWitnessCore
open Percolator.Verify.TypedAuthenticPoolWitnessMod Percolator.Verify.TypedAuthenticPoolWitnessMarshal
open Percolator.Verify.TypedInsNoDilutionStep Percolator.Verify.TypedInsNoDilutionTrace
open Percolator.Verify.TypedInsNoDilutionWitnessSetup
open Percolator.Verify.TypedInsNoDilutionWitnessSteps
open Percolator.Verify.TypedInsNoDilutionWitnessStepsB

private theorem nd_commit7_readU64 (post : SvmState) (j : Nat) (k : Pubkey) (len off : Nat)
    (val : UInt64) (hj : j < witMetas.length) (hw : metaIsWritable witMetas k = true)
    (hkj : (witMetas[j]'hj).key = k)
    (hNd : (witSpecs[j]'(by
      simp only [witSpecs, witMetas, List.length_cons, List.length_nil] at hj ⊢
      exact hj)).isDup = false)
    (hLen : post.readU64 (witA j + ABI.accDataLenOffset) = UInt64.ofNat len)
    (hLenN : (UInt64.ofNat len).toNat = len)
    (hOff : off + 8 ≤ len) (hNW : (dataPtr (witA j)).toNat + off + 8 ≤ 2 ^ 64)
    (hVal : post.readU64 (dataPtr (witA j) + UInt64.ofNat off) = val) :
    ∃ acct, (commitTx ndChain6 witMetas [witUserKey] post).accts k = some acct ∧
      byteArrayReadU64 acct.data off = val := by
  have hSp : txAccSpecs ndChain6 witMetas [witUserKey] = witSpecs :=
    (txAccSpecs_eq_of_accts_eq ndChain6_accts_witMetas).trans witSpecs_eq
  have hNd' : ((txAccSpecs ndChain6 witMetas [witUserKey])[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false := by
    simp only [hSp]
    exact hNd
  have hAt := commitTx_writable_at_slot ndChain6 witMetas [witUserKey] post hw hj hkj hNd'
  refine ⟨_, hAt, ?_⟩
  unfold readChainAcctFromSlot
  simp only [hSp]
  change byteArrayReadU64 (readByteArray post (dataPtr (witA j))
    (post.readU64 (witA j + ABI.accDataLenOffset)).toNat) off = val
  rw [hLen, hLenN, byteArrayReadU64_readByteArray post (dataPtr (witA j)) len off hOff hNW, hVal]

/-- Closed compiled 7-step concrete non-vacuity witness on `concreteTypedWorld`:
    LP A holds `200` insurance shares and `200` buffer shares across LP B's compiled Op 4
    `RequestWithdraw`, Op 5 `CancelWithdraw`, Op 4 `RequestWithdraw`, Agave `tick`, Op 2
    `bufWithdraw(1)` (`1000 → 999`), LP C's Op 3 `CloseReceipt` (`MAGIC_CLOSED`), and LP B's
    `.committed`-mode Op 1 `insDeposit(100)` (`4000 → 4100`, `500 → 600`), establishing `w.Inv`,
    preserved `LpHolding` for both pools, and non-dilution bounds end-to-end. -/
theorem concrete_lp_no_dilution_multi_step_witness :
    ∃ (post7 : SvmState),
      let ndChain7 := commitTx ndChain6 witMetas [witUserKey] post7
      Nonempty (ModuleEnv concreteTypedWorld witTracking) ∧
      concreteTypedWorld.Inv ndChain0 ∧ concreteTypedWorld.Inv ndChain7 ∧
      LpHolding ndChain0 witTracking.moduleId witInsPool ndInsRecA ndOwnerA 200 ∧
      LpHolding ndChain7 witTracking.moduleId witInsPool ndInsRecA ndOwnerA 200 ∧
      LpHolding ndChain0 witTracking.moduleId witBufPool ndBufRecA ndOwnerA 200 ∧
      LpHolding ndChain7 witTracking.moduleId witBufPool ndBufRecA ndOwnerA 200 ∧
      (∃ a, ndChain7.accts concreteTypedWorld.dexKey = some a ∧ (dexOf a).vaultBalance = 4100) ∧
      (∃ a, ndChain7.accts concreteTypedWorld.vaultKey = some a ∧ a.splAmount = 4100) ∧
      (∃ a, ndChain7.accts witUserTokKey = some a ∧ a.splAmount = 900) ∧
      (∃ a, ndChain7.accts witMktKey = some a ∧ acctMktInsurance a = 600) ∧
      (∃ a, ndChain7.accts witInsPool = some a ∧
        byteArrayReadU64 a.data InsPoolOff.totalShares.toNat = 600) ∧
      (∃ a, ndChain7.accts witBufPool = some a ∧
        byteArrayReadU64 a.data InsPoolOff.totalShares.toNat = 999) ∧
      (∃ a, ndChain7.accts ndRecC = some a ∧ byteArrayReadU32 a.data 0 = MAGIC_CLOSED) ∧
      ∃ (log : List (Snapshot witTracking × Snapshot witTracking)) (sN : Snapshot witTracking),
        sN.chain = ndChain7 ∧ log.length = 7 ∧
        log.map (fun e => (e.1.chain, e.2.chain)) =
          [(ndChain0, ndChain1), (ndChain1, ndChain2), (ndChain2, ndChain3),
           (ndChain3, ndChain4), (ndChain4, ndChain5), (ndChain5, ndChain6),
           (ndChain6, ndChain7)] ∧
        InsPoolTrace witTracking.cap ndSnap0.nav.insurance sN.nav.insurance ∧
        BufferTrace ndSnap0.nav.buffer sN.nav.buffer ∧ sN.nav.Good ∧
        500 * sN.nav.insuranceShares ≤
          ((acctMktInsurance sN.nav.market).toNat + (acctMktInsFronted sN.nav.market).toNat) * 500 ∧
        200 * 500 / 500 ≤
          200 * ((acctMktInsurance sN.nav.market).toNat + (acctMktInsFronted sN.nav.market).toNat) /
            sN.nav.insuranceShares ∧
        (sN.nav.buffer.cumCharged = 0 →
          500 * sN.nav.buffer.totalShares ≤ sN.nav.buffer.cash * 1000 ∧
          200 * 500 / 1000 ≤ 200 * sN.nav.buffer.cash / sN.nav.buffer.totalShares) := by
  obtain ⟨post7, hDisp7W, hP3, hP7, hP5, hP4, hP0, hPL3, hPL7, hPL5, hPL4, hPL0⟩ := wit_dispatch_ok
  have hDisp7 : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx concreteTypedWorld.progId ndChain6 witMetas [witUserKey] witIx
        witTracking.moduleId witCpi) = .ok () post7 := by
    rw [serializeLinkedCoreTx_eq_of_accts_eq (c1 := ndChain6) (c2 := witChain0)
      rfl rfl rfl rfl rfl rfl ndChain6_accts_witMetas]
    exact hDisp7W
  have hB7Tx : AgaveTxBounds ndChain6 witMetas [witUserKey] witIx :=
    agaveTxBounds_of_accts_eq ndChain6_accts_witMetas witBounds
  have hSign7 : ExtendedSignerOk concreteTypedWorld.isOffCurve concreteTypedWorld.allowedSigners
      concreteTypedWorld.allowedInboundPdas [witUserKey] := by
    intro k hk
    have hEq : k = witUserKey := List.mem_singleton.mp hk
    subst hEq
    have hAl : concreteTypedWorld.allowedSigners witUserKey := by
      unfold concreteTypedWorld
      decide
    exact Or.inl ⟨hAl, witUserKey_onCurve⟩
  have hRet5 : ∀ p, ndChain4.accts witTracking.bufPool = some p →
      (byteArrayReadU64 ndIxBufWd 1).toNat <
        (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat := by
    intro p hp
    have hp' : ndChainQ0.accts witBufPool = some p := by
      rw [← ndChain3_accts_eq witBufPool]
      exact hp
    have hP0 : p = ndBufPoolAcct0 := Option.some.inj hp'.symm
    subst hP0
    simp only [ndBufPoolAcct0, byteArrayReadU64_mkBytes]
    decide
  let st1 : FullInterleavedPoolStep concreteTypedWorld witTracking ndChain0 ndChain1 :=
    .requestWithdraw ndMetasReq [witUserKey] ndIxReq witCpi ndPost1 ndStep1_bounds rfl
      (by decide) (by decide) ndStep1_disp
  let st2 : FullInterleavedPoolStep concreteTypedWorld witTracking ndChain1 ndChain2 :=
    .cancelWithdraw ndMetasCan [witUserKey] ndIxCan witCpi ndPost2 ndStep2_bounds rfl
      (by decide) (by decide) ndStep2_disp
  let st3 : FullInterleavedPoolStep concreteTypedWorld witTracking ndChain2 ndChain3 :=
    .requestWithdraw ndMetasReq [witUserKey] ndIxReq witCpi ndPost1 ndStep3_bounds rfl
      (by decide) (by decide) ndStep3_disp
  let st4 : FullInterleavedPoolStep concreteTypedWorld witTracking ndChain3 ndChain4 :=
    .agave (.tick (by decide) rfl)
  let st5 : FullInterleavedPoolStep concreteTypedWorld witTracking ndChain4 ndChain5 :=
    .bufWithdraw ndMetasBufWd [witUserKey] ndIxBufWd witCpi ndPost5 ndStep5_bounds rfl
      (by decide) (by decide) rfl hRet5 ndStep5_disp
  let st6 : FullInterleavedPoolStep concreteTypedWorld witTracking ndChain5 ndChain6 :=
    .closeReceipt ndMetasClose [ndOwnerC] ndIxClose witCpi ndPost6 ndStep6_bounds rfl
      (by decide) (by decide) ndStep6_disp
  let st7 : FullInterleavedPoolStep concreteTypedWorld witTracking ndChain6
      (commitTx ndChain6 witMetas [witUserKey] post7) :=
    .insDeposit witMetas [witUserKey] witIx witCpi post7 hB7Tx rfl
      (by decide) (by decide) rfl hSign7 hDisp7
  let tr : FullInterleavedPoolTrace concreteTypedWorld witTracking ndChain0
      (commitTx ndChain6 witMetas [witUserKey] post7) :=
    .snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.refl ndChain0) st1) st2) st3) st4) st5) st6) st7
  have pRefl : ∀ {k : Pubkey} {c : AccountDb},
      TraceProtectsLpRec (w := concreteTypedWorld) (t := witTracking) k (.refl c) :=
    fun {k c} => by
      unfold TraceProtectsLpRec
      exact trivial
  have pSnoc : ∀ {k : Pubkey} {c0 c1 c2 : AccountDb}
      {pre : FullInterleavedPoolTrace concreteTypedWorld witTracking c0 c1}
      {st : FullInterleavedPoolStep concreteTypedWorld witTracking c1 c2},
      TraceProtectsLpRec k pre → StepProtectsLpRec k st → TraceProtectsLpRec k (.snoc pre st) :=
    fun h1 h2 => by
      unfold TraceProtectsLpRec
      exact ⟨h1, h2⟩
  have hProtIns : TraceProtectsLpRec ndInsRecA tr :=
    pSnoc (pSnoc (pSnoc (pSnoc (pSnoc (pSnoc (pSnoc pRefl
      (show metaIsWritable ndMetasReq ndInsRecA = false by decide))
      (show metaIsWritable ndMetasCan ndInsRecA = false by decide))
      (show metaIsWritable ndMetasReq ndInsRecA = false by decide))
      (show True from trivial))
      (show metaIsWritable ndMetasBufWd ndInsRecA = false by decide))
      (show metaIsWritable ndMetasClose ndInsRecA = false by decide))
      (show metaIsWritable witMetas ndInsRecA = false by decide)
  have hProtBuf : TraceProtectsLpRec ndBufRecA tr :=
    pSnoc (pSnoc (pSnoc (pSnoc (pSnoc (pSnoc (pSnoc pRefl
      (show metaIsWritable ndMetasReq ndBufRecA = false by decide))
      (show metaIsWritable ndMetasCan ndBufRecA = false by decide))
      (show metaIsWritable ndMetasReq ndBufRecA = false by decide))
      (show True from trivial))
      (show metaIsWritable ndMetasBufWd ndBufRecA = false by decide))
      (show metaIsWritable ndMetasClose ndBufRecA = false by decide))
      (show metaIsWritable witMetas ndBufRecA = false by decide)
  have hDex0 : (mktOf ndSnap0.nav.market).dex = concreteTypedWorld.dexKey := by
    unfold ndSnap0 mktOf Market.readBytes
    simp only [witMktAcct, byteArrayReadPubkey_mkBytes]
    decide
  have hZero0 : ResolvedFrontedZero ndSnap0.nav.market := by
    intro hRes
    have hAct : acctMktStatus ndSnap0.nav.market = STATUS_ACTIVE := by
      unfold ndSnap0 acctMktStatus
      simp only [witMktAcct, byteArrayRead_mkBytes]
      decide
    rw [hAct] at hRes
    exact absurd hRes (by decide)
  obtain ⟨hLpIns7, log, sN, hChN, hInv7, hLen, hChs, hInsTr, hBufTr, hGoodN, -, -, hBufND, -⟩ :=
    lp_no_dilution_over_full_interleaved_trace tr witEnv nd_core_ne_sys hProtIns ndLpIns0
      ndChain0_inv ndSnap0 rfl hDex0 hZero0 (by decide) (by decide)
  obtain ⟨hLpBuf7, -⟩ :=
    lp_no_dilution_over_full_interleaved_trace tr witEnv nd_core_ne_sys hProtBuf ndLpBuf0
      ndChain0_inv ndSnap0 rfl hDex0 hZero0 (by decide) (by decide)
  have hB3 := nd_commit7_readU64 post7 3 concreteTypedWorld.dexKey 136 Dex.vaultBalanceOff.toNat 4100
    (by decide) (by decide) rfl rfl hPL3 rfl (by decide) (by decide) hP3
  have hB7 := nd_commit7_readU64 post7 7 concreteTypedWorld.vaultKey 165 64 4100
    (by decide) (by decide) rfl rfl hPL7 rfl (by decide) (by decide) hP7
  have hB5 := nd_commit7_readU64 post7 5 witUserTokKey 165 64 900
    (by decide) (by decide) rfl rfl hPL5 rfl (by decide) (by decide) hP5
  have hB4 := nd_commit7_readU64 post7 4 witMktKey 464 Market.insuranceOff.toNat 600
    (by decide) (by decide) rfl rfl hPL4 rfl (by decide) (by decide) hP4
  have hB0 := nd_commit7_readU64 post7 0 witInsPool 168 InsPoolOff.totalShares.toNat 600
    (by decide) (by decide) rfl rfl hPL0 rfl (by decide) (by decide) hP0
  have hBuf999 : ∃ a, (commitTx ndChain6 witMetas [witUserKey] post7).accts witBufPool = some a ∧
      byteArrayReadU64 a.data InsPoolOff.totalShares.toNat = 999 := by
    have hRO7 : metaIsWritable witMetas witBufPool = false := by decide
    have hRO6 : metaIsWritable ndMetasClose witBufPool = false := by decide
    refine ⟨ndBufPoolAcct1, ?_, ?_⟩
    · rw [commitTx_readOnly_eq ndChain6 witMetas [witUserKey] post7 hRO7,
        ndChain6, commitTx_readOnly_eq ndChain5 ndMetasClose [ndOwnerC] ndPost6 hRO6,
        ndChain5_accts_eq witBufPool]
      rfl
    · simp only [ndBufPoolAcct1, byteArrayReadU64_mkBytes]
      decide
  have hClosedC : ∃ a, (commitTx ndChain6 witMetas [witUserKey] post7).accts ndRecC = some a ∧
      byteArrayReadU32 a.data 0 = MAGIC_CLOSED := by
    obtain ⟨a, ha, hMag⟩ := ndChain6_recC_closed
    have hRO7 : metaIsWritable witMetas ndRecC = false := by decide
    exact ⟨a, (commitTx_readOnly_eq ndChain6 witMetas [witUserKey] post7 hRO7).trans ha, hMag⟩
  have hMkt600 : (acctMktInsurance sN.nav.market).toNat = 600 := by
    obtain ⟨a, ha, hV⟩ := hB4
    have hEq : sN.nav.market = a := Option.some.inj ((hChN ▸ sN.bound.market).symm.trans ha)
    rw [hEq]
    change (byteArrayReadU64 a.data Market.insuranceOff.toNat).toNat = 600
    rw [hV]
    rfl
  have hInsSh600 : sN.nav.insuranceShares = 600 := by
    obtain ⟨a, ha, hV⟩ := hB0
    obtain ⟨p, hp, -, -, -, -, -, -, hSh⟩ := sN.bound.insurancePool
    have hEq : p = a := Option.some.inj ((hChN ▸ hp).symm.trans ha)
    rw [← hSh, hEq, hV]
    rfl
  have hIComb : 500 * sN.nav.insuranceShares ≤
      ((acctMktInsurance sN.nav.market).toNat + (acctMktInsFronted sN.nav.market).toNat) * 500 := by
    rw [hMkt600, hInsSh600]
    omega
  have hIDiv : 200 * 500 / 500 ≤
      200 * ((acctMktInsurance sN.nav.market).toNat + (acctMktInsFronted sN.nav.market).toNat) /
        sN.nav.insuranceShares := by
    rw [hMkt600, hInsSh600]
    omega
  refine ⟨post7, ⟨witEnv⟩, ndChain0_inv, hInv7, ndLpIns0, hLpIns7, ndLpBuf0, hLpBuf7,
    hB3, hB7, hB5, hB4, hB0, hBuf999, hClosedC,
    log, sN, hChN, hLen, hChs, hInsTr, hBufTr, hGoodN, hIComb, hIDiv, hBufND⟩

#print axioms concrete_lp_no_dilution_multi_step_witness
end Percolator.Verify.TypedInsNoDilutionWitness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsNoDilutionWitness."
