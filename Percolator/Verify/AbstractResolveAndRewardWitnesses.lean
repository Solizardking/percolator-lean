import Percolator.Verify.AbstractResolveFrontedDebt
import Percolator.Verify.AbstractResolveRewardSinkFixture
import LeanSVM.Verify.Hygiene

/-!
Concrete non-vacuity witnesses for Issue #166 (resolved winner Op 16 + Op 17) and Issue #147 (wSOL burn sink).
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractResolveAndRewardWitnesses

section ResolveWinnerWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.Core
open Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractResolveFrontedDebt
open Percolator.Verify.TypedPnlSolvent Percolator.Verify.TypedOutageExit
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractCpiWitnessKit

local notation "mRd" => Market.readBytes
local notation "pRd" => PortfolioHeader.readBytes

def wPid : Pubkey := ⟨10, 0, 0, 0⟩
def wDexKey : Pubkey := ⟨11, 0, 0, 0⟩
def wMktKey : Pubkey := ⟨12, 0, 0, 0⟩
def wPflKey : Pubkey := ⟨13, 0, 0, 0⟩
def wOwnKey : Pubkey := ⟨14, 0, 0, 0⟩

private def wDexPieces (pool : UInt64) : List BufPiece :=
  [.u32 MAGIC_DEX, .zeros 68, .word 2, .word 0, .word (100 + pool), .word 100,
   .word 0, .word pool, .zeros 16]
private def wMktPieces (pool : UInt64) : List BufPiece :=
  [.u32 MAGIC_MARKET, .u8 STATUS_WINDDOWN, .zeros 3, .word 1, .pub wDexKey, .zeros 128,
   .word pool, .zeros 8, .word 20, .zeros 264]
private def wMkt1Pieces (pool : UInt64) : List BufPiece :=
  [.u32 MAGIC_MARKET, .u8 STATUS_RESOLVED, .zeros 3, .word 1, .pub wDexKey, .zeros 128,
   .word pool, .zeros 8, .word 20, .zeros 72, .word pool, .word 20, .zeros 176]
private def wPflPieces : List BufPiece :=
  [.u32 MAGIC_PORTFOLIO, .zeros 20, .pub wDexKey, .pub wOwnKey, .word 100, .zeros 48,
   .u8 1, .u8 SIDE_FLAT, .zeros 6, .word 1, .pub wMktKey, .zeros 16, .word 20, .zeros 32,
   .zeros (7 * 104)]
private def wDexData (pool : UInt64) : ByteArray := baOfPieces (wDexPieces pool)
private def wMktData (pool : UInt64) : ByteArray := baOfPieces (wMktPieces pool)
private def wPflData : ByteArray := baOfPieces wPflPieces
private def wDexAcct (pool : UInt64) : ChainAcct := mkAcct wDexKey wPid 1 (wDexData pool)
private def wMktAcct (pool : UInt64) : ChainAcct := mkAcct wMktKey wPid 1 (wMktData pool)
private def wPflAcct : ChainAcct := mkAcct wPflKey wPid 1 wPflData
def wChain (pool : UInt64) : Chain := mkChain 100 [wDexAcct pool, wMktAcct pool, wPflAcct]
private def wChain1 (pool : UInt64) : Chain :=
  mkChain 100 [wDexAcct pool, mkAcct wMktKey wPid 1 (baOfPieces (wMkt1Pieces pool)), wPflAcct]
private def mkSpec (k : Pubkey) (dlen : UInt64) : SerializedAccSpec :=
  { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 1, isExecutable := 0,
    key := k, owner := wPid, lamports := 1, dataLen := dlen }
private def wSpecs16 : List SerializedAccSpec := [mkSpec wDexKey 136, mkSpec wMktKey 464]
private def wSpecs17 : List SerializedAccSpec :=
  [mkSpec wDexKey 136, mkSpec wMktKey 464, mkSpec wPflKey 976]
private def wDpairs16 (pool : UInt64) : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(wDexPieces pool, 136, mkSpec wDexKey 136), (wMktPieces pool, 464, mkSpec wMktKey 464)]
private def wDpairs17 (pool : UInt64) : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(wDexPieces pool, 136, mkSpec wDexKey 136), (wMkt1Pieces pool, 464, mkSpec wMktKey 464),
   (wPflPieces, 976, mkSpec wPflKey 976)]
private def wFast16 (pool : UInt64) : SvmState :=
  fastSerializeTx (wChain pool) wSpecs16 (wDpairs16 pool) 2 (totalAccsBytes wSpecs16) resolveIx wPid
private def wFast17 (pool : UInt64) : SvmState :=
  fastSerializeTx (wChain1 pool) wSpecs17 (wDpairs17 pool) 3 (totalAccsBytes wSpecs17) op17Ix wPid

private theorem wFast16_eq (pool : UInt64)
    (hSp : txAccSpecs (wChain pool) (resolveMetas wDexKey wMktKey) [] = wSpecs16) :
    serializeTx (wChain pool) (resolveMetas wDexKey wMktKey) [] resolveIx wPid = wFast16 pool := by
  have hNe01 : (wDexKey == wMktKey) = false := by decide
  have h0 : ((wChain pool).acctOrEmpty wDexKey).data = wDexData pool := by
    simp only [Chain.acctOrEmpty, wChain, mkChain_accts, List.find?_cons, wDexAcct, mkAcct, beq_self_eq_true]
  have h1 : ((wChain pool).acctOrEmpty wMktKey).data = wMktData pool := by
    simp only [Chain.acctOrEmpty, wChain, mkChain_accts, List.find?_cons, wDexAcct, wMktAcct, mkAcct, hNe01,
      beq_self_eq_true]
  apply fastSerializeMem_eq_serializeTx (wChain pool) (resolveMetas wDexKey wMktKey) [] resolveIx wPid
    wSpecs16 (wDpairs16 pool) 2 (totalAccsBytes wSpecs16) hSp rfl ?_ rfl rfl
  intro j h1j _
  simp only [resolveMetas, wSpecs16, wDpairs16, List.zip_cons_cons, List.zip_nil_right]
  match j, h1j with
  | 0, _ => exact ⟨h0, by simp [wDexPieces, piecesLen, BufPiece.len], rfl⟩
  | 1, _ => exact ⟨h1, by simp [wMktPieces, piecesLen, BufPiece.len], rfl⟩

private theorem wFast17_eq (pool : UInt64)
    (hSp : txAccSpecs (wChain1 pool) (op17Metas wDexKey wMktKey wPflKey) [] = wSpecs17) :
    serializeTx (wChain1 pool) (op17Metas wDexKey wMktKey wPflKey) [] op17Ix wPid = wFast17 pool := by
  have hNe01 : (wDexKey == wMktKey) = false := by decide
  have hNe02 : (wDexKey == wPflKey) = false := by decide
  have hNe12 : (wMktKey == wPflKey) = false := by decide
  have h0 : ((wChain1 pool).acctOrEmpty wDexKey).data = wDexData pool := by
    simp only [Chain.acctOrEmpty, wChain1, mkChain_accts, List.find?_cons, wDexAcct, mkAcct, beq_self_eq_true]
  have h1 : ((wChain1 pool).acctOrEmpty wMktKey).data = baOfPieces (wMkt1Pieces pool) := by
    simp only [Chain.acctOrEmpty, wChain1, mkChain_accts, List.find?_cons, wDexAcct, mkAcct, hNe01, beq_self_eq_true]
  have h2 : ((wChain1 pool).acctOrEmpty wPflKey).data = wPflData := by
    simp only [Chain.acctOrEmpty, wChain1, mkChain_accts, List.find?_cons, wDexAcct, wPflAcct, mkAcct, hNe02,
      hNe12, beq_self_eq_true]
  apply fastSerializeMem_eq_serializeTx (wChain1 pool) (op17Metas wDexKey wMktKey wPflKey) []
    op17Ix wPid wSpecs17 (wDpairs17 pool) 3 (totalAccsBytes wSpecs17) hSp rfl ?_ rfl rfl
  intro j h1j _
  simp only [op17Metas, wSpecs17, wDpairs17, List.zip_cons_cons, List.zip_nil_right]
  match j, h1j with
  | 0, _ => exact ⟨h0, by simp [wDexPieces, piecesLen, BufPiece.len], rfl⟩
  | 1, _ => exact ⟨h1, by simp [wMkt1Pieces, piecesLen, BufPiece.len], rfl⟩
  | 2, _ => exact ⟨h2, by simp [wPflPieces, piecesLen, BufPiece.len], rfl⟩

private abbrev WinnerWitnessPost (pool cap : UInt64) (u : Nat) : Prop :=
  MarketDebtHistory (wChain pool) wPid (fun _ => []) (fun _ => u) ∧
  ∃ (t16 t17 : SvmState) (m16 f17 : ChainAcct),
    Core.dispatch ACC_MEM_LO (serializeTx (wChain pool) (resolveMetas wDexKey wMktKey) [] resolveIx wPid) = .ok () t16 ∧
    let c1 := commitTx (wChain pool) (resolveMetas wDexKey wMktKey) [] t16
    c1.accts wMktKey = some m16 ∧ (mRd m16.data).resolvedNum = pool ∧ (mRd m16.data).resolvedDen = 20 ∧
    Core.dispatch ACC_MEM_LO (serializeTx c1 (op17Metas wDexKey wMktKey wPflKey) [] op17Ix wPid) = .ok () t17 ∧
    (commitTx c1 (op17Metas wDexKey wMktKey wPflKey) [] t17).accts wPflKey = some f17 ∧
    (pRd f17.data).capital = cap

private theorem wChain_debtHistory (pool : UInt64) (u : Nat) (hLe : 20 ≤ pool.toNat + u)
    (hR : (mRd (wMktData pool)).realizedPool = pool) (hP : (mRd (wMktData pool)).totalPosPnl = 20)
    (hF : (mRd (wMktData pool)).insFronted = 0)
    (hRL : (mRd (wMktData pool)).rawBasisLong = 0) (hRS : (mRd (wMktData pool)).rawBasisShort = 0) :
    MarketDebtHistory (wChain pool) wPid (fun _ => []) (fun _ => u) := by
  intro key a ha hMkt
  rw [wChain, mkChain_accts] at ha
  simp only [wDexAcct, wMktAcct, wPflAcct, List.find?_cons] at ha
  split at ha
  · cases Option.some.inj ha
    have hSz : (wDexData pool).size = 136 :=
      (baOfPieces_size _).trans (by simp [wDexPieces, piecesLen, BufPiece.len])
    exact absurd (hMkt.2.1.symm.trans hSz) (by decide)
  · split at ha
    · cases Option.some.inj ha
      have hrl : (mktOf (wMktAcct pool)).rawBasisLong.toNat = sideRaw SIDE_LONG [] := by
        change (mRd (wMktData pool)).rawBasisLong.toNat = sideRaw SIDE_LONG []
        rw [hRL]
        rfl
      have hrs : (mktOf (wMktAcct pool)).rawBasisShort.toNat = sideRaw SIDE_SHORT [] := by
        change (mRd (wMktData pool)).rawBasisShort.toNat = sideRaw SIDE_SHORT []
        rw [hRS]
        rfl
      refine ⟨?_, Or.inr hF, hrl, hrs⟩
      unfold FrontedDebtInv unrealLong unrealShort sideUnreal
      simp only [mktOf, mkAcct, hR, hP, hF, UInt64.toNat_zero, Int.natCast_zero,
        Int.add_zero, List.filter_nil, List.map_nil, List.sum_nil]
      have h20 : (20 : UInt64).toNat = 20 := rfl
      exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
    · split at ha
      · cases Option.some.inj ha
        have hSz : wPflData.size = 976 := by decide +kernel
        exact absurd (hMkt.2.1.symm.trans hSz) (by decide)
      · cases ha

private theorem wChain_witness_of (pool cap : UInt64) (u : Nat)
    (hDebt : MarketDebtHistory (wChain pool) wPid (fun _ => []) (fun _ => u))
    (hSer16 : serializeTx (wChain pool) (resolveMetas wDexKey wMktKey) [] resolveIx wPid = wFast16 pool)
    (hRun16 : checkedResult (Core.dispatch ACC_MEM_LO (wFast16 pool))
      (fun t => commitCheck (wChain pool) (resolveMetas wDexKey wMktKey) [] t.mem
        (wChain1 pool) [wDexKey, wMktKey] = true) = true)
    (hRes : (mRd (baOfPieces (wMkt1Pieces pool))).resolvedNum = pool ∧
      (mRd (baOfPieces (wMkt1Pieces pool))).resolvedDen = 20)
    (hSer17 : serializeTx (wChain1 pool) (op17Metas wDexKey wMktKey wPflKey) [] op17Ix wPid = wFast17 pool)
    (hRun17 : checkedResult (Core.dispatch ACC_MEM_LO (wFast17 pool))
      (fun t => ((commitTx (wChain1 pool) (op17Metas wDexKey wMktKey wPflKey) [] t).accts
        wPflKey).map (fun a => (pRd a.data).capital) = some cap) = true) :
    WinnerWitnessPost pool cap u := by
  refine ⟨hDebt, ?_⟩
  obtain ⟨t16, hOk16, hChk16⟩ := checkedResult_ok hRun16
  obtain ⟨t17, hOk17, hCap⟩ := checkedResult_ok hRun17
  have hC1 : commitTx (wChain pool) (resolveMetas wDexKey wMktKey) [] t16 = wChain1 pool := by
    apply commitTx_eq_of_commitCheck hChk16
    intro k hk
    simp only [resolveMetas, metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
      Bool.and_true, Bool.or_eq_false_iff] at hk
    simp only [wChain, wChain1, mkChain_accts, List.find?_cons, wDexAcct, wMktAcct, mkAcct,
      hk.1, hk.2]
  have hm1 : (wChain1 pool).accts wMktKey = some (mkAcct wMktKey wPid 1 (baOfPieces (wMkt1Pieces pool))) := by
    have n1 : (wDexKey == wMktKey) = false := by decide
    simp only [wChain1, mkChain_accts, List.find?_cons, wDexAcct, mkAcct, n1, beq_self_eq_true]
  obtain ⟨f17, hF17, hCap⟩ := Option.map_eq_some_iff.mp hCap
  refine ⟨t16, t17, mkAcct wMktKey wPid 1 (baOfPieces (wMkt1Pieces pool)), f17,
    hSer16 ▸ hOk16, ?_⟩
  rw [hC1]
  exact ⟨hm1, hRes.1, hRes.2, hSer17 ▸ hOk17, hF17, hCap⟩

theorem concrete_zero_debt_full_payout_witness : WinnerWitnessPost 20 120 0 :=
  wChain_witness_of 20 120 0
    (wChain_debtHistory 20 0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (wFast16_eq 20 (by decide +kernel)) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩
    (wFast17_eq 20 (by decide +kernel)) (by decide +kernel)

theorem concrete_nonzero_debt_haircut_witness : WinnerWitnessPost 15 115 5 :=
  wChain_witness_of 15 115 5
    (wChain_debtHistory 15 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (wFast16_eq 15 (by decide +kernel)) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩
    (wFast17_eq 15 (by decide +kernel)) (by decide +kernel)

end ResolveWinnerWitness

section RewardSinkWitness

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountVerifiedTrace Percolator.Verify.AbstractRewardTraceInv
open Percolator.Verify.AbstractRewardAccountLiveness Percolator.Verify.AbstractRewardAccountNativePost
open Percolator.Verify.AbstractRewardAccountBurnSettle Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractResolveRewardReachable Percolator.Verify.AbstractResolveRewardSinkFixture
open Percolator.Verify.AbstractCpiWitnessKit

local notation "vCfg" => AccountView.dataPtr (wView wCfgKey)
local notation "vEp" => AccountView.dataPtr (wView wEpKey)
local notation "vEsc" => AccountView.dataPtr (wView wEscKey)

theorem completeRewardDbTrace_settleEpoch_liveness_wsol_sink_witness :
    CompleteRewardDbInv wAuth wLayout wDb0 ∧ CompleteRewardDbTrace wAuth wLayout wDb0 wLayout wDb ∧
    wS.readU8 (vCfg + RewOff.burnMode) = 1 ∧ wS.readU64 (vEp + EpochOff.totalBids) = 100 ∧
    ∃ w, RewardModule.dispatch ACC_MEM_LO wS = .ok () w ∧
      SettlePostNative (wView wCfgKey) (wView wEpKey) (wView wEscKey) (wPtr 4) (wPtr 6) wS w ∧
      (w.readU64 (vEp + EpochOff.quotePaid)).toNat = 500 ∧
      w.readU64 (vEsc + SPL_TOKEN_AMOUNT_OFF) = 0 ∧ w.readU64 ((wPtr 6).dataPtr + SPL_TOKEN_AMOUNT_OFF) = 100 ∧
      w.readU64 (wView wEscKey + 72) = 2039280 ∧ w.readU64 (wPtr 6 + 72) = 2039380 := by
  have hSerN : wS = wN := wSerN_eq
  have hSer : wTx.serialize wLayout wDb = wN := wSerN_eq
  have hBurnMode : wS.readU8 (vCfg + RewOff.burnMode) = 1 := hSerN ▸ by decide +kernel
  have hTotBids : wS.readU64 (vEp + EpochOff.totalBids) = 100 := hSerN ▸ by decide +kernel
  have hPot : wS.readU64 (vEp + EpochOff.quotePot) = 1000 := hSerN ▸ by decide +kernel
  have hVirt : wS.readU64 (vEp + EpochOff.virtBids) = 100 := hSerN ▸ by decide +kernel
  have hEscBal : wS.readU64 (vEsc + SPL_TOKEN_AMOUNT_OFF) = 100 := hSerN ▸ by decide +kernel
  have hSinkBal : wS.readU64 ((wPtr 6).dataPtr + SPL_TOKEN_AMOUNT_OFF) = 0 := hSerN ▸ by decide +kernel
  have hEscLam : wS.readU64 (wView wEscKey + 72) = 2039380 := hSerN ▸ by decide +kernel
  have hSinkLam : wS.readU64 (wPtr 6 + 72) = 2039280 := hSerN ▸ by decide +kernel
  have hReqN : VerifiedSettleRequest wN (wView wLayout.cfgKey) (wView wEpKey)
      (wView wLayout.targetEscrowKey) (wPtr 4) (wPtr 5) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨by decide, by decide⟩, by decide, ?_, ?_⟩
    all_goals try exact decide_eq_true (pkEqb_eq (by decide +kernel))
    all_goals decide +kernel
  let pidPtr : Ptr := afterAccsPtr ACC_MEM_LO wSpecs + 8 + 1
  let hDisp : DispatchAt ACC_MEM_LO (wTx.serialize wLayout wDb) (wView wLayout.cfgKey) 3 :=
    ⟨9, ⟨afterAccsPtr ACC_MEM_LO wSpecs + 8, 1⟩, pidPtr,
      hSer ▸ wView_cfg ▸ wParseN, by decide, hSer ▸ by decide +kernel⟩
  have hGuardsN : SettleGuards wN 9 (wView wLayout.cfgKey) (wView wEpKey) (wPtr 2)
      (wView wLayout.targetEscrowKey) (wPtr 4) (wPtr 5) pidPtr := by
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try exact decide_eq_true (pkEqb_eq (by decide +kernel))
    all_goals decide +kernel
  have hCsN : (wView wLayout.cfgKey).nextCursor wN = .ok (wView wEpKey) wN ∧
      (wView wEpKey).nextCursor wN = .ok (wPtr 2) wN ∧
      (wPtr 2).nextCursor wN = .ok (wView wLayout.targetEscrowKey) wN ∧
      (wView wLayout.targetEscrowKey).nextCursor wN = .ok (wPtr 4) wN ∧
      (wPtr 4).nextCursor wN = .ok (wPtr 5) wN :=
    ⟨(nextCursor_ok_iff (wView wCfgKey) (wView wEpKey) wN wN).mpr ⟨rfl, by decide +kernel⟩,
      (nextCursor_ok_iff (wView wEpKey) (wPtr 2) wN wN).mpr ⟨rfl, by decide +kernel⟩,
      (nextCursor_ok_iff (wPtr 2) (wView wEscKey) wN wN).mpr ⟨rfl, by decide +kernel⟩,
      (nextCursor_ok_iff (wView wEscKey) (wPtr 4) wN wN).mpr ⟨rfl, by decide +kernel⟩,
      (nextCursor_ok_iff (wPtr 4) (wPtr 5) wN wN).mpr ⟨rfl, by decide +kernel⟩⟩
  obtain ⟨w, hRun, hPost⟩ := completeRewardDbTrace_settleEpoch_liveness_wsol_sink wPre wInv0 wTrace
    (hSer ▸ hReqN) hDisp
    (by dsimp only [hDisp]
        exact hSer ▸ hGuardsN)
    (hSer ▸ hCsN) (by decide : ((9 : UInt64) ≥ 7) = true)
    (hTotBids ▸ by decide) ((show wLayout.cfgKey = wCfgKey from rfl) ▸ hBurnMode ▸ by decide)
    (hSer ▸ by decide +kernel)
  rw [show wLayout.targetEscrowKey = wEscKey from rfl, show wLayout.cfgKey = wCfgKey from rfl] at hPost
  exact ⟨wInv0, wTrace, hBurnMode, hTotBids, w, hRun, hPost,
    by rw [hPost.2.1, hPot, hTotBids, hVirt]
       decide,
    by simp [hPost.2.2.2.2.2.2.2.2.2.2.1, hEscBal, hTotBids],
    by simp [hPost.2.2.2.2.2.2.2.2.2.2.2.1, hSinkBal, hTotBids],
    by simp [hPost.2.2.2.2.2.2.2.2.2.2.2.2.1, hEscLam, hTotBids],
    by simp [hPost.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSinkLam, hTotBids]⟩

end RewardSinkWitness

end Percolator.Verify.AbstractResolveAndRewardWitnesses

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveAndRewardWitnesses."
