import Percolator.Verify.TypedResolveWinnerClaimStep

/-!
# Compiled Op 16 + Op 17 (`ResolveMarket` → `ClaimResolved`) Winner Payout & Haircut Bounds (Issue #166)

Composes `genesis_dispatch_resolveMarket_winner_haircut_le_trace_debt` (Op 16) with compiled
Op 17 (`ClaimResolved`) over `Core.dispatch` for zero-debt full payout and multi-winner haircut bounds.
-/

namespace Percolator.Verify.TypedResolveWinnerClaim

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedGenesisReachable
open Percolator.Verify.TypedResolveFrontedDebt Percolator.Verify.TypedPnlSolvent
open Percolator.Verify.AbstractResolveDebtBase Percolator.Verify.AbstractResolveDebtSteps
open Percolator.Verify.AbstractResolveDebtTrace Percolator.Verify.AbstractResolveDebtTraceNoSat
open Percolator.Verify.TypedResolveWinnerHaircut Percolator.Verify.TypedResolveWinnerMath
open Percolator.Verify.TypedResolveWinnerClaimStep
open Percolator.Verify.AbstractTradeWire1 Percolator.Verify.TypedTradeAndLiqSpecs
open LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitFrame

/-- Derived accounting record for one compiled Op 17 (`ClaimResolved`) step. -/
structure ClaimStepRec where
  pflKey  : Pubkey
  pPre    : ChainAcct
  pPost   : ChainAcct
  slotIdx : UInt64
  posPnl  : UInt64
  pay     : UInt64
  capPre  : UInt64
  capPost : UInt64

/-- Any finite sequence of raw compiled `Core.dispatch` Op 17 (`ClaimResolved`) transactions
against a resolved market `mktKey` (zero accounting premises in the trace constructor). -/
inductive ClaimResolvedTrace (w : TypedWorld) (mktKey : Pubkey) :
    List (List TxAccMeta × List Pubkey × ByteArray) → AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) : ClaimResolvedTrace w mktKey [] c c
  | step {txs : List (List TxAccMeta × List Pubkey × ByteArray)} {c0 c1 : AccountDb}
      {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {t : SvmState}
      {n : UInt64} {first : AccountView} {slice : LeanSVM.ByteSlice} {program : Ptr}
      (tr : ClaimResolvedTrace w mktKey txs c0 c1)
      (bounds : AgaveTxBounds c1 metas signers ix)
      (parse : LeanSVM.Input.parseIxOnly ACC_MEM_LO (serializeTx c1 metas signers ix w.progId) =
        .ok (n, first, slice, program) (serializeTx c1 metas signers ix w.progId))
      (length : 1 ≤ slice.len.toNat)
      (opcode : (serializeTx c1 metas signers ix w.progId).readU8 slice.ptr = 17)
      (run : Core.dispatch ACC_MEM_LO (serializeTx c1 metas signers ix w.progId) = .ok () t)
      (hMktKey : (metas.getD 1 ⟨Pubkey.zero, false⟩).key = mktKey) :
      ClaimResolvedTrace w mktKey (txs ++ [(metas, signers, ix)]) c0 (commitTx c1 metas signers t)

/-- Inductive summary derived solely from compiled Op 17 `Core.dispatch` steps: preserves
`(resolvedNum, resolvedDen, marketId)`, telescopes `∑ posPnl_i` into `startMkt.totalPosPnl`,
and derives `findLegIdx`, exact `resolvedPayout`, and exact `capital` credit for every step. -/
theorem claimResolvedTrace_summary {w : TypedWorld} {mktKey : Pubkey}
    {txs : List (List TxAccMeta × List Pubkey × ByteArray)} {c0 cN : AccountDb} {m0 : ChainAcct}
    (tr : ClaimResolvedTrace w mktKey txs c0 cN)
    (hm0 : c0.accts mktKey = some m0)
    (hSt0 : (mktOf m0).status = STATUS_RESOLVED)
    (hFr0 : (mktOf m0).insFronted = 0) :
    ∃ (claims : List ClaimStepRec) (mN : ChainAcct),
      claims.length = txs.length ∧
      cN.accts mktKey = some mN ∧
      (mktOf mN).status = STATUS_RESOLVED ∧
      (mktOf mN).insFronted = 0 ∧
      (mktOf mN).marketId = (mktOf m0).marketId ∧
      (mktOf mN).resolvedNum = (mktOf m0).resolvedNum ∧
      (mktOf mN).resolvedDen = (mktOf m0).resolvedDen ∧
      (claims.map (fun r => r.posPnl.toNat)).sum + (mktOf mN).totalPosPnl.toNat =
        (mktOf m0).totalPosPnl.toNat ∧
      (∀ r ∈ claims,
        r.slotIdx.toNat < 8 ∧
        findLegIdx r.pPre (mktOf m0).marketId = some r.slotIdx.toNat ∧
        r.posPnl = (legOf r.pPre r.slotIdx.toNat).posPnl ∧
        r.capPre = (pflOf r.pPre).capital ∧
        r.capPost = (pflOf r.pPost).capital ∧
        r.pay.toNat = r.posPnl.toNat * (mktOf m0).resolvedNum.toNat / (mktOf m0).resolvedDen.toNat ∧
        r.capPost = r.capPre + r.pay ∧
        r.capPost.toNat = r.capPre.toNat + r.pay.toNat) := by
  induction tr with
  | refl c =>
    exact ⟨[], m0, rfl, hm0, hSt0, hFr0, rfl, rfl, rfl, by simp, fun _ h => nomatch h⟩
  | @step txs c0 c1 metas signers ix t n first slice program
      tr bounds parse length opcode run hMktKey ih =>
    obtain ⟨claims, m1, hLen1, hm1, hSt1, hFr1, hMid1, hNum1, hDen1, hSum1, hAll1⟩ := ih hm0
    have hRun17 : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
        (serializeTx c1 metas signers ix w.progId) = .ok () t := by
      rw [TypedChainComposition.dispatch_eq_route parse length, opcode] at run
      exact run
    have hFrStep : ∀ m, c1.accts (metas.getD 1 ⟨Pubkey.zero, false⟩).key = some m →
        (mktOf m).insFronted = 0 := by
      intro m hm
      rw [hMktKey, hm1] at hm
      cases Option.some.inj hm
      exact hFr1
    obtain ⟨u, mPost, pPost, idx, pay, hi, hFind, hmPost, hpPost, -,
      hPay, hCapEq, hCapNat, hSt2, hNum2, hDen2, hTot2, hFr2, hMid2⟩ :=
      compiled_claimResolved_payout_effect bounds hRun17 hFrStep
    have hKey1 : u.b.key 1 = mktKey := by
      have h1 : 1 < metas.length := Nat.lt_of_lt_of_le (by decide) u.b.hLen
      simpa [List.getD, h1, TxSlotBundle.key, TxSlotBundle.accMeta] using hMktKey
    have hMPreEq : u.oM = m1 := Option.some.inj ((hKey1 ▸ u.hM).symm.trans hm1)
    let stepRec : ClaimStepRec :=
      ⟨u.b.key 2, u.oP, pPost, idx, (legOf u.oP idx.toNat).posPnl, pay,
        (pflOf u.oP).capital, (pflOf pPost).capital⟩
    refine ⟨claims ++ [stepRec], mPost, by simp [hLen1], hKey1 ▸ hmPost, hSt2, hFr2,
      hMid2.trans ((congrArg (fun a => (mktOf a).marketId) hMPreEq).trans hMid1),
      hNum2.trans ((congrArg (fun a => (mktOf a).resolvedNum) hMPreEq).trans hNum1),
      hDen2.trans ((congrArg (fun a => (mktOf a).resolvedDen) hMPreEq).trans hDen1), ?_, ?_⟩
    · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have hTot1 : (mktOf mPost).totalPosPnl.toNat + stepRec.posPnl.toNat = (mktOf m1).totalPosPnl.toNat := by
        rw [← hMPreEq]
        exact hTot2
      omega
    · intro r hr
      rcases List.mem_append.mp hr with hOld | hNew
      · exact hAll1 r hOld
      · have hrEq := List.mem_singleton.mp hNew
        subst hrEq
        refine ⟨hi, ?_, rfl, rfl, rfl, ?_, hCapEq, hCapNat⟩
        · rw [← hMid1, ← hMPreEq]
          exact hFind
        · rw [hPay, resolvedPayout, hMPreEq, hNum1, hDen1]

/-- Headline #2a (Issue #166): Zero-debt full payout theorem (compiled Op 16 + Op 17). -/
theorem genesis_resolveMarket_claimResolved_zero_debt_full_payout (w : TypedWorld)
    {c0 c1 cN : AccountDb} {initSigners : List Pubkey} {mintKey payer : Pubkey}
    {log : List DebtStepRec}
    (genesis : CleanGenesis w c0 mintKey payer)
    (initStep : InitDexStep w c0 initSigners mintKey payer c1)
    (tr : DebtChainTrace w log c1 cN)
    {metas16 : List TxAccMeta} {signers16 : List Pubkey} {ix16 : ByteArray} {t16 : SvmState}
    {n16 : UInt64} {first16 : AccountView} {slice16 : LeanSVM.ByteSlice} {prog16 : Ptr}
    (bounds16 : AgaveTxBounds cN metas16 signers16 ix16)
    (parse16 : LeanSVM.Input.parseIxOnly ACC_MEM_LO (serializeTx cN metas16 signers16 ix16 w.progId) =
      .ok (n16, first16, slice16, prog16) (serializeTx cN metas16 signers16 ix16 w.progId))
    (length16 : 1 ≤ slice16.len.toNat)
    (opcode16 : (serializeTx cN metas16 signers16 ix16 w.progId).readU8 slice16.ptr = 16)
    (run16 : Core.dispatch ACC_MEM_LO (serializeTx cN metas16 signers16 ix16 w.progId) = .ok () t16)
    (hZeroDebt : traceTotalDebt log (metas16.getD 1 ⟨Pubkey.zero, false⟩).key = 0)
    {metas17 : List TxAccMeta} {signers17 : List Pubkey} {ix17 : ByteArray} {t17 : SvmState}
    {n17 : UInt64} {first17 : AccountView} {slice17 : LeanSVM.ByteSlice} {prog17 : Ptr}
    (bounds17 : AgaveTxBounds (commitTx cN metas16 signers16 t16) metas17 signers17 ix17)
    (parse17 : LeanSVM.Input.parseIxOnly ACC_MEM_LO
      (serializeTx (commitTx cN metas16 signers16 t16) metas17 signers17 ix17 w.progId) =
      .ok (n17, first17, slice17, prog17)
        (serializeTx (commitTx cN metas16 signers16 t16) metas17 signers17 ix17 w.progId))
    (length17 : 1 ≤ slice17.len.toNat)
    (opcode17 : (serializeTx (commitTx cN metas16 signers16 t16) metas17 signers17 ix17 w.progId).readU8
      slice17.ptr = 17)
    (run17 : Core.dispatch ACC_MEM_LO
      (serializeTx (commitTx cN metas16 signers16 t16) metas17 signers17 ix17 w.progId) = .ok () t17)
    (hSameMkt : (metas17.getD 1 ⟨Pubkey.zero, false⟩).key =
      (metas16.getD 1 ⟨Pubkey.zero, false⟩).key) :
    ∃ (u : DMPCtx (commitTx cN metas16 signers16 t16) metas17 signers17 ix17 w.progId)
      (pPost : ChainAcct) (idx : UInt64),
      idx.toNat < 8 ∧
      findLegIdx u.oP (mktOf u.oM).marketId = some idx.toNat ∧
      (commitTx (commitTx cN metas16 signers16 t16) metas17 signers17 t17).accts (u.b.key 2) = some pPost ∧
      let posPnl := (legOf u.oP idx.toNat).posPnl
      (pflOf pPost).capital = (pflOf u.oP).capital + posPnl ∧
      (pflOf pPost).capital.toNat = (pflOf u.oP).capital.toNat + posPnl.toNat := by
  obtain ⟨b16, _, m16, mPost16, _, _, _, hmPost16, hRead16, _, hZ16, _, hDen16, _, hTot16, _, hFr16, _, _⟩ :=
    genesis_dispatch_resolveMarket_winner_haircut_le_trace_debt w genesis initStep tr
      bounds16 parse16 length16 opcode16 run16
  have hK16 : (metas16.getD 1 ⟨Pubkey.zero, false⟩).key = b16.mktKey := by
    have h1 : 1 < metas16.length := Nat.lt_of_lt_of_le (by decide) b16.tx.hLen
    simp [List.getD, h1, Lifecycle.ResolveMarketAccs.Bundle.mktKey, TxSlotBundle.key, TxSlotBundle.accMeta]
  have hNumEqDen : (mktOf mPost16).resolvedNum = (mktOf mPost16).resolvedDen := by
    rw [hRead16, hDen16]
    exact (hZ16 (hK16 ▸ hZeroDebt)).1
  have hTotEqDen : (mktOf mPost16).totalPosPnl = (mktOf mPost16).resolvedDen := by
    rw [hRead16, hTot16, hDen16]
  have hRun17 : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
      (serializeTx (commitTx cN metas16 signers16 t16) metas17 signers17 ix17 w.progId) = .ok () t17 := by
    rw [TypedChainComposition.dispatch_eq_route parse17 length17, opcode17] at run17
    exact run17
  have hFr17 : ∀ m, (commitTx cN metas16 signers16 t16).accts
      (metas17.getD 1 ⟨Pubkey.zero, false⟩).key = some m → (mktOf m).insFronted = 0 := by
    intro m hm
    rw [hSameMkt, hK16, hmPost16] at hm
    cases Option.some.inj hm
    rw [hRead16]
    exact hFr16
  obtain ⟨u, _, pPost, idx, pay, hi, hFind, _, hpPost, -, hPay, hCapEq, hCapNat, -, -, -, hSub, -, -⟩ :=
    compiled_claimResolved_payout_effect bounds17 hRun17 hFr17
  have hK17 : u.b.key 1 = b16.mktKey := by
    have h1 : 1 < metas17.length := Nat.lt_of_lt_of_le (by decide) u.b.hLen
    have hG : (metas17.getD 1 ⟨Pubkey.zero, false⟩).key = u.b.key 1 := by
      simp [List.getD, h1, TxSlotBundle.key, TxSlotBundle.accMeta]
    exact hG.symm.trans (hSameMkt.trans hK16)
  have hMEq : u.oM = mPost16 := Option.some.inj ((hK17 ▸ u.hM).symm.trans hmPost16)
  have hPosLe : (legOf u.oP idx.toNat).posPnl.toNat ≤ (mktOf u.oM).resolvedDen.toNat := by
    rw [hMEq, ← hTotEqDen, ← hMEq]
    omega
  have hPayFullNat : pay.toNat = (legOf u.oP idx.toNat).posPnl.toNat := by
    rw [hPay, resolvedPayout]
    have hEqND : (mktOf u.oM).resolvedNum.toNat = (mktOf u.oM).resolvedDen.toNat := by
      rw [hMEq, hNumEqDen]
    exact (single_winner_haircut_le hPosLe (Nat.le_of_eq hEqND)).2.2 hEqND
  have hPayFull : pay = (legOf u.oP idx.toNat).posPnl := UInt64.toNat_inj.mp hPayFullNat
  refine ⟨u, pPost, idx, hi, hFind, hpPost, ?_, ?_⟩
  · rw [hCapEq, hPayFull]
  · rw [hCapNat, hPayFullNat]

/-- Headline #2b (Issue #166): General multi-winner haircut bound over raw compiled Op 17 traces. -/
theorem genesis_resolveMarket_claimTrace_winner_haircut_bound (w : TypedWorld)
    {c0 c1 cN cFinal : AccountDb} {initSigners : List Pubkey} {mintKey payer : Pubkey}
    {log : List DebtStepRec} {txs : List (List TxAccMeta × List Pubkey × ByteArray)}
    (genesis : CleanGenesis w c0 mintKey payer)
    (initStep : InitDexStep w c0 initSigners mintKey payer c1)
    (tr : DebtChainTrace w log c1 cN)
    {metas16 : List TxAccMeta} {signers16 : List Pubkey} {ix16 : ByteArray} {t16 : SvmState}
    {n16 : UInt64} {first16 : AccountView} {slice16 : LeanSVM.ByteSlice} {prog16 : Ptr}
    (bounds16 : AgaveTxBounds cN metas16 signers16 ix16)
    (parse16 : LeanSVM.Input.parseIxOnly ACC_MEM_LO (serializeTx cN metas16 signers16 ix16 w.progId) =
      .ok (n16, first16, slice16, prog16) (serializeTx cN metas16 signers16 ix16 w.progId))
    (length16 : 1 ≤ slice16.len.toNat)
    (opcode16 : (serializeTx cN metas16 signers16 ix16 w.progId).readU8 slice16.ptr = 16)
    (run16 : Core.dispatch ACC_MEM_LO (serializeTx cN metas16 signers16 ix16 w.progId) = .ok () t16)
    (claimTr : ClaimResolvedTrace w (metas16.getD 1 ⟨Pubkey.zero, false⟩).key txs
      (commitTx cN metas16 signers16 t16) cFinal) :
    ∃ (b16 : Lifecycle.ResolveMarketAccs.Bundle cN metas16 signers16 ix16 w.progId)
      (m16 : ChainAcct) (claims : List ClaimStepRec),
      claims.length = txs.length ∧
      cN.accts b16.mktKey = some m16 ∧
      (mktOf m16).totalPosPnl.toNat - (Market.read t16 b16.mktData).resolvedNum.toNat +
        (mktOf m16).insFronted.toNat ≤ traceTotalDebt log b16.mktKey ∧
      (∀ r ∈ claims,
        r.slotIdx.toNat < 8 ∧
        findLegIdx r.pPre (Market.read t16 b16.mktData).marketId = some r.slotIdx.toNat ∧
        (r.posPnl.toNat - r.pay.toNat) + (mktOf m16).insFronted.toNat ≤ traceTotalDebt log b16.mktKey) ∧
      (claims.map (fun r => r.posPnl.toNat - r.pay.toNat)).sum + (mktOf m16).insFronted.toNat ≤
        traceTotalDebt log b16.mktKey + (claims.length - 1) ∧
      (traceTotalDebt log b16.mktKey = 0 →
        (∀ r ∈ claims, r.pay = r.posPnl ∧ r.capPost = r.capPre + r.posPnl) ∧
        (claims.map (fun r => r.posPnl.toNat - r.pay.toNat)).sum = 0) := by
  obtain ⟨b16, _, m16, mPost16, _, _, hm16, hmPost16, hRead16, hPoolH, hZ16, _,
    hDen16, hNumLe16, hTot16, hSt16, hFr16, _, _⟩ :=
    genesis_dispatch_resolveMarket_winner_haircut_le_trace_debt w genesis initStep tr
      bounds16 parse16 length16 opcode16 run16
  have hK16 : (metas16.getD 1 ⟨Pubkey.zero, false⟩).key = b16.mktKey := by
    have h1 : 1 < metas16.length := Nat.lt_of_lt_of_le (by decide) b16.tx.hLen
    simp [List.getD, h1, Lifecycle.ResolveMarketAccs.Bundle.mktKey, TxSlotBundle.key, TxSlotBundle.accMeta]
  obtain ⟨claims, mEnd, hLenC, -, -, -, -, -, -, hSumLe, hEachPay⟩ :=
    claimResolvedTrace_summary (hK16 ▸ claimTr) hmPost16 (hRead16 ▸ hSt16) (hRead16 ▸ hFr16)
  let num := (Market.read t16 b16.mktData).resolvedNum.toNat
  let den := (Market.read t16 b16.mktData).resolvedDen.toNat
  have hCsSum : (claims.map (fun r => r.posPnl.toNat)).sum ≤ den := by
    have hEqTD : (mktOf mPost16).totalPosPnl.toNat = den := by
      change (mktOf mPost16).totalPosPnl.toNat = (Market.read t16 b16.mktData).resolvedDen.toNat
      rw [hRead16, hTot16, hDen16]
    omega
  have hMapEq : claims.map (fun r => r.posPnl.toNat - r.pay.toNat) =
      (claims.map (fun r => r.posPnl.toNat)).map (fun c => c - c * num / den) := by
    rw [List.map_map]
    refine List.map_congr_left fun r hr => ?_
    have hp := (hEachPay r hr).2.2.2.2.2.1
    rw [hRead16] at hp
    exact congrArg (r.posPnl.toNat - ·) hp
  obtain ⟨hMulti, hSingle, hMultiZero⟩ := multi_winner_haircut_sum_bound
    (claims.map (fun r => r.posPnl.toNat)) hCsSum hNumLe16
  have hDenTot : den = (mktOf m16).totalPosPnl.toNat := congrArg UInt64.toNat hDen16
  refine ⟨b16, m16, claims, hLenC, hm16, hPoolH, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨hLt, hFind, -, -, -, hp, -, -⟩ := hEachPay r hr
    rw [hRead16] at hFind hp
    have hS := hSingle r.posPnl.toNat (List.mem_map.mpr ⟨r, hr, rfl⟩)
    refine ⟨hLt, hFind, ?_⟩
    rw [hp]
    omega
  · rw [hMapEq]
    rw [List.length_map] at hMulti
    change (List.map (fun c => c - c * num / den) (claims.map (fun r => r.posPnl.toNat))).sum ≤
      den - num + (claims.length - 1) at hMulti
    omega
  · intro hZero
    have hNumEqDen : num = den := by
      change (Market.read t16 b16.mktData).resolvedNum.toNat = (Market.read t16 b16.mktData).resolvedDen.toNat
      rw [hDen16, (hZ16 hZero).1]
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨-, -, -, -, -, hp, hCap, _⟩ := hEachPay r hr
      rw [hRead16] at hp
      have hLe : r.posPnl.toNat ≤ den :=
        Nat.le_trans (mem_le_sum (List.mem_map.mpr ⟨r, hr, rfl⟩)) hCsSum
      have hPayNat : r.pay.toNat = r.posPnl.toNat :=
        hp.trans ((single_winner_haircut_le hLe hNumLe16).2.2 hNumEqDen)
      have hPayEq : r.pay = r.posPnl := UInt64.toNat_inj.mp hPayNat
      exact ⟨hPayEq, hPayEq ▸ hCap⟩
    · rw [hMapEq]
      exact hMultiZero hNumEqDen

end Percolator.Verify.TypedResolveWinnerClaim

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveWinnerClaim."
