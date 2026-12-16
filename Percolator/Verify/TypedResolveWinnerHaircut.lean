import Percolator.Verify.AbstractResolveDebtTrace

/-!
# Genesis-Derived ResolveMarket Winner Haircut Bounds (Issue #166)

Closes the winner-side proof gap at Op 16 (`ResolveMarket`): from clean `InitDex` genesis and
any compiled `DebtChainTrace`, bounds the resolved pro-rata pool haircut plus insurance fronting
write-off by the recorded historical bad debt `traceTotalDebt log b.mktKey`, and proves that
zero bad debt forces `resolvedNum = totalPosPnl = resolvedDen` (no haircut).
-/

namespace Percolator.Verify.TypedResolveWinnerHaircut

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedGenesisReachable
open Percolator.Verify.TypedResolveFrontedDebt Percolator.Verify.TypedPnlSolvent
open Percolator.Verify.AbstractResolveDebtBase Percolator.Verify.AbstractResolveDebtSteps
open Percolator.Verify.AbstractResolveDebtTrace Percolator.Verify.AbstractResolveDebtTraceNoSat
open Percolator.Verify.TypedSimpleSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitFrame
open Percolator.Verify.TypedSimpleWire

/-- Pure winner-haircut bound at cleared `ResolveMarket`:
`totalPosPnl - resolvedNum + insFronted ≤ U`, and `U = 0` forces `resolvedNum = totalPosPnl`
and `insFronted = 0`. -/
theorem resolve_winner_haircut_bound {m : Market} {legs : List Leg} {U : Nat}
    (inv : FrontedDebtInv m legs U) (mutex : PotMutex m)
    (unreal : unrealLong m legs = 0 ∧ unrealShort m legs = 0) :
    m.totalPosPnl.toNat - (resolvedMarketOf m).resolvedNum.toNat + m.insFronted.toNat ≤ U ∧
    (resolvedMarketOf m).resolvedNum.toNat ≤ m.totalPosPnl.toNat ∧
    (U = 0 → (resolvedMarketOf m).resolvedNum = m.totalPosPnl ∧ m.insFronted = 0) := by
  have hInv : m.totalPosPnl.toNat + m.insFronted.toNat ≤ m.realizedPool.toNat + U := by
    have scaled := inv
    unfold FrontedDebtInv at scaled
    rw [unreal.1, unreal.2] at scaled
    simp only [Int.add_zero] at scaled
    have unscaled := Int.le_of_mul_le_mul_right scaled (show (0 : Int) < D by decide)
    omega
  have hNumVal : (resolvedMarketOf m).resolvedNum.toNat =
      min m.realizedPool.toNat m.totalPosPnl.toNat := by
    change (min m.realizedPool m.totalPosPnl).toNat = _
    exact UInt64ArithAuto.toNat_min m.realizedPool m.totalPosPnl
  have hNumLe : (resolvedMarketOf m).resolvedNum.toNat ≤ m.totalPosPnl.toNat := by
    rw [hNumVal]
    exact Nat.min_le_right _ _
  have hBound : m.totalPosPnl.toNat - (resolvedMarketOf m).resolvedNum.toNat + m.insFronted.toNat ≤ U := by
    by_cases hLe : m.realizedPool.toNat ≤ m.totalPosPnl.toNat
    · have hMin : (resolvedMarketOf m).resolvedNum.toNat = m.realizedPool.toNat := by
        rw [hNumVal, Nat.min_eq_left hLe]
      rw [hMin]
      omega
    · have hMin : (resolvedMarketOf m).resolvedNum.toNat = m.totalPosPnl.toNat := by
        rw [hNumVal, Nat.min_eq_right (by omega)]
      have hFr0 : m.insFronted = 0 := mutex.resolve_left (fun h => by
        rw [h, UInt64.toNat_zero] at hLe
        omega)
      rw [hMin, hFr0, UInt64.toNat_zero]
      omega
  refine ⟨hBound, hNumLe, fun hU => ?_⟩
  subst hU
  have hNumEq : (resolvedMarketOf m).resolvedNum.toNat = m.totalPosPnl.toNat := by omega
  have hFrEq : m.insFronted.toNat = 0 := by omega
  exact ⟨UInt64.toNat_inj.mp hNumEq, UInt64.toNat_inj.mp hFrEq⟩

private theorem dustSweep_resolved_fields (a b c : Bool) (dex : Dex) (m : Market) :
    (TypedDustRouting.dustSweepSpec a b c dex m).2.resolvedNum = m.resolvedNum ∧
    (TypedDustRouting.dustSweepSpec a b c dex m).2.resolvedDen = m.resolvedDen ∧
    (TypedDustRouting.dustSweepSpec a b c dex m).2.totalPosPnl = m.totalPosPnl ∧
    (TypedDustRouting.dustSweepSpec a b c dex m).2.status = m.status ∧
    (TypedDustRouting.dustSweepSpec a b c dex m).2.insFronted = 0 ∧
    (TypedDustRouting.dustSweepSpec a b c dex m).2.marketId = m.marketId := by
  have h1 : ∀ (d : Dex) (x : Market),
      (TypedDustRouting.stageResidual a c d x).2.resolvedNum = x.resolvedNum ∧
      (TypedDustRouting.stageResidual a c d x).2.resolvedDen = x.resolvedDen ∧
      (TypedDustRouting.stageResidual a c d x).2.totalPosPnl = x.totalPosPnl ∧
      (TypedDustRouting.stageResidual a c d x).2.status = x.status ∧
      (TypedDustRouting.stageResidual a c d x).2.marketId = x.marketId := by
    intro d x
    unfold TypedDustRouting.stageResidual
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h2 : ∀ (d : Dex) (x : Market),
      (TypedDustRouting.stageOrphanIns a c d x).2.resolvedNum = x.resolvedNum ∧
      (TypedDustRouting.stageOrphanIns a c d x).2.resolvedDen = x.resolvedDen ∧
      (TypedDustRouting.stageOrphanIns a c d x).2.totalPosPnl = x.totalPosPnl ∧
      (TypedDustRouting.stageOrphanIns a c d x).2.status = x.status ∧
      (TypedDustRouting.stageOrphanIns a c d x).2.insFronted = 0 ∧
      (TypedDustRouting.stageOrphanIns a c d x).2.marketId = x.marketId := by
    intro d x
    unfold TypedDustRouting.stageOrphanIns
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h3 : ∀ (d : Dex) (x : Market),
      (TypedDustRouting.stageOrphanBuf a b c d x).2.resolvedNum = x.resolvedNum ∧
      (TypedDustRouting.stageOrphanBuf a b c d x).2.resolvedDen = x.resolvedDen ∧
      (TypedDustRouting.stageOrphanBuf a b c d x).2.totalPosPnl = x.totalPosPnl ∧
      (TypedDustRouting.stageOrphanBuf a b c d x).2.status = x.status ∧
      (TypedDustRouting.stageOrphanBuf a b c d x).2.insFronted = x.insFronted ∧
      (TypedDustRouting.stageOrphanBuf a b c d x).2.marketId = x.marketId := by
    intro d x
    unfold TypedDustRouting.stageOrphanBuf
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold TypedDustRouting.dustSweepSpec
  dsimp only
  have s1 := h1 dex m
  have s2 := h2 (TypedDustRouting.stageResidual a c dex m).1 (TypedDustRouting.stageResidual a c dex m).2
  have s3 := h3 (TypedDustRouting.stageOrphanIns a c (TypedDustRouting.stageResidual a c dex m).1
      (TypedDustRouting.stageResidual a c dex m).2).1
    (TypedDustRouting.stageOrphanIns a c (TypedDustRouting.stageResidual a c dex m).1
      (TypedDustRouting.stageResidual a c dex m).2).2
  exact ⟨s3.1.trans (s2.1.trans s1.1), s3.2.1.trans (s2.2.1.trans s1.2.1),
    s3.2.2.1.trans (s2.2.2.1.trans s1.2.2.1), s3.2.2.2.1.trans (s2.2.2.2.1.trans s1.2.2.2.1),
    s3.2.2.2.2.1.trans s2.2.2.2.2.1, s3.2.2.2.2.2.trans (s2.2.2.2.2.2.trans s1.2.2.2.2)⟩

/-- `sweepResolvedDust` preserves `resolvedNum`, `resolvedDen`, `totalPosPnl`, `status = STATUS_RESOLVED`,
`insFronted = 0`, and `marketId` on any resolved market. -/
theorem compiled_sweep_resolved_fields {d m p : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (resolved : (Market.read s m).status = STATUS_RESOLVED)
    (zero : (Market.read s m).insFronted = 0)
    (run : sweepResolvedDust d m s = .ok () t) :
    (Market.read t m).resolvedNum = (Market.read s m).resolvedNum ∧
    (Market.read t m).resolvedDen = (Market.read s m).resolvedDen ∧
    (Market.read t m).totalPosPnl = (Market.read s m).totalPosPnl ∧
    (Market.read t m).status = STATUS_RESOLVED ∧
    (Market.read t m).insFronted = 0 ∧
    (Market.read t m).marketId = (Market.read s m).marketId := by
  by_cases pos : (Market.read s m).totalPosPnl = 0
  · have eqM := (TypedDustRouting.resolved_dust_routing_exhaustive pf rfl rfl rfl pos resolved run).1.2
    rw [eqM]
    have hf := dustSweep_resolved_fields
      (decide ((Market.read s m).insuranceAuth ≠ Pubkey.zero))
      (decide ((Market.read s m).bufferAuth ≠ Pubkey.zero))
      (decide ((Market.read s m).rewardRecipient ≠ Pubkey.zero))
      (Dex.read s d) (Market.read s m)
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1.trans resolved, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  · unfold sweepResolvedDust at run
    obtain ⟨v, s1, hGet, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨hv, hs1⟩ := (Market.get_totalPosPnl_ok_iff ..).mp hGet
    subst hv
    subst s1
    have hNe : ((Market.read s m).totalPosPnl == 0) = false := beq_false_of_ne pos
    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
    exact ⟨rfl, rfl, rfl, resolved, zero, rfl⟩

/-- Compiled `handleResolveMarket` winner-haircut bound from `MarketDebtHistory`, including
committed post-transaction market readback. -/
theorem resolveMarket_winner_haircut_le_uncovered_debt
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {t : SvmState} {legs : Pubkey → List Leg} {U : Pubkey → Nat}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t)
    (history : MarketDebtHistory c pid legs U) :
    ∃ (b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix pid)
      (d m mPost : ChainAcct) (mid : SvmState),
      c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧
      (commitTx c metas signers t).accts b.mktKey = some mPost ∧
      mktOf mPost = Market.read t b.mktData ∧
      (mktOf m).totalPosPnl.toNat - (Market.read t b.mktData).resolvedNum.toNat +
        (mktOf m).insFronted.toNat ≤ U b.mktKey ∧
      (U b.mktKey = 0 →
        (Market.read t b.mktData).resolvedNum = (mktOf m).totalPosPnl ∧ (mktOf m).insFronted = 0) ∧
      (Market.read t b.mktData).resolvedDen = (mktOf m).totalPosPnl ∧
      (Market.read t b.mktData).resolvedNum.toNat ≤ (Market.read t b.mktData).resolvedDen.toNat ∧
      (Market.read t b.mktData).totalPosPnl = (mktOf m).totalPosPnl ∧
      (Market.read t b.mktData).status = STATUS_RESOLVED ∧
      (Market.read t b.mktData).insFronted = 0 ∧
      Market.read mid b.mktData = resolvedMarketOf (mktOf m) ∧
      sweepResolvedDust b.dexData b.mktData mid = .ok () t := by
  have effect := TypedSimpleSpecs.resolveMarket_effect bounds run
  obtain ⟨_, _, m0, -, hm0, -, -, -, -, rawLong, rawShort, -⟩ := effect.1
  obtain ⟨b, d, m, mid, hd, hm, dl, ml, -, pf, mem, -, read, sweep⟩ := effect.2
  have same : m0 = m := Option.some.inj (hm0.symm.trans hm)
  subst m0
  obtain ⟨inv, mutex, longRaw, shortRaw⟩ := history b.mktKey m hm ml
  have zero := zero_raw_unreal longRaw shortRaw rawLong rawShort
  obtain ⟨hHaircut, hNumLe, hZero⟩ := resolve_winner_haircut_bound inv mutex zero
  change Market.read mid b.mktData = resolvedMarketOf (mktOf m) at read
  have hMidSt : (Market.read mid b.mktData).status = STATUS_RESOLVED := by
    rw [read]
    rfl
  have hMidFr : (Market.read mid b.mktData).insFronted = 0 := by
    rw [read]
    rfl
  obtain ⟨hSwNum, hSwDen, hSwTot, hSwSt, hSwFr, _⟩ := compiled_sweep_resolved_fields pf hMidSt hMidFr sweep
  have frTail := (AbstractTradeWire1.sweepResolvedDust_frame pf sweep).weaken fun _ hx =>
    hx.imp (Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
      (Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide))
  have frame := ((mem.weaken fun _ => Or.inr).trans_same frTail).weaken fun x hx => by
    rcases hx with h | h
    · exact in_slot_dirty (b := b.tx) (i := 0) (dirty := [0, 1]) (b.allNonDup 0) (by simp) hd dl.2.1 h
    · exact in_slot_dirty (b := b.tx) (i := 1) (dirty := [0, 1]) (b.allNonDup 1) (by simp) hm ml.2.1 h
  obtain ⟨mPost, hmPost, -, -, -, hReadPost⟩ := Market.readBytes_commitTx b.tx rfl frame
    (b.allNonDup 1) hm (ml.2.1 ▸ Nat.le_refl _) b.mkt_writable
  have hNumEq : (Market.read t b.mktData).resolvedNum = (resolvedMarketOf (mktOf m)).resolvedNum :=
    hSwNum.trans (congrArg Market.resolvedNum read)
  have hDenEq : (Market.read t b.mktData).resolvedDen = (mktOf m).totalPosPnl :=
    hSwDen.trans (congrArg Market.resolvedDen read)
  have hTotEq : (Market.read t b.mktData).totalPosPnl = (mktOf m).totalPosPnl := by
    rw [hSwTot, read]
    rfl
  refine ⟨b, d, m, mPost, mid, hd, hm, hmPost, hReadPost, ?_, ?_, hDenEq, ?_, hTotEq, hSwSt, hSwFr,
    read, sweep⟩
  · rw [hNumEq]
    exact hHaircut
  · intro hU
    rw [hNumEq]
    exact hZero hU
  · rw [hNumEq, hDenEq]
    exact hNumLe

/-- Direct `Core.dispatch` (Op 16) wrapper for `resolveMarket_winner_haircut_le_uncovered_debt`. -/
theorem dispatch_resolveMarket_winner_haircut_le_uncovered_debt
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {t : SvmState} {legs : Pubkey → List Leg} {U : Pubkey → Nat}
    {n : UInt64} {first : AccountView} {slice : LeanSVM.ByteSlice} {program : Ptr}
    (bounds : AgaveTxBounds c metas signers ix)
    (parse : LeanSVM.Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix pid) =
      .ok (n, first, slice, program) (serializeTx c metas signers ix pid))
    (length : 1 ≤ slice.len.toNat)
    (opcode : (serializeTx c metas signers ix pid).readU8 slice.ptr = 16)
    (run : Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t)
    (history : MarketDebtHistory c pid legs U) :
    type_of% (resolveMarket_winner_haircut_le_uncovered_debt bounds
      (show Core.SimpleOps.handleResolveMarket ACC_MEM_LO
        (serializeTx c metas signers ix pid) = .ok () t from by
          rw [TypedChainComposition.dispatch_eq_route parse length, opcode] at run
          exact run) history) := by
  rw [TypedChainComposition.dispatch_eq_route parse length, opcode] at run
  exact resolveMarket_winner_haircut_le_uncovered_debt bounds run history

/-- Headline #1 (Issue #166): Genesis-derived `ResolveMarket` winner-haircut bound over
compiled `Core.dispatch` (Op 16). Proves:
- `(mktOf m).totalPosPnl.toNat - resolvedNum.toNat + insFronted.toNat ≤ traceTotalDebt log b.mktKey`
- `traceTotalDebt log b.mktKey = 0 → resolvedNum = totalPosPnl ∧ insFronted = 0`
- Under `AllActiveNoSatLoss`, tightens `traceTotalDebt` to `traceUncoveredDebt`. -/
theorem genesis_dispatch_resolveMarket_winner_haircut_le_trace_debt (w : TypedWorld)
    {c0 c1 cN : AccountDb} {initSigners : List Pubkey} {mintKey payer : Pubkey}
    {log : List DebtStepRec}
    (genesis : CleanGenesis w c0 mintKey payer)
    (initStep : InitDexStep w c0 initSigners mintKey payer c1)
    (tr : DebtChainTrace w log c1 cN)
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {t : SvmState}
    {n : UInt64} {first : AccountView} {slice : LeanSVM.ByteSlice} {program : Ptr}
    (bounds : AgaveTxBounds cN metas signers ix)
    (parse : LeanSVM.Input.parseIxOnly ACC_MEM_LO (serializeTx cN metas signers ix w.progId) =
      .ok (n, first, slice, program) (serializeTx cN metas signers ix w.progId))
    (length : 1 ≤ slice.len.toNat)
    (opcode : (serializeTx cN metas signers ix w.progId).readU8 slice.ptr = 16)
    (run : Core.dispatch ACC_MEM_LO (serializeTx cN metas signers ix w.progId) = .ok () t) :
    ∃ (b : Lifecycle.ResolveMarketAccs.Bundle cN metas signers ix w.progId)
      (d m mPost : ChainAcct) (mid : SvmState),
      cN.accts b.dexKey = some d ∧ cN.accts b.mktKey = some m ∧
      (commitTx cN metas signers t).accts b.mktKey = some mPost ∧
      mktOf mPost = Market.read t b.mktData ∧
      (mktOf m).totalPosPnl.toNat - (Market.read t b.mktData).resolvedNum.toNat +
        (mktOf m).insFronted.toNat ≤ traceTotalDebt log b.mktKey ∧
      (traceTotalDebt log b.mktKey = 0 →
        (Market.read t b.mktData).resolvedNum = (mktOf m).totalPosPnl ∧
        (mktOf m).insFronted = 0) ∧
      ((∀ r ∈ log, AllActiveNoSatLoss w.progId r.pre) →
        (mktOf m).totalPosPnl.toNat - (Market.read t b.mktData).resolvedNum.toNat +
          (mktOf m).insFronted.toNat ≤ traceUncoveredDebt log b.mktKey ∧
        (traceUncoveredDebt log b.mktKey = 0 →
          (Market.read t b.mktData).resolvedNum = (mktOf m).totalPosPnl ∧
          (mktOf m).insFronted = 0)) ∧
      (Market.read t b.mktData).resolvedDen = (mktOf m).totalPosPnl ∧
      (Market.read t b.mktData).resolvedNum.toNat ≤ (Market.read t b.mktData).resolvedDen.toNat ∧
      (Market.read t b.mktData).totalPosPnl = (mktOf m).totalPosPnl ∧
      (Market.read t b.mktData).status = STATUS_RESOLVED ∧
      (Market.read t b.mktData).insFronted = 0 ∧
      Market.read mid b.mktData = resolvedMarketOf (mktOf m) ∧
      sweepResolvedDust b.dexData b.mktData mid = .ok () t := by
  obtain ⟨_, ⟨pKeys, _, hHist⟩, hSatZero⟩ :=
    genesis_debtChainTrace_establishes_marketDebtHistory w genesis initStep tr
  obtain ⟨b, d, m, mPost, mid, hd, hm, hmPost, hReadPost, hHaircut, hZero,
    hDen, hNumLe, hTot, hSt, hFr0, hMid, hSw⟩ :=
    dispatch_resolveMarket_winner_haircut_le_uncovered_debt bounds parse length opcode run hHist
  refine ⟨b, d, m, mPost, mid, hd, hm, hmPost, hReadPost, hHaircut, hZero, ?_,
    hDen, hNumLe, hTot, hSt, hFr0, hMid, hSw⟩
  intro hNo
  have hEq := (hSatZero hNo b.mktKey).2
  exact ⟨hEq ▸ hHaircut, fun hz => hZero (hEq.trans hz)⟩

end Percolator.Verify.TypedResolveWinnerHaircut

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveWinnerHaircut."
