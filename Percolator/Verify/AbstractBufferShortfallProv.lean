/-
  Percolator.Verify.AbstractBufferShortfallProv
  Pure Layer-2 step shortfall provenance (`StepShortfallProvenance`) across ALL 21/21 Core
  opcodes, proving exact opcode/mode separation (`IsBankruptcyOp` / `IsBufferAdminOp`),
  `m'.buffer = m.buffer` on all non-bankrupt non-buffer-admin ops (including Op 12 Mode-1),
  and `SettlementExact` + `ChargeEffect` provenance on Op 12 Mode-0 and Op 13.
-/
import Percolator.Verify.AbstractBufferShortfallSteps
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractBufferShortfallProv

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractCorePoolOps Percolator.Verify.AbstractCoreAdminOps
open Percolator.Verify.AbstractCoreMaintOps Percolator.Verify.AbstractCoreMaintBridge
open Percolator.Verify.AbstractCoreTradeOps
open Percolator.Verify.AbstractBufferShortfallKernels Percolator.Verify.AbstractBufferShortfallSteps

/-- Exact shortfall provenance for a bankruptcy-capable step targeting `(kM, kP)` relative to `mktKey`. -/
def BankruptTargetProvenance (mktKey kM kP : Pubkey) (w : AbstractWorld)
    (m m' : Market) (sf : UInt64) : Prop :=
  if kM = mktKey then
    ChargeEffect m m' sf ∧
    ∃ (p : PortfolioState) (legIdx : Fin 8), w.portfolios kP = some p ∧
      (p.legs legIdx).marketId = m.marketId ∧
      SettlementExact m p.hdr (p.legs legIdx) sf
  else sf = 0 ∧ m' = m

/-- Exact step-level shortfall provenance for a tracked market `mktKey`:
    - `m'.cumBadDebtPaid = m.cumBadDebtPaid + minU sf m.buffer` across ALL 21 ops,
    - `sf = 0` on all 19 non-bankrupt ops + Op 12 Mode-1 takeover (`¬ IsBankruptcyOp kind`),
    - `m'.buffer = m.buffer` on all 17 non-bankrupt, non-buffer-admin ops + Op 12 Mode-1 takeover,
    - on Op 12 Mode-0 and Op 13 (`opBankruptTarget kind = some (kM, kP)`):
      if `kM = mktKey`, `ChargeEffect m m' sf` and `SettlementExact` for the pinned victim `kP`
      (no `sf = 0` escape, no existential `kP`),
      if `kM ≠ mktKey`, `sf = 0 ∧ m' = m`. -/
def StepShortfallProvenance (mktKey : Pubkey) (kind : Core21OpKind) (w : AbstractWorld)
    (m m' : Market) (sf : UInt64) : Prop :=
  m'.cumBadDebtPaid = m.cumBadDebtPaid + minU sf m.buffer ∧
  (¬ IsBankruptcyOp kind → sf = 0) ∧
  (¬ IsBankruptcyOp kind → ¬ IsBufferAdminOp kind → m'.buffer = m.buffer) ∧
  (∀ kM kP, opBankruptTarget kind = some (kM, kP) → BankruptTargetProvenance mktKey kM kP w m m' sf)

private theorem prov_nonBk {mktKey : Pubkey} {kind : Core21OpKind} {w : AbstractWorld} {m m' : Market}
    (hNB : ¬ IsBankruptcyOp kind) (hBd : m'.cumBadDebtPaid = m.cumBadDebtPaid)
    (hBuf : ¬ IsBufferAdminOp kind → m'.buffer = m.buffer) :
    ∃ sf : UInt64, StepShortfallProvenance mktKey kind w m m' sf :=
  ⟨0, by simpa [minU_zero_left] using hBd, fun _ => rfl, fun _ hNA => hBuf hNA, fun kM kP hTgt => by
    cases kind with
    | nonBankruptOther | bufferAdmin | liquidateMode1 => cases hTgt
    | liquidateMode0 _ _ | clearDeadLeg _ _ => exact absurd trivial hNB⟩

private theorem prov_same {mktKey : Pubkey} {kind : Core21OpKind} {w : AbstractWorld} {m m' : Market}
    (hNB : ¬ IsBankruptcyOp kind) (h : some m' = some m) :
    ∃ sf : UInt64, StepShortfallProvenance mktKey kind w m m' sf := by
  have heq := Option.some.inj h
  exact prov_nonBk hNB (congrArg Market.cumBadDebtPaid heq) (fun _ => congrArg Market.buffer heq)

private theorem prov_upd {kind : Core21OpKind} {w : AbstractWorld} {kM mktKey : Pubkey} {m m' m0 mNew : Market}
    (hNB : ¬ IsBankruptcyOp kind) (hM : w.markets mktKey = some m)
    (hM' : mapUpdate w.markets kM mNew mktKey = some m') (hM0 : w.markets kM = some m0)
    (hBd : mNew.cumBadDebtPaid = m0.cumBadDebtPaid)
    (hBuf : ¬ IsBufferAdminOp kind → mNew.buffer = m0.buffer) :
    ∃ sf : UInt64, StepShortfallProvenance mktKey kind w m m' sf := by
  by_cases hk : mktKey = kM
  · subst hk
    rw [mapUpdate_self] at hM'
    cases hM'
    cases Option.some.inj (hM.symm.trans hM0)
    exact prov_nonBk hNB hBd hBuf
  · rw [mapUpdate_ne _ _ hk] at hM'
    exact prov_same hNB (hM'.symm.trans hM)

private theorem prov_bankrupt {kind : Core21OpKind} {w : AbstractWorld} {kM kP mktKey : Pubkey}
    {m m' m0 m0' : Market} {p : PortfolioState} {legIdx : Fin 8} {sf : UInt64}
    (hBk : IsBankruptcyOp kind) (hTgt : opBankruptTarget kind = some (kM, kP))
    (hM : w.markets mktKey = some m)
    (hM' : mapUpdate w.markets kM m0' mktKey = some m') (hM0 : w.markets kM = some m0)
    (hP : w.portfolios kP = some p) (hMId : (p.legs legIdx).marketId = m0.marketId)
    (hEx : SettlementExact m0 p.hdr (p.legs legIdx) sf) (hEff : ChargeEffect m0 m0' sf) :
    ∃ sf' : UInt64, StepShortfallProvenance mktKey kind w m m' sf' := by
  by_cases hk : mktKey = kM
  · subst hk
    rw [mapUpdate_self] at hM'
    cases hM'
    cases Option.some.inj (hM.symm.trans hM0)
    exact ⟨sf, hEff.2, fun hNot => absurd hBk hNot, fun hNot => absurd hBk hNot,
      fun kM1 kP1 hT1 => by
        obtain ⟨rfl, rfl⟩ := Option.some.inj (hTgt.symm.trans hT1)
        unfold BankruptTargetProvenance
        rw [ite_eq_left rfl]
        exact ⟨hEff, p, legIdx, hP, hMId, hEx⟩⟩
  · rw [mapUpdate_ne _ _ hk] at hM'
    cases Option.some.inj (hM'.symm.trans hM)
    exact ⟨0, by simp [minU_zero_left], fun _ => rfl, fun _ _ => rfl,
      fun kM1 kP1 hT1 => by
        obtain ⟨rfl, rfl⟩ := Option.some.inj (hTgt.symm.trans hT1)
        unfold BankruptTargetProvenance
        rw [ite_eq_right (Ne.symm hk)]
        exact ⟨rfl, rfl⟩⟩

/-- **Pure Layer-2 21-Opcode Shortfall Provenance Theorem**: across ALL 21/21 Core opcodes,
    every step satisfies `StepShortfallProvenance` with exact opcode/mode separation and `SettlementExact`. -/
theorem abstractCore21TaggedStep_shortfall (dexKey mktKey : Pubkey) {kind : Core21OpKind}
    {w w' : AbstractWorld} {m m' : Market}
    (hStep : AbstractCore21TaggedStep dexKey kind w w')
    (hM : w.markets mktKey = some m) (hM' : w'.markets mktKey = some m') :
    ∃ sf : UInt64, StepShortfallProvenance mktKey kind w m m' sf := by
  cases hStep with
  | core4 hOp =>
    cases ‹AbstractCoreOp› with
    | depositCollateral _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
      exact prov_same id (hM'.symm.trans hM)
    | withdrawCollateral _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
      exact prov_same id (hM'.symm.trans hM)
    | resolveMarket _ kM =>
      obtain ⟨_, _, _, _, _, hM0, _, _, _, _, _, _, _, hDust, rfl⟩ := hOp
      exact prov_upd id hM hM' hM0 hDust.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (fun hNA => absurd trivial hNA)
    | claimResolved _ kM _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, hM0, _, _, _, _, _, _, _, _, _, _, _, _, hDust, _, _, _, rfl⟩ := hOp
      exact prov_upd id hM hM' hM0 hDust.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (fun hNA => absurd trivial hNA)
  | pool hOp =>
    cases ‹AbstractPoolOp› with
    | depositInsurance _ kM _ _ _ | withdrawInsurance _ kM _ _ _ =>
      obtain ⟨_, _, _, _, _, hM0, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
      exact prov_upd id hM hM' hM0 rfl (fun _ => rfl)
    | depositBuffer _ kM _ _ _ | withdrawBuffer _ kM _ _ _ =>
      obtain ⟨_, _, _, _, _, hM0, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
      exact prov_upd id hM hM' hM0 rfl (fun hNA => absurd trivial hNA)
    | startWindDown kM =>
      obtain ⟨_, hM0, _, _, rfl⟩ := hOp
      exact prov_upd id hM hM' hM0 rfl (fun _ => rfl)
  | admin hAdm =>
    cases hAdm with
    | mk hOp =>
      cases ‹AbstractAdminOp› with
      | initDex _ _ _ _ _ _ | createPortfolio _ _ _ =>
        obtain ⟨_, _, _, rfl⟩ := hOp
        exact prov_same id (hM'.symm.trans hM)
      | createMarket _ kM _ =>
        obtain ⟨_, _, hNoM, _, _, _, _, _, _, rfl⟩ := hOp
        dsimp only at hM'
        rw [mapUpdate_ne _ _ (fun h : mktKey = kM => Option.some_ne_none _ (hM.symm.trans (h.symm ▸ hNoM)))] at hM'
        exact prov_same id (hM'.symm.trans hM)
      | updateOracle kM _ =>
        obtain ⟨_, hM0, _, _, _, _, _, _, hBuf, _, _, _, _, hBd, rfl⟩ := hOp
        exact prov_upd id hM hM' hM0 hBd (fun _ => hBuf)
      | claimReward _ kM _ _ _ =>
        obtain ⟨_, _, _, _, _, hM0, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hOp
        exact prov_upd id hM hM' hM0 rfl (fun _ => rfl)
  | maint hOp =>
    cases ‹AbstractMaintOp› with
    | setPortfolioMatcher _ _ _ =>
      obtain ⟨_, _, _, rfl⟩ := hOp
      exact prov_same id (hM'.symm.trans hM)
    | closePortfolio _ _ =>
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hOp
      exact prov_same id (hM'.symm.trans hM)
    | closeMarket kM =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hOp
      dsimp only at hM'
      by_cases hk : mktKey = kM
      · subst hk
        rw [mapRemove_self] at hM'
        cases hM'
      · rw [mapRemove_ne _ hk] at hM'
        exact prov_same id (hM'.symm.trans hM)
    | clearDeadLeg _ kM kP =>
      obtain ⟨_, _, _, _, _, _, _, hM0, hP0, _, _, _, _, _, _, _, ⟨legIdx, sf, hMId, hEx, hEff⟩, _, rfl⟩ := hOp
      exact prov_bankrupt trivial rfl hM hM' hM0 hP0 hMId hEx hEff
  | trade hOp =>
    cases ‹AbstractTradeOp› with
    | refreshLeg _ kM _ =>
      obtain ⟨_, _, _, _, _, _, _, hM0, _, _, _, _, _, _, hBuf, hBd, _, rfl⟩ := hOp
      exact prov_upd id hM hM' hM0 hBd (fun _ => hBuf)
    | trade _ kM _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hM0, _, _, _, _, _, _, _, _, _, hBuf, hBd, _, rfl⟩ := hOp
      exact prov_upd id hM hM' hM0 hBd (fun _ => hBuf)
    | liquidate _ kM kV _ isTk _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hM0, hV0, _, _, _, _, _, _, _, _,
        ⟨legIdx, sf, hTk, hMId, hEx, hEff⟩, rfl⟩ := hOp
      cases isTk with
      | true =>
        have hz : sf = 0 := hTk rfl
        exact prov_upd id hM hM' hM0 (by simpa [hz, minU_zero_left] using hEff.2)
          (fun _ => by simpa [hz, minU_zero_left] using hEff.1)
      | false =>
        exact prov_bankrupt trivial rfl hM hM' hM0 hV0 hMId hEx hEff
    | tradeWithMatcher _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, mktUpds, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, hNd, hMkts, rfl⟩ := hOp
      dsimp only at hM'
      by_cases hIn : ∃ kv ∈ mktUpds, kv.1 = mktKey
      · obtain ⟨⟨km, mv⟩, hMem, rfl⟩ := hIn
        rw [AbstractCoreTradeBridge.mapUpdateList_mem w.markets hNd hMem] at hM'
        cases hM'
        obtain ⟨m0, hOld, _, hBuf, hBd⟩ := hMkts (km, m') hMem
        cases Option.some.inj (hM.symm.trans hOld)
        exact prov_nonBk id hBd (fun _ => hBuf)
      · rw [AbstractCoreTradeBridge.mapUpdateList_of_not_mem w.markets mktUpds
            fun kv hm eq => hIn ⟨kv, hm, eq⟩] at hM'
        exact prov_same id (hM'.symm.trans hM)

end Percolator.Verify.AbstractBufferShortfallProv

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufferShortfallProv."
