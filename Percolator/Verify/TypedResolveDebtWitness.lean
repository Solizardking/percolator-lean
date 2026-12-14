import Percolator.Verify.TypedResolveDebtWitnessEnd
import Percolator.Verify.TypedResolveDebtWitnessEndC

/-!
# Closed Compiled Concrete Genesis-to-Resolve Bad-Debt Witness (Issue #158)

Executes the real compiled `Core.dispatch` trace from clean `InitDex` genesis (`wC0`) through:
1. `InitDex` -> `CreateMarket` (`maxFrontBps = 5000`) -> `DepositInsurance 2000`
2. `InitPortfolio` (W, L) -> `DepositCollateral` (800, 720) -> `Trade` Open (`POS_SCALE @ 1000`)
3. 6×(`tick +2` + `UpdateOracle`: `1000 → 1771`, `+771`)
4. `RefreshLeg` W (fronts `771`: `I = 1229, F = 771, totalPosPnl = 0`)
5. `Liquidate mode=0` L (loss `771`, equity `720`, bankrupt shortfall `U = 51`, repays `720`:
   `I = 1949, F = 51, STATUS_WINDDOWN`)
6. `ClearDeadLeg` W (`oiLong = oiShort = rawBasisLong = rawBasisShort = activeLegs = 0`)
7. `ResolveMarket` Op 16 (`insFronted: 51 → 0`, `resolvedNum = 0`, `insurance = 1949`)

Instantiates BOTH headline genesis theorems (`genesis_dispatch_resolveMarket_fronted_le_trace_debt`
and `genesis_resolve_insLp_queued_payout_loss_bound`) with ZERO caller-chosen `U` and ZERO assumed
`MarketDebtHistory`, establishing tight `insFronted = 51 ≤ 51 = traceUncoveredDebt log wMkt`
(`traceSatDebt = 0`) and the exact insurance LP queued-exit payout loss bound.
-/

namespace Percolator.Verify.TypedResolveDebtWitness

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.Verify.ChainLiveness
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedGenesisReachable
open Percolator.Verify.TypedResolveFrontedDebt Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedResolveDebtBase Percolator.Verify.TypedResolveDebtSteps
open Percolator.Verify.TypedResolveDebtTrace
open Percolator.Verify.TypedResolveDebtWitnessFixture
open Percolator.Verify.TypedResolveDebtWitnessMidA
open Percolator.Verify.TypedResolveDebtWitnessEnd Percolator.Verify.TypedResolveDebtWitnessEndC

/-- 2-step `InsPoolTrace` matching our compiled trace (`fronting 771` then `repay 720`):
`(I = 2000, F = 0, S = 2000) → (1229, 771, 2000) → (1949, 51, 2000)`. -/
theorem wInsPool_trace :
    InsPoolTrace 5000 (2000, 0, 2000, false) (1949, 51, 2000, false) :=
  InsPoolTrace.trans
    (InsPoolTrace.single (InsPoolStep.fronting 2000 0 2000 771 (by decide) (by decide)))
    (InsPoolTrace.single (InsPoolStep.repay 1229 771 2000 720 false (by decide)))

private abbrev wResMetas : List TxAccMeta := TypedWindDownAndLiveness.resolveMetas wDex wMkt
private abbrev wResIx : ByteArray := TypedWindDownAndLiveness.resolveIx

/-- Closed compiled non-vacuity witness from clean `InitDex` genesis through Op 16 `ResolveMarket`,
instantiating BOTH `genesis_dispatch_resolveMarket_fronted_le_trace_debt` AND
`genesis_resolve_insLp_queued_payout_loss_bound` with exact positive uncovered bad debt `U = 51`,
zero saturation loss (`traceSatDebt = 0`), tight write-off `insFronted = 51 ≤ 51`, `resolvedNum = 0`,
`insFronted_post = 0`, and the exact insurance LP queued-exit payout loss bound. -/
theorem concrete_genesis_resolve_debt_witness :
    ∃ (c1 c17 : AccountDb) (log : List DebtStepRec) (t : SvmState)
      (b : Lifecycle.ResolveMarketAccs.Bundle c17 wResMetas [] wResIx wPid)
      (m : ChainAcct) (mid : SvmState),
      CleanGenesis wW wC0 wMint wPayer ∧
      InitDexStep wW wC0 [wPayer] wMint wPayer c1 ∧
      DebtChainTrace wW log c1 c17 ∧
      Core.dispatch ACC_MEM_LO (serializeTx c17 wResMetas [] wResIx wPid) = .ok () t ∧
      b.mktKey = wMkt ∧
      c17.accts wMkt = some m ∧
      (mktOf m).insFronted.toNat = 51 ∧
      traceUncoveredDebt log wMkt = 51 ∧
      traceSatDebt log wMkt = 0 ∧
      (mktOf m).insFronted.toNat ≤ traceUncoveredDebt log wMkt ∧
      (Market.read t b.mktData).resolvedNum = 0 ∧
      (Market.read t b.mktData).insFronted = 0 ∧
      (Market.read mid b.mktData).insurance.toNat = 1949 ∧
      (Market.read mid b.mktData).insurance.toNat ≤ (Market.read t b.mktData).insurance.toNat ∧
      proratedClaimPayout 2000 2000 2000 2000 2000 ≤
        proratedClaimPayout 2000 (Market.read t b.mktData).insurance.toNat 2000 2000 2000 +
          TypedAdlSafety.ceilDivN (2000 * traceUncoveredDebt log wMkt) 2000 := by
  obtain ⟨c1, c17, log, hInit, hTr, hNoSat, hU51, hReady⟩ := wGenesis_to_c17
  obtain ⟨d17, hd17, hd17O, hd17S, hd17M⟩ := hReady.dex
  obtain ⟨m17, hm17, hm17O, hm17S, hm17R⟩ := hReady.mkt
  have hB18 : AgaveTxBounds c17 wResMetas [] wResIx :=
    wBounds hReady.db (by decide) (by decide) (by decide)
  obtain ⟨t, hDisp, _⟩ :=
    op16_resolveMarket_zero_pool_dispatch c17 wPid wDex wMkt d17 m17 (by decide) hd17 hm17 hd17O hm17O
      hd17S hm17S hd17M (hm17R ▸ rfl) (hm17R ▸ rfl) (hm17R ▸ rfl) (hm17R ▸ rfl) (hm17R ▸ rfl)
      (hm17R ▸ rfl) (hm17R ▸ rfl) (hm17R ▸ rfl) (hm17R ▸ rfl) (hm17R ▸ rfl) (hm17R ▸ rfl) (hm17R ▸ rfl) hB18
  have valid := serializeTx_valid_input_of_bounds c17 wResMetas [] wResIx wPid hB18
  have hParse := valid.parseIxOnly_valid
  have hLen : 1 ≤ (UInt64.ofNat wResIx.size).toNat := by decide
  have hOp : (serializeTx c17 wResMetas [] wResIx wPid).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c17 wResMetas []) + 8) = 16 := by
    have hb := ChainLiveness.serializeTx_ix_readU8 c17 wResMetas [] wResIx wPid hB18 0 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hb
    exact hb
  obtain ⟨b, d, m, mid, _, hmB, _, hPos, hNoSatRes, _, hFr0, _⟩ :=
    genesis_dispatch_resolveMarket_fronted_le_trace_debt wW wC0_cleanGenesis hInit hTr
      hB18 hParse hLen hOp hDisp
  have hMkKey : b.mktKey = wMkt := by
    change b.tx.key 1 = wMkt
    rfl
  have hmEq : m = m17 := by
    rw [hMkKey, hm17] at hmB
    exact Option.some.inj hmB.symm
  subst m
  have hFr51 : (mktOf m17).insFronted.toNat = 51 := by
    change (Market.readBytes m17.data).insFronted.toNat = 51
    rw [hm17R]
    rfl
  have hIns1949 : (mktOf m17).insurance.toNat = 1949 := by
    change (Market.readBytes m17.data).insurance.toNat = 1949
    rw [hm17R]
    rfl
  have hPool : ∀ (b' : Lifecycle.ResolveMarketAccs.Bundle c17 wResMetas [] wResIx wPid)
      (m' : ChainAcct), c17.accts b'.mktKey = some m' →
      InsPoolTrace 5000 (2000, 0, 2000, false)
        ((mktOf m').insurance.toNat, (mktOf m').insFronted.toNat, 2000, false) := by
    intro b' m' hm'
    have hK' : b'.mktKey = wMkt := rfl
    rw [hK', hm17] at hm'
    cases hm'
    rw [hIns1949, hFr51]
    exact wInsPool_trace
  have hNoOrphan : ∀ (b' : Lifecycle.ResolveMarketAccs.Bundle c17 wResMetas [] wResIx wPid)
      (m' : ChainAcct), c17.accts b'.mktKey = some m' →
      (mktOf m').insuranceAuth ≠ Pubkey.zero ∨ (mktOf m').rewardRecipient = Pubkey.zero := by
    intro b' m' hm'
    have hK' : b'.mktKey = wMkt := rfl
    rw [hK', hm17] at hm'
    cases hm'
    exact Or.inr (by
      change (Market.readBytes m17.data).rewardRecipient = Pubkey.zero
      rw [hm17R]
      rfl)
  obtain ⟨b2, m2, mid2, hm2, _, hInsMid2, hInsLe2, hFr02, _, _, _, hNoSatPool⟩ :=
    genesis_resolve_insLp_queued_payout_loss_bound wW wC0_cleanGenesis hInit hTr
      hB18 hParse hLen hOp hDisp (cap := 5000) (I0 := 2000) (F0 := 0) (S0 := 2000) (S_pre := 2000)
      (burn := 2000) (xCap := 2000) (p := 2000) (by decide) hPool hNoOrphan
  have hMkKey2 : b2.mktKey = wMkt := rfl
  have hm2Eq : m2 = m17 := by
    rw [hMkKey2, hm17] at hm2
    exact Option.some.inj hm2.symm
  subst m2
  have hBData : b2.mktData = b.mktData := rfl
  have hSat0 : traceSatDebt log wMkt = 0 :=
    (genesis_debtChainTrace_establishes_marketDebtHistory wW wC0_cleanGenesis hInit hTr).2.2 hNoSat wMkt |>.1
  have hLeU : (mktOf m17).insFronted.toNat ≤ traceUncoveredDebt log wMkt := by
    have h := (hNoSatRes hNoSat).1
    rwa [hMkKey] at h
  have hRes0 : (Market.read t b.mktData).resolvedNum = 0 := (hPos (by omega)).2
  have hInsMidVal : (Market.read mid2 b2.mktData).insurance.toNat = 1949 := by
    rw [hInsMid2, hIns1949]
  have hPayout := (hNoSatPool hNoSat).2.1
  rw [hMkKey2] at hPayout
  refine ⟨c1, c17, log, t, b2, m17, mid2, wC0_cleanGenesis, hInit, hTr, hDisp, hMkKey2, hm17,
    hFr51, hU51, hSat0, hLeU, hBData ▸ hRes0, hFr02, hInsMidVal, hInsLe2, hPayout⟩

#print axioms concrete_genesis_resolve_debt_witness

end Percolator.Verify.TypedResolveDebtWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtWitness."
