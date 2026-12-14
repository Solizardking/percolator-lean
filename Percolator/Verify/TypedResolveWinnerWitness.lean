import Percolator.Verify.TypedResolveWinnerWitnessFixture

/-!
# Concrete Non-Vacuity Witnesses for Op 16 + Op 17 Winner Payout & Haircut Bounds (Issue #166)

Executes compiled `Core.dispatch` Op 16 (`ResolveMarket`) followed by compiled `Core.dispatch`
Op 17 (`ClaimResolved`) on real concrete `AccountDb` states with `posPnl = 20 > 0`:
1. `concrete_zero_debt_full_payout_witness` (`realizedPool = 20, totalPosPnl = 20, U = 0`):
   proves `resolvedNum = 20 = resolvedDen`, exact full payout `pay = 20 = posPnl`, and
   `postPfl.capital = 120 = 100 + 20` (zero haircut).
2. `concrete_nonzero_debt_haircut_witness` (`realizedPool = 15, totalPosPnl = 20, U = 5`):
   proves `resolvedNum = 15, resolvedDen = 20`, payout `pay = 15`, `postPfl.capital = 115`,
   and tight haircut `20 - 15 = 5 ≤ 5 = U`.
-/

namespace Percolator.Verify.TypedResolveWinnerWitness

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedResolveFrontedDebt
open Percolator.Verify.TypedResolveWinnerHaircut Percolator.Verify.TypedResolveWinnerClaim
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedResolvedOp1617General
open Percolator.Verify.TypedResolvedSweepHelpers Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedResolveWinnerWitnessFixture

private theorem wChain_exec (pool : UInt64) (hPoolLe : pool.toNat ≤ 20)
    (hDF : DexPreFacts pool) (hMF : MktPreFacts pool) :
    ∃ (t16 t17 : SvmState) (m16 f17 : ChainAcct),
      Core.dispatch ACC_MEM_LO
        (serializeTx (wChain pool) (resolveMetas wDexKey wMktKey) [] resolveIx wPid) = .ok () t16 ∧
      let c1 := commitTx (wChain pool) (resolveMetas wDexKey wMktKey) [] t16
      c1.accts wMktKey = some m16 ∧
      (Market.readBytes m16.data).resolvedNum = pool ∧
      (Market.readBytes m16.data).resolvedDen = 20 ∧
      Core.dispatch ACC_MEM_LO
        (serializeTx c1 (op17Metas wDexKey wMktKey wPflKey) [] op17Ix wPid) = .ok () t17 ∧
      (commitTx c1 (op17Metas wDexKey wMktKey wPflKey) [] t17).accts wPflKey = some f17 ∧
      (PortfolioHeader.readBytes f17.data).capital = 100 + pool := by
  have hB16 := wChain_bounds16 pool hDF.1 hMF.1
  have hPF := wPflData_facts
  obtain ⟨hDSz, hDMag, hDCap0, hDRes0, hDIns0, hDBuf0, hDRew0⟩ := hDF
  obtain ⟨hMSz, hMMag0, hMDex0, hMSt0, hMId0, hMOl, hMOs, hMRl, hMRs, hMAct,
    hMRp0, hMTot0, _, hMIns0, hMBuf0, hMRew0⟩ := hMF
  obtain ⟨t16, hRun16, d1, m1, hd1, hm1, hd1O, hm1O, hd1S, hm1S, hRdD1, hRdM1⟩ :=
    op16_resolveMarket_constructive (wChain pool) wPid wDexKey wMktKey (wDexAcct pool) (wMktAcct pool)
      (by decide) (by simp [wChain]) (by simp [wChain, show wMktKey ≠ wDexKey by decide])
      rfl rfl hDSz hMSz hDMag hMMag0 hMDex0 hMSt0 hMOl hMOs hMRl hMRs hMAct
      (by
        change (Market.readBytes (wMktData pool)).totalPosPnl ≠ 0
        rw [hMTot0]
        decide) hB16
  let c1 := commitTx (wChain pool) (resolveMetas wDexKey wMktKey) [] t16
  have hf1 : c1.accts wPflKey = some wPflAcct := by
    change (commitTx (wChain pool) (resolveMetas wDexKey wMktKey) [] t16).accts wPflKey = some wPflAcct
    rw [commitTx_not_writable_eq _ _ _ _ (by decide)]
    simp [wChain, show wPflKey ≠ wDexKey by decide, show wPflKey ≠ wMktKey by decide]
  have hB17 := wChain_bounds17 c1 d1 m1 wPflAcct hd1 hm1 hf1 (hd1S.trans hDSz) (hm1S.trans hMSz) hPF.1
    fun k hk1 hk2 hk3 => by
      change (commitTx (wChain pool) (resolveMetas wDexKey wMktKey) [] t16).accts k = none
      rw [commitTx_not_writable_eq _ _ _ _ (by simp [resolveMetas, metaIsWritable, hk1.symm, hk2.symm])]
      simp [wChain, hk1, hk2, hk3]
  have hMin : min pool 20 = pool := by
    apply UInt64.toNat_inj.mp
    rw [UInt64ArithAuto.toNat_min]
    exact Nat.min_eq_left hPoolLe
  have hM1Val : Market.readBytes m1.data =
      { Market.readBytes (wMktData pool) with
        status := STATUS_RESOLVED, resolvedNum := pool, resolvedDen := 20, insFronted := 0 } := by
    rw [hRdM1]
    change { Market.readBytes (wMktData pool) with
        status := STATUS_RESOLVED
        resolvedNum := min (Market.readBytes (wMktData pool)).realizedPool
          (Market.readBytes (wMktData pool)).totalPosPnl
        resolvedDen := (Market.readBytes (wMktData pool)).totalPosPnl, insFronted := 0 } = _
    rw [hMRp0, hMTot0, hMin]
  have hPayVal : (portfolioLayout.readSlotBytes wPflAcct.data (0 : UInt64).toNat).posPnl.toNat *
      (Market.readBytes m1.data).resolvedNum.toNat /
      (Market.readBytes m1.data).resolvedDen.toNat = pool.toNat := by
    rw [hM1Val]
    change (portfolioLayout.readSlotBytes wPflData 0).posPnl.toNat * pool.toNat / 20 = pool.toNat
    rw [hPF.2.2.2.2.2.2.2.2.2]
    change 20 * pool.toNat / 20 = pool.toNat
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel pool.toNat (by decide)
  have hDRes : (Dex.readBytes d1.data).totalResidual = pool := by
    rw [hRdD1]
    exact hDRes0
  have hDCap : (Dex.readBytes d1.data).totalCapital = 100 := by
    rw [hRdD1]
    exact hDCap0
  have hDIns : (Dex.readBytes d1.data).totalInsurance = 0 := by
    rw [hRdD1]
    exact hDIns0
  have hDBuf : (Dex.readBytes d1.data).totalBuffer = 0 := by
    rw [hRdD1]
    exact hDBuf0
  have hDRew : (Dex.readBytes d1.data).totalRewards = 0 := by
    rw [hRdD1]
    exact hDRew0
  have hMIns : (Market.readBytes m1.data).insurance = 0 := by
    rw [hM1Val]
    exact hMIns0
  have hMBuf : (Market.readBytes m1.data).buffer = 0 := by
    rw [hM1Val]
    exact hMBuf0
  have hMRew : (Market.readBytes m1.data).rewardAccrued = 0 := by
    rw [hM1Val]
    exact hMRew0
  have hMMag : (Market.readBytes m1.data).magic = MAGIC_MARKET := by
    rw [hM1Val]
    exact hMMag0
  have hMDex : (Market.readBytes m1.data).dex = wDexKey := by
    rw [hM1Val]
    exact hMDex0
  have hMId : (Market.readBytes m1.data).marketId = 1 := by
    rw [hM1Val]
    exact hMId0
  have hMTot : (Market.readBytes m1.data).totalPosPnl = 20 := by
    rw [hM1Val]
    exact hMTot0
  have hMRp : (Market.readBytes m1.data).realizedPool = pool := by
    rw [hM1Val]
    exact hMRp0
  have hMDen : (Market.readBytes m1.data).resolvedDen = 20 := by rw [hM1Val]
  have hMSt : (Market.readBytes m1.data).status = STATUS_RESOLVED := by rw [hM1Val]
  have hPflCap : (PortfolioHeader.readBytes wPflAcct.data).capital = 100 := hPF.2.2.2.1
  have h100 : (100 : UInt64).toNat = 100 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨t17, hRun17, ⟨_, _, f17, _, _, hf17, _, _, _, _, _, _, _, _, _, _, _, _, hCap17⟩, _⟩ :=
    op17_claimResolved_final_general c1 wPid wDexKey wMktKey wPflKey d1 m1 wPflAcct hB17 (by decide)
      hd1 hm1 hf1 ⟨hd1O, hm1O, rfl⟩ ⟨hd1S.trans hDSz, hm1S.trans hMSz, hPF.1⟩
      ⟨hRdD1.symm ▸ hDMag, hMMag, hPF.2.1⟩
      ⟨hMDex, hPF.2.2.1⟩ hMSt 0 (by decide)
      (fun j hj => absurd hj (by omega))
      ⟨hPF.2.2.2.2.1, hPF.2.2.2.2.2.1.trans hMId.symm, hPF.2.2.2.2.2.2.1, hPF.2.2.2.2.2.2.2.1,
       hPF.2.2.2.2.2.2.2.2.1, by
        change 0 < (portfolioLayout.readSlotBytes wPflData 0).posPnl.toNat
        rw [hPF.2.2.2.2.2.2.2.2.2]
        decide⟩
      (by
        rw [hMDen]
        decide)
      (by
        rw [hPayVal]
        omega)
      (by
        rw [hPayVal, hMRp]
        exact Nat.le_refl _)
      (by
        rw [hPayVal, hDRes]
        exact Nat.le_refl _)
      (by
        rw [hPayVal, hPflCap]
        omega)
      (by
        rw [hPayVal, hDCap]
        omega)
      (by
        change (portfolioLayout.readSlotBytes wPflData 0).posPnl = _
        rw [hPF.2.2.2.2.2.2.2.2.2, hMTot])
      ⟨by
        rw [hMRp, hDRes]
        exact Nat.le_refl _,
       by
        rw [hMIns, hDIns]
        exact Nat.le_refl _,
       by
        rw [hMBuf, hDBuf]
        exact Nat.le_refl _,
       by
        rw [hMIns, hMBuf, hMRew, hDIns, hDBuf, hDRew]
        exact Nat.le_refl _,
       by
        rw [hDIns, hDBuf, hDRew, hDRes]
        omega⟩
  refine ⟨t16, t17, m1, f17, hRun16, hm1, by rw [hM1Val], hMDen, hRun17, hf17, ?_⟩
  rw [hCap17]
  change (PortfolioHeader.readBytes wPflAcct.data).capital +
    UInt64.ofNat ((portfolioLayout.readSlotBytes wPflAcct.data (0 : UInt64).toNat).posPnl.toNat *
      (Market.readBytes m1.data).resolvedNum.toNat /
      (Market.readBytes m1.data).resolvedDen.toNat) = 100 + pool
  rw [hPayVal, hPflCap, UInt64.ofNat_toNat]

/-- Concrete non-vacuity witness (zero bad debt, `U = 0`):
Runs compiled `Core.dispatch` Op 16 (`ResolveMarket`) followed by Op 17 (`ClaimResolved`) on
`wChain 20` (`posPnl = 20 > 0`, `realizedPool = 20`, `totalPosPnl = 20`, `insFronted = 0`,
`capital = 100`), proving `resolvedNum = 20 = resolvedDen` and exact full payout `100 → 120`. -/
theorem concrete_zero_debt_full_payout_witness :
    MarketDebtHistory (wChain 20) wPid (fun _ => []) (fun _ => 0) ∧
    ∃ (t16 t17 : SvmState) (m16 f17 : ChainAcct),
      Core.dispatch ACC_MEM_LO
        (serializeTx (wChain 20) (resolveMetas wDexKey wMktKey) [] resolveIx wPid) = .ok () t16 ∧
      let c1 := commitTx (wChain 20) (resolveMetas wDexKey wMktKey) [] t16
      c1.accts wMktKey = some m16 ∧
      (Market.readBytes m16.data).resolvedNum = 20 ∧
      (Market.readBytes m16.data).resolvedDen = 20 ∧
      Core.dispatch ACC_MEM_LO
        (serializeTx c1 (op17Metas wDexKey wMktKey wPflKey) [] op17Ix wPid) = .ok () t17 ∧
      (commitTx c1 (op17Metas wDexKey wMktKey wPflKey) [] t17).accts wPflKey = some f17 ∧
      (PortfolioHeader.readBytes f17.data).capital = 120 :=
  ⟨wChain_debtHistory 20 0 wDexData20_facts wMktData20_facts (by decide),
    wChain_exec 20 (by decide) wDexData20_facts wMktData20_facts⟩

/-- Concrete non-vacuity witness (nonzero bad debt, `U = 5`):
Runs compiled `Core.dispatch` Op 16 (`ResolveMarket`) followed by Op 17 (`ClaimResolved`) on
`wChain 15` (`posPnl = 20 > 0`, `realizedPool = 15`, `totalPosPnl = 20`, `insFronted = 0`,
`capital = 100`), proving `resolvedNum = 15, resolvedDen = 20`, tight haircut `20 - 15 = 5 ≤ 5`,
and exact haircutted payout `100 → 115`. -/
theorem concrete_nonzero_debt_haircut_witness :
    MarketDebtHistory (wChain 15) wPid (fun _ => []) (fun _ => 5) ∧
    ∃ (t16 t17 : SvmState) (m16 f17 : ChainAcct),
      Core.dispatch ACC_MEM_LO
        (serializeTx (wChain 15) (resolveMetas wDexKey wMktKey) [] resolveIx wPid) = .ok () t16 ∧
      let c1 := commitTx (wChain 15) (resolveMetas wDexKey wMktKey) [] t16
      c1.accts wMktKey = some m16 ∧
      (Market.readBytes m16.data).resolvedNum = 15 ∧
      (Market.readBytes m16.data).resolvedDen = 20 ∧
      Core.dispatch ACC_MEM_LO
        (serializeTx c1 (op17Metas wDexKey wMktKey wPflKey) [] op17Ix wPid) = .ok () t17 ∧
      (commitTx c1 (op17Metas wDexKey wMktKey wPflKey) [] t17).accts wPflKey = some f17 ∧
      (PortfolioHeader.readBytes f17.data).capital = 115 :=
  ⟨wChain_debtHistory 15 5 wDexData15_facts wMktData15_facts (by decide),
    wChain_exec 15 (by decide) wDexData15_facts wMktData15_facts⟩

end Percolator.Verify.TypedResolveWinnerWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveWinnerWitness."
