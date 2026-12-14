import Percolator.Verify.TypedResolveDebtWitnessMid
import Percolator.Verify.TypedResolveDebtWitnessEndA

/-!
# Concrete Genesis-to-Resolve Witness: Winner Fronting Step (`c14 → c15`, Issue #158)

Executes compiled `Core.dispatch` Op 10 (`RefreshLeg`) on winner W from `OpenAt 1771 13 c14`,
fronting `771` from insurance (`I = 1229, F = 771, totalPosPnl = 0`) with zero accrued bad debt.
-/

namespace Percolator.Verify.TypedResolveDebtWitnessEnd1

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.Verify.ChainLiveness
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedGenesisReachable
open Percolator.Verify.TypedResolveFrontedDebt
open Percolator.Verify.TypedResolveDebtBase Percolator.Verify.TypedResolveDebtSteps
open Percolator.Verify.TypedResolveDebtTrace
open Percolator.Verify.TypedResolveDebtWitnessFixture
open Percolator.Verify.TypedResolveDebtWitnessMidA Percolator.Verify.TypedResolveDebtWitnessMid1
open Percolator.Verify.TypedResolveDebtWitnessMid
open Percolator.Verify.TypedResolveDebtWitnessEndA
open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedLiveWinnerRealize
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)

def wMkt15 : Market :=
  { wMktAt 1771 13 with insurance := 1229, insFronted := 771, cumFronted := 771 }

def wHdrW15 : PortfolioHeader :=
  { wHdrWOpen with capital := 472, totalLockedMm := 1099, totalMm := 1099, totalIm := 1276 }

def wLegW15 : Leg :=
  { wLegWOpen with
    entryK := K_ZERO + (1771 - 1000) * K_SCALE
    cachedMm := 1099, cachedIm := 1276, lockedMm := 1099, lastRefreshSlot := 13 }

def wMkt16 : Market :=
  { wMkt15 with
    status := STATUS_WINDDOWN, insurance := 1949, insFronted := 51, cumRepaid := 720
    oiShort := 0, rawBasisShort := 0, activeLegs := 1 }

def wMkt17 : Market :=
  { wMkt16 with oiLong := 0, rawBasisLong := 0, activeLegs := 0 }

/-- Post-fronting state `c15` (`I = 1229, F = 771, totalPosPnl = 0`) right before bankruptcy liquidation. -/
structure Fronted15 (c : Chain) : Prop where
  slot : c.slot = 13
  db : NonPayerBounded c
  dex : ∃ d, c.accts wDex = some d ∧ d.owner = wPid ∧ d.data.size = Dex.size.toNat ∧
    (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Dex.readBytes d.data).quoteMint = wMint ∧
    (Dex.readBytes d.data).vaultPda = wVlt ∧ (Dex.readBytes d.data).totalCapital = 2291 ∧
    (Dex.readBytes d.data).totalInsurance = 1229 ∧ (Dex.readBytes d.data).totalResidual = 0 ∧
    (Dex.readBytes d.data).totalBuffer = 0
  mkt : ∃ m, c.accts wMkt = some m ∧ m.owner = wPid ∧ m.data.size = Market.size.toNat ∧
    Market.readBytes m.data = wMkt15
  pflW : ∃ fW, c.accts wPflW = some fW ∧ fW.owner = wPid ∧ fW.data.size = portfolioLayout.totalSize.toNat ∧
    PortfolioHeader.readBytes fW.data = wHdrW15 ∧
    portfolioLayout.readSlotBytes fW.data 0 = wLegW15 ∧
    ∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fW.data j = zeroLeg
  pflL : ∃ fL, c.accts wPflL = some fL ∧ fL.owner = wPid ∧ fL.data.size = portfolioLayout.totalSize.toNat ∧
    PortfolioHeader.readBytes fL.data = wHdrLOpen ∧
    portfolioLayout.readSlotBytes fL.data 0 = wLegLOpen ∧
    ∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fL.data j = zeroLeg
  vlt : ∃ v, c.accts wVlt = some v ∧ v.owner = splTokenProgId
  mint : c.accts wMint = some ⟨wMint, splTokenProgId, 1, mkMintData, false⟩
  liq : c.accts wTokLiq = some ⟨wTokLiq, splTokenProgId, 1, mkTokData wOracle 0, false⟩
  onlyPfl : ∀ pk pA, c.accts pk = some pA → IsPflAcct wPid pA → pk = wPflW ∨ pk = wPflL
  onlyMkt : ∀ mk mA, c.accts mk = some mA → IsMktAcct wPid mA → mk = wMkt

theorem onlyPfl_upd3 {c c' : Chain} {k1 k2 k3 : Pubkey} {a1 a2 a3 : ChainAcct}
    (h1 : c'.accts k1 = some a1) (h2 : c'.accts k2 = some a2) (h3 : c'.accts k3 = some a3)
    (hFr : ∀ k, k ≠ k1 → k ≠ k2 → k ≠ k3 → c'.accts k = c.accts k)
    (hN1 : ¬ IsPflAcct wPid a1) (hN2 : ¬ IsPflAcct wPid a2)
    (hK3 : k3 = wPflW ∨ k3 = wPflL)
    (hOld : ∀ pk pA, c.accts pk = some pA → IsPflAcct wPid pA → pk = wPflW ∨ pk = wPflL) :
    ∀ pk pA, c'.accts pk = some pA → IsPflAcct wPid pA → pk = wPflW ∨ pk = wPflL := by
  intro pk pA ha hp
  by_cases e1 : pk = k1
  · subst e1
    rw [h1] at ha
    cases ha
    exact absurd hp hN1
  · by_cases e2 : pk = k2
    · subst e2
      rw [h2] at ha
      cases ha
      exact absurd hp hN2
    · by_cases e3 : pk = k3
      · subst e3
        exact hK3
      · exact hOld pk pA ((hFr pk e1 e2 e3).symm.trans ha) hp

theorem onlyMkt_upd3 {c c' : Chain} {k1 k2 k3 : Pubkey} {a1 a3 : ChainAcct}
    (h1 : c'.accts k1 = some a1) (h3 : c'.accts k3 = some a3)
    (hFr : ∀ k, k ≠ k1 → k ≠ k2 → k ≠ k3 → c'.accts k = c.accts k)
    (hN1 : ¬ IsMktAcct wPid a1) (hK2 : k2 = wMkt) (hN3 : ¬ IsMktAcct wPid a3)
    (hOld : ∀ mk mA, c.accts mk = some mA → IsMktAcct wPid mA → mk = wMkt) :
    ∀ mk mA, c'.accts mk = some mA → IsMktAcct wPid mA → mk = wMkt := by
  intro mk mA ha hm
  by_cases e2 : mk = k2
  · exact e2.trans hK2
  · by_cases e1 : mk = k1
    · subst e1
      rw [h1] at ha
      cases ha
      exact absurd hm hN1
    · by_cases e3 : mk = k3
      · subst e3
        rw [h3] at ha
        cases ha
        exact absurd hm hN3
      · exact hOld mk mA ((hFr mk e1 e2 e3).symm.trans ha) hm

/-- Compiled trace from clean `InitDex` genesis through winner W's fronting `RefreshLeg` (`c15`). -/
theorem wGenesis_to_c15 :
    ∃ c1 c15 log15,
      InitDexStep wW wC0 [wPayer] wMint wPayer c1 ∧
      DebtChainTrace wW log15 c1 c15 ∧
      (∀ r ∈ log15, AllActiveNoSatLoss wPid r.pre) ∧
      traceUncoveredDebt log15 wMkt = 0 ∧
      Fronted15 c15 := by
  obtain ⟨c1, c14, log14, hInit, hTr14, hNo14, hU14, o14⟩ := wGenesis_to_c14
  obtain ⟨d14, hd14, hd14O, hd14S, hd14M, _, hd14QM, hd14VP, _, hd14TC, hd14TI, hd14TR, _, hd14TB⟩ := o14.dex
  obtain ⟨m14, hm14, hm14O, hm14S, hm14R⟩ := o14.mkt
  obtain ⟨fW14, hfW14, hfW14O, hfW14S, hfW14H, hfW140, hfW14Rest⟩ := o14.pflW
  obtain ⟨fL14, hfL14, hfL14O, hfL14S, hfL14H, hfL140, hfL14Rest⟩ := o14.pflL
  obtain ⟨v14, hv14, hv14O, _⟩ := o14.vlt
  have hB15 : AgaveTxBounds c14 (op17Metas wDex wMkt wPflW) [] refreshIx :=
    wBounds o14.db (by decide) (by decide) (by decide)
  have hfW140' : portfolioLayout.readSlotBytes fW14.data (0 : UInt64).toNat = wLegWOpen := hfW140
  have hMd14 : markedD (Dex.readBytes d14.data) wHdrWOpen wLegWOpen (wMktAt 1771 13) =
      Dex.readBytes d14.data := by
    unfold markedD
    rw [ite_eq_right (by decide)]
  have hRef14 : RefreshAccounts wDex wMkt d14 m14 fW14 0 := by
    have h0 : (0 : UInt64).toNat = 0 := rfl
    refine
      { magic := ⟨hd14M, hm14R ▸ rfl, hfW14H ▸ rfl⟩
        linked := ⟨hm14R ▸ rfl, hfW14H ▸ rfl⟩
        index := by decide
        first := fun j hj => absurd hj (by rw [h0]
                                           omega)
        target := by
          rw [hfW140', hm14R]
          exact ⟨by decide, rfl, rfl⟩
        side := by
          rw [hfW140']
          decide
        risk := by
          rw [hfW140']
          decide
        live := by
          rw [hm14R, hfW140']
          exact ⟨rfl, by decide, by decide, by decide⟩
        nonbankrupt := by
          rw [hm14R, hfW14H, hfW140']
          decide
        fits :=
          { loss := fun hLt => by
              rw [hm14R, hfW140'] at hLt
              exact absurd hLt (by decide)
            payout := by
              rw [hm14R, hfW14H, hfW140', hMd14]
              exact
                { posTot := by decide
                  residual := by
                    rw [hd14TR]
                    decide
                  insurance := fun _ => by decide
                  totalInsurance := fun _ => by
                    rw [hd14TI]
                    decide
                  fronted := fun _ => by decide
                  capital := by decide
                  totalCapital := by
                    rw [hd14TC]
                    decide
                  available := by decide
                  cap := by decide }
            margins := by
              rw [hm14R, hfW14H, hfW140', hMd14]
              intro D' M' H' r hP
              cases hP
              all_goals
                unfold SyncFits
                decide } }
  obtain ⟨t15, nM15, nI15, hDisp15, hNm15, hNi15,
      ⟨d15, m15, fW15, hd15, hm15, hfW15, hd15O, hm15O, hfW15O, hd15S, hm15S, hfW15S,
        hd15R, hm15R, hfW15H, hfW150, hfW15Rest⟩, hFr15⟩ :=
    op10_refreshWinner_open_exact_constructive c14 wPid wDex wMkt wPflW d14 m14 fW14 hB15 (by decide)
      hd14 hm14 hfW14 ⟨hd14O, hm14O, hfW14O⟩ ⟨hd14S, hm14S, hfW14S⟩ 0 hRef14
      (by rw [hm14R, hfW140']
          decide)
      (by rw [hm14R, hfW14H, hfW140']
          unfold PoolOrFrontFunded
          decide)
      (by rw [hm14R, hfW14H, hfW140']
          unfold SyncFits
          decide)
  let c15 := commitTx c14 (op17Metas wDex wMkt wPflW) [] t15
  have hT15 := wStep_append hTr14 rfl rfl
    (wLiveStep (o := .refreshLeg) hB15 (by decide) (by decide) (by decide) (fun h => by cases h) hDisp15)
    hNo14 (openAt_noSat (by decide) (by decide) o14) hU14 rfl
  have hm15Eq : Market.readBytes m15.data = wMkt15 := by
    rw [hm15R, hm14R, hfW14H, hfW140']
    decide
  have hNmEq : nM15 = 1099 := UInt64.toNat_inj.mp (by
    rw [hNm15, hm14R, hfW14H, hfW140']
    decide)
  have hNiEq : nI15 = 1276 := UInt64.toNat_inj.mp (by
    rw [hNi15, hm14R, hfW14H, hfW140']
    decide)
  have hfW15HEq : PortfolioHeader.readBytes fW15.data = wHdrW15 := by
    rw [hfW15H, hNmEq, hNiEq, hm14R, hfW14H, hfW140']
    decide
  have hfW150Eq : portfolioLayout.readSlotBytes fW15.data 0 = wLegW15 := by
    change portfolioLayout.readSlotBytes fW15.data (0 : UInt64).toNat = wLegW15
    rw [hfW150, hNmEq, hNiEq, hm14R, hfW14H, hfW140', o14.slot]
    decide
  have hD15Eq : Dex.readBytes d15.data =
      { Dex.readBytes d14.data with
        totalResidual := (Dex.readBytes d14.data).totalResidual - 0
        totalInsurance := (Dex.readBytes d14.data).totalInsurance - 771
        totalCapital := (Dex.readBytes d14.data).totalCapital + 771 } := by
    rw [hd15R, hm14R, hfW14H, hfW140']
    rfl
  have hd15M : (Dex.readBytes d15.data).magic = MAGIC_DEX := hD15Eq ▸ hd14M
  have hd15TC : (Dex.readBytes d15.data).totalCapital = 2291 := by
    rw [hD15Eq, hd14TC]
    rfl
  have hd15TI : (Dex.readBytes d15.data).totalInsurance = 1229 := by
    rw [hD15Eq, hd14TI]
    rfl
  have hd15TR : (Dex.readBytes d15.data).totalResidual = 0 := by
    rw [hD15Eq, hd14TR]
    rfl
  have hDb15 : NonPayerBounded c15 := npb_step o14.db (ks := [wDex, wMkt, wPflW])
    (fun k hk => hFr15 k (by simp_all) (by simp_all) (by simp_all)) (fun k a hk _ ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · rw [hd15] at ha
        cases ha
        exact (hd15S.trans hd14S) ▸ (by decide)
      · rw [hm15] at ha
        cases ha
        exact (hm15S.trans hm14S) ▸ (by decide)
      · rw [hfW15] at ha
        cases ha
        exact (hfW15S.trans hfW14S) ▸ (by decide))
  refine ⟨c1, c15, _, hInit, hT15.1, hT15.2.1, hT15.2.2, ⟨o14.slot, hDb15,
    ⟨d15, hd15, hd15O, hd15S.trans hd14S, hd15M, hD15Eq ▸ hd14QM, hD15Eq ▸ hd14VP,
      hd15TC, hd15TI, hd15TR, hD15Eq ▸ hd14TB⟩,
    ⟨m15, hm15, hm15O, hm15S.trans hm14S, hm15Eq⟩,
    ⟨fW15, hfW15, hfW15O, hfW15S.trans hfW14S, hfW15HEq, hfW150Eq,
      fun j hj hne => (hfW15Rest j hj hne).trans (hfW14Rest j hj hne)⟩,
    ⟨fL14, (hFr15 wPflL (by decide) (by decide) (by decide)).trans hfL14,
      hfL14O, hfL14S, hfL14H, hfL140, hfL14Rest⟩,
    ⟨v14, (hFr15 wVlt (by decide) (by decide) (by decide)).trans hv14, hv14O⟩,
    (hFr15 wMint (by decide) (by decide) (by decide)).trans
      ((o14.clean wMint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans wC0_acct_mint),
    (hFr15 wTokLiq (by decide) (by decide) (by decide)).trans
      ((o14.clean wTokLiq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans wC0_acct_tokLiq),
    onlyPfl_upd3 hd15 hm15 hfW15 hFr15
      (fun h => (by decide : MAGIC_DEX ≠ MAGIC_PORTFOLIO) (hd15M.symm.trans h.2.2))
      (fun h => (by decide : MAGIC_MARKET ≠ MAGIC_PORTFOLIO) ((congrArg Market.magic hm15Eq).symm.trans h.2.2))
      (Or.inl rfl) o14.onlyPfl,
    onlyMkt_upd3 hd15 hfW15 hFr15
      (fun h => (by decide : MAGIC_DEX ≠ MAGIC_MARKET) (hd15M.symm.trans h.2.2)) rfl
      (fun h => (by decide : MAGIC_PORTFOLIO ≠ MAGIC_MARKET)
        ((congrArg PortfolioHeader.magic hfW15HEq).symm.trans h.2.2))
      o14.onlyMkt⟩⟩

#print axioms wGenesis_to_c15

end Percolator.Verify.TypedResolveDebtWitnessEnd1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtWitnessEnd1."
