import Percolator.Verify.TypedWindDownGenesisBook
import Percolator.Verify.TypedWindDownDynDrain

/-!
# Unconditional Wind-Down Exit from Genesis with Flat Claimants (Issue #146 P1 #1, P1 #2, P2)

Provides `winddown_composed_exit_from_genesis_book` for ANY `STATUS_WINDDOWN` market reachable
from clean `InitDex` genesis across ALL open-leg drain classes (non-losing, solvent-losing,
bankrupt) PLUS arbitrary flat `posPnl > 0` claimants, with:
- ZERO `BankruptSupply` side-assumptions,
- ZERO sibling-disjointness (`StepDisjoint`/`trailDisjoint`) side-assumptions,
- ZERO `insuranceAuth ≠ 0 ∧ bufferAuth ≠ 0` assumptions (all 4 dust-routing branches covered),
- single-state initial-book `BookMarginFits w mk cN` (ZERO future-state `∀ c'` quantification,
  proved preserved along every constructed drain step), and
- full claimant uniqueness, completeness, and explicit pre-state account linkage exported.
-/

namespace Percolator.Verify.TypedWindDownGenesisFull

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownZeroOiDrain TypedWindDownPlan
open TypedWindDownReachableAux TypedWindDownBookBase TypedWindDownBookStep TypedWindDownBookEntry
open TypedMarketBookBase TypedMarketBookTrace TypedMarketBookExtractAux TypedMarketBookExtract
open TypedResolvedClaimInv TypedResolvedClaimDrain TypedResolvedOp1617General
open TypedWindDownGenesisBookAux TypedWindDownGenesisStep TypedWindDownGenesisBook
open TypedWindDownDynProbe TypedWindDownDynPrep TypedWindDownDynDrain
open Classical

private theorem resolveMarket_nonOut :
    IxOp.resolveMarket ≠ 7 ∧ IxOp.resolveMarket ≠ 9 ∧ IxOp.resolveMarket ≠ 12 ∧
    IxOp.resolveMarket ≠ 21 ∧ IxOp.resolveMarket ≠ 25 := by decide

private theorem claimResolved_nonOut :
    IxOp.claimResolved ≠ 7 ∧ IxOp.claimResolved ≠ 9 ∧ IxOp.claimResolved ≠ 12 ∧
    IxOp.claimResolved ≠ 21 ∧ IxOp.claimResolved ≠ 25 := by decide

private theorem dex_ne_mkt_of_gb {w : TypedWorld} {c : AccountDb} {d m : ChainAcct} {mk : Pubkey}
    (gb : GenesisBookInv w c) (hd : c.accts w.dexKey = some d)
    (hm : MarketAt w.progId w.dexKey c mk m) : w.dexKey ≠ mk := by
  intro hEq
  subst hEq
  obtain ⟨d0, _, hd0, ⟨_, _, dm⟩, _⟩ := gb.gi.inv
  cases Option.some.inj (hd.symm.trans hd0)
  cases Option.some.inj (hd.symm.trans hm.1)
  have h1 : (Dex.readBytes d.data).magic = MAGIC_DEX := dm
  have h2 : (Market.readBytes d.data).magic = MAGIC_MARKET := hm.2.1.2.2
  have hEqM : (Dex.readBytes d.data).magic = (Market.readBytes d.data).magic := rfl
  rw [h1, h2] at hEqM
  exact absurd hEqM (by decide)

/-- End-to-end unconditional genesis-to-exit wind-down theorem: drains ALL open legs (non-losing,
    solvent-losing, bankrupt) with ZERO `BankruptSupply`, ZERO sibling-disjointness, and ZERO
    authority-nonzeroness assumptions, resolves the market via Op 16 (all 4 `insuranceAuth` /
    `bufferAuth` combinations), and drains ALL resolved claimants via Op 17 while exporting
    claimant uniqueness, completeness, and explicit pre-state account linkage. -/
theorem winddown_composed_exit_from_genesis_book (w : TypedWorld) {c0 c1 cN : AccountDb}
    {signers : List Pubkey} {mintKey payer mk : Pubkey} {m : ChainAcct}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (initStep : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace)
    (hcdb : ChainDataBounded cN) (hm : MarketAt w.progId w.dexKey cN mk m)
    (hwd : (mktOf m).status = STATUS_WINDDOWN)
    (hMF : BookMarginFits w mk cN) :
    ∃ (d : ChainAcct) (openJb flatJb : List Jb)
      (c₂ : AccountDb) (d₂ m₂ : ChainAcct) (c₃ : AccountDb) (d₃ m₃ : ChainAcct)
      (unpaid : List Jb) (c₄ : AccountDb) (d₄ m₄ : ChainAcct),
      cN.accts w.dexKey = some d ∧
      ExtractedBook w mk cN m openJb flatJb ∧
      OiLeRawMkt (mktOf m) ∧ RawOi (mktOf m) ∧
      (∃ tr12 : w.AgaveTrace cN c₂, VaultScopedTrace w tr12) ∧
      c₂.accts w.dexKey = some d₂ ∧ MarketAt w.progId w.dexKey c₂ mk m₂ ∧
      (mktOf m₂).oiLong = 0 ∧ (mktOf m₂).oiShort = 0 ∧
      (mktOf m₂).rawBasisLong = 0 ∧ (mktOf m₂).rawBasisShort = 0 ∧ (mktOf m₂).activeLegs = 0 ∧
      StpOp (worldPr w) IxOp.resolveMarket c₂ c₃ ∧
      c₃.accts w.dexKey = some d₃ ∧ MarketAt w.progId w.dexKey c₃ mk m₃ ∧
      (mktOf m₃).status = STATUS_RESOLVED ∧
      (w.dexKey :: mk :: unpaid.map Jb.key).Nodup ∧
      (∀ j ∈ unpaid, c₃.accts j.key = some j.acct ∧
        COk w.progId w.dexKey mk (mktOf m₃) j ∧ j.leg.lockedMm = 0) ∧
      (∀ pk p, PortfolioAt w.progId w.dexKey c₃ pk p → ∀ idx < 8,
        (legOf p idx).active ≠ 0 → (legOf p idx).market = mk →
        (⟨pk, p, UInt64.ofNat idx⟩ : Jb) ∈ unpaid) ∧
      (unpaid.map (·.leg.posPnl.toNat)).sum = (mktOf m₃).totalPosPnl.toNat ∧
      (unpaid.map (Jb.pay (mktOf m₃))).sum ≤ (mktOf m₃).realizedPool.toNat ∧
      (unpaid.map (Jb.pay (mktOf m₃))).sum ≤ (dexOf d₃).totalResidual.toNat ∧
      StepsNOp (worldPr w) IxOp.claimResolved unpaid.length c₃ c₄ ∧
      (∀ j ∈ unpaid, ∃ f, c₄.accts j.key = some f ∧
        pflOf f = { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay (mktOf m₃)) }) ∧
      c₄.accts w.dexKey = some d₄ ∧ MarketAt w.progId w.dexKey c₄ mk m₄ ∧
      (mktOf m₄).totalPosPnl = 0 ∧ (mktOf m₄).realizedPool = 0 ∧
      ∃ tr' : w.AgaveTrace c1 c₄, VaultScopedTrace w tr' := by
  have gb := genesisBookInv_from_genesis w genesis initStep scope
  obtain ⟨d, _, hd, _⟩ := gb.gi.inv
  have hOi := oiLeRaw_of_genesisInv gb.gi hm
  have hRawOi : RawOi (mktOf m) :=
    ⟨fun h => UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero (by
      have := hOi.1
      rw [h] at this
      exact this)),
    fun h => UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero (by
      have := hOi.2
      rw [h] at this
      exact this))⟩
  obtain ⟨openJb, flatJb, eb⟩ := extract_book_of_genesisBookInv gb hd hm
  obtain ⟨c₂, d₂, m₂, tr12, sc12, gb₂, hcdb₂, hd₂, hm₂, hWd₂, al, rl, rs, ol, os⟩ :=
    drain_all_open_legs_dyn gb hcdb hd hm hwd hMF
  obtain ⟨tr02, sc02⟩ := trace_trans scope sc12
  have hne := dex_ne_mkt_of_gb gb₂ hd₂ hm₂
  obtain ⟨d20, _, hd20, ⟨od₂, sd₂, dm₂⟩, _⟩ := gb₂.gi.inv
  cases Option.some.inj (hd₂.symm.trans hd20)
  by_cases hPnl : (mktOf m₂).totalPosPnl = 0
  · have hbd : AgaveTxBounds c₂ (resolveMetas w.dexKey mk) [] resolveIx :=
      bounds_of_cdb _ _ _ hcdb₂ (by simp [resolveMetas]) (by decide)
    obtain ⟨t, ok, d₃, m₃, hd₃, hm₃a, od₃, om₃, sd₃, sm₃, _, mm₃, md₃, hSt₃, hTp₃, hRp₃⟩ :=
      op16_resolveMarket_zero_pnl_general c₂ w.progId w.dexKey mk d₂ m₂ hne hd₂ hm₂.1 od₂
        hm₂.2.1.1 sd₂ hm₂.2.1.2.1 dm₂ hm₂.2.1.2.2 hm₂.2.2 hWd₂ ol os rl rs al hPnl
        (genesisBookInv_sweepFits gb₂ hd₂ hm₂) hbd
    let c₃ := commitTx c₂ (resolveMetas w.dexKey mk) [] t
    have res : StpOp (worldPr w) IxOp.resolveMarket c₂ c₃ :=
      ⟨agaveStep_of_dispatch_ok hbd ok (by simp), _, _, t, hbd, by decide, by decide, ok, rfl⟩
    have gb₃ := genesisBookInv_stpOp resolveMarket_nonOut gb₂ res
    have hm₃ : MarketAt w.progId w.dexKey c₃ mk m₃ := ⟨hm₃a, ⟨om₃, sm₃.trans hm₂.2.1.2.1, mm₃⟩, md₃⟩
    obtain ⟨tr03, sc03⟩ := stpOp_extend_vaultScopedTrace w resolveMarket_nonOut sc02 res
    have hCompEmpty : ∀ pk p, PortfolioAt w.progId w.dexKey c₃ pk p → ∀ idx < 8,
        (legOf p idx).active ≠ 0 → (legOf p idx).market = mk →
        (⟨pk, p, UInt64.ofNat idx⟩ : Jb) ∈ ([] : List Jb) := fun pk p hp idx hilt hAct hMkt => by
      obtain ⟨unp, hNdU, hCok, hComp, hSum, hPP, hPR⟩ :=
        resolved_pool_ge_remaining_of_genesisBookInv gb₃ hd₃ hm₃ hSt₃
      have hMem := hComp pk p hp idx hilt hAct hMkt
      have hPnlPos : 0 < (⟨pk, p, UInt64.ofNat idx⟩ : Jb).leg.posPnl.toNat :=
        (hCok _ hMem).2.1.target.2.2.2.2.2
      have hLe : (⟨pk, p, UInt64.ofNat idx⟩ : Jb).leg.posPnl.toNat ≤
          (unp.map (·.leg.posPnl.toNat)).sum := by
        clear hNdU hCok hComp hSum hPP hPR
        induction unp with
        | nil => cases hMem
        | cons a xs ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hMem with rfl | ht
          · omega
          · have := ih ht
            omega
      dsimp only [mktOf] at hSum
      rw [hTp₃] at hSum
      simp only [UInt64.toNat_zero] at hSum
      omega
    have hNd0 : (w.dexKey :: mk :: ([] : List Jb).map Jb.key).Nodup :=
      List.nodup_cons.mpr ⟨by simp [hne], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
    exact ⟨d, openJb, flatJb, c₂, d₂, m₂, c₃, d₃, m₃, [], c₃, d₃, m₃, hd, eb, hOi,
      hRawOi, ⟨tr12, sc12⟩, hd₂, hm₂, ol, os, rl, rs, al, res, hd₃, hm₃, hSt₃, hNd0,
      (fun _ h => by cases h), hCompEmpty,
      (by
        dsimp only [mktOf]
        rw [hTp₃]
        rfl),
      by simp, by simp, rfl,
      (fun _ h => by cases h), hd₃, hm₃, hTp₃, hRp₃, tr03, sc03⟩
  · have en₂ : WdEnv w.progId w.dexKey mk c₂ d₂ m₂ :=
      ⟨hcdb₂, hd₂, hm₂.1, od₂, hm₂.2.1.1, sd₂, hm₂.2.1.2.1, dm₂, hm₂.2.1.2.2, hm₂.2.2, hWd₂⟩
    obtain ⟨c₃, d₃, m₃, res, en₃, _, rm₃, _⟩ :=
      resolve_step (worldPr w) en₂.toEnv hne hWd₂ hm₂.2.2 ol os rl rs al hPnl
    have gb₃ := genesisBookInv_stpOp resolveMarket_nonOut gb₂ res
    have hm₃ : MarketAt w.progId w.dexKey c₃ mk m₃ :=
      ⟨en₃.hm, ⟨en₃.om, en₃.sm, (congrArg Market.magic rm₃).trans hm₂.2.1.2.2⟩,
        (congrArg Market.dex rm₃).trans hm₂.2.2⟩
    have hSt₃ : (mktOf m₃).status = STATUS_RESOLVED := congrArg Market.status rm₃
    obtain ⟨unpaid, c₄, d₄, m₄, hNd, hCok, hComp, hSum, hPP, hPR, clms, _, _, hd₄, hm₄,
      hTp0, hPool0, hPaid, _⟩ :=
      resolved_drain_all_of_genesisBookInv gb₃ en₃.cdb en₃.hd hm₃ hSt₃
    have hUnpaidNe : unpaid ≠ [] := fun hNil => by
      rw [hNil, List.map_nil, List.sum_nil] at hSum
      exact hPnl (UInt64.toNat_inj.mp ((congrArg Market.totalPosPnl rm₃).symm ▸ hSum.symm))
    obtain ⟨tr03, sc03⟩ := stpOp_extend_vaultScopedTrace w resolveMarket_nonOut sc02 res
    obtain ⟨tr04, sc04⟩ := stepsNOp_extend_vaultScopedTrace w claimResolved_nonOut sc03 clms
    exact ⟨d, openJb, flatJb, c₂, d₂, m₂, c₃, d₃, m₃, unpaid, c₄, d₄, m₄, hd, eb, hOi,
      hRawOi, ⟨tr12, sc12⟩, hd₂, hm₂, ol, os, rl, rs, al, res, en₃.hd, hm₃, hSt₃,
      hNd, hCok, hComp, hSum, hPP, hPR, clms, hPaid, hd₄, hm₄, hTp0, hPool0 hUnpaidNe, tr04, sc04⟩

#print axioms winddown_composed_exit_from_genesis_book

end Percolator.Verify.TypedWindDownGenesisFull

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownGenesisFull."
