/-
  Percolator.Verify.AbstractCore21ForeignInflowWitness
  Constructive multi-DEX witness (`percolator-lean#190`): foreign DEX B executes a compiled
  Op 7 `WithdrawCollateral` paying `+1` atom directly into protected DEX A's vault PDA
  (`destTok = inflowVaultA`, balance `0 → 1`). Proves this inflow satisfies generalized
  `ConcreteForeignVaultFrame`, inhabits `CompiledCore21Step` AND (given the concrete companion share
  frame of Issue #176) `Compiled6ProgStep.core`,
  and preserves DEX A's `TierAInv` across both single-step and 6-program trace lifts!
-/
import Percolator.Verify.AbstractCore21ForeignInflowData

namespace Percolator.Verify.AbstractCore21ForeignInflowWitness

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOutageExit
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCore21Helpers Percolator.Verify.AbstractCore21MultiDex
open Percolator.Verify.AbstractCore21ForeignFrame Percolator.Verify.AbstractCore21TierA
open Percolator.Verify.AbstractComp6Demo Percolator.Verify.AbstractCore21ForeignInflowData

/-- **Concrete Foreign-DEX Op 7 Inflow Witness (`percolator-lean#190`)**:
    Foreign DEX B executes a real compiled `Core.dispatch` / `handleWithdrawCollateral` paying
    `+1` atom directly to `destTok = inflowVaultA` (DEX A's vault PDA, balance `0 → 1`).
    Proves this inflow satisfies generalized `ConcreteForeignVaultFrame`, inhabits both
    `CompiledCore21Step` and (given the concrete companion share frame of Issue #176)
    `Compiled6ProgStep.core`, and preserves `TierAInv` for DEX A! -/
theorem foreign_op7_inflow_to_dexA_vault_valid :
    ∃ t,
      let c' := commitTx inflowDb inflowMetas [inflowOwnB] t
      Core.dispatch ACC_MEM_LO (serializeTx inflowDb inflowMetas [inflowOwnB] (withdrawIx 1) inflowPid) = .ok () t ∧
      ConcreteForeignVaultFrame inflowPid inflowDexA inflowDb c' ∧
      CompiledCore21Step inflowPid inflowDexA defaultCpiHandler inflowDb c' ∧
      (∀ insP bufP vaultP adpP matP,
        AbstractCompShares.sharesOf (track6 insP bufP vaultP) c' =
          AbstractCompShares.sharesOf (track6 insP bufP vaultP) inflowDb →
        Compiled6ProgStep inflowPid insP bufP vaultP adpP matP inflowDexA defaultCpiHandler inflowDb c') ∧
      ∃ vA' w', c'.accts inflowVaultA = some vA' ∧ vA'.splAmount = 1 ∧
        AbsRel inflowPid c' w' ∧ TierAInv inflowDexA inflowMint inflowVaultA w' ∧
        w'.splBalances inflowVaultA = some 1 := by
  have hB := ChainLiveness.agaveTxBounds_of_chainDataBounded inflowDb inflowMetas [inflowOwnB] (withdrawIx 1)
    inflowDb_cdb (by decide) (by decide)
  have hFlat : ∀ j : UInt64, j.toNat < 8 →
      (portfolioLayout.readSlotBytes inflowPflBAcct.data j.toNat).active = 0 := fun j hj =>
    beq_iff_eq.mp (List.all_eq_true.mp inflowPflB_ok.2.2.2.2.2.2.2 j.toNat (List.mem_range.mpr hj))
  have hPdaB : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT inflowDexB
      (Dex.readBytes inflowDexBAcct.data).vaultBump) (pubkeyToBytes inflowPid) =
      pubkeyToBytes inflowVaultB := by
    rw [inflowDexB_ok.2.2.2.2.1]
    exact concreteTypedWorld.hVaultDerived
  have hVB : inflowVaultBAcct.splAmount.toNat = 10 := inflowVaultB_ok.2.2.2.2.2.2
  have hVA0 : inflowVaultAAcct.splAmount.toNat = 0 := inflowVaultA_ok.2.2.1
  obtain ⟨t, hDisp, _, _, _, _, _, vA', _, _, _, hvA', _, _, _, _, _, _, _, _, _, _, _, _, hDstAmt⟩ :=
    op7_withdraw_constructive inflowDb inflowPid inflowDexB inflowPflB inflowOwnB inflowVaultA inflowMint
      inflowVaultB splTokenProgId inflowDexBAcct inflowPflBAcct inflowVaultAAcct inflowMintAcct inflowVaultBAcct
      (withdrawIx 1) 1 hB (by decide) inflowDb_dexB inflowDb_pflB inflowDb_vaultA inflowDb_mint inflowDb_vaultB
      (withdrawIx_op 1) (withdrawIx_size 1 ▸ by decide) (withdrawIx_amount 1) (by decide)
      ⟨rfl, rfl⟩ ⟨inflowDexB_ok.1, inflowPflB_ok.1⟩ ⟨inflowDexB_ok.2.1, inflowPflB_ok.2.1⟩
      ⟨inflowPflB_ok.2.2.1, inflowPflB_ok.2.2.2.1⟩ rfl inflowDexB_ok.2.2.1 inflowDexB_ok.2.2.2.1
      (fun j hj => Or.inl (hFlat j hj))
      (by
        rw [show (PortfolioHeader.readBytes inflowPflBAcct.data).capital = 10 from inflowPflB_ok.2.2.2.2.1]
        decide)
      (by
        rw [show (PortfolioHeader.readBytes inflowPflBAcct.data).capital = 10 from inflowPflB_ok.2.2.2.2.1,
          show (PortfolioHeader.readBytes inflowPflBAcct.data).totalLockedMm = 0 from inflowPflB_ok.2.2.2.2.2.1]
        decide)
      (by
        rw [show (PortfolioHeader.readBytes inflowPflBAcct.data).capital = 10 from inflowPflB_ok.2.2.2.2.1,
          show (PortfolioHeader.readBytes inflowPflBAcct.data).totalLockedMm = 0 from inflowPflB_ok.2.2.2.2.2.1,
          show (PortfolioHeader.readBytes inflowPflBAcct.data).totalIm = 0 from inflowPflB_ok.2.2.2.2.2.2.1]
        decide)
      (by
        rw [show (Dex.readBytes inflowDexBAcct.data).totalCapital = 10 from inflowDexB_ok.2.2.2.2.2.2.1]
        decide)
      (by
        rw [show (Dex.readBytes inflowDexBAcct.data).vaultBalance = 10 from inflowDexB_ok.2.2.2.2.2.2.2]
        decide)
      ⟨rfl, rfl, rfl⟩ ⟨inflowVaultB_ok.1.2.1, inflowMint_ok.1, inflowVaultA_ok.1.2.1⟩
      inflowMint_ok.2.2 (inflowMint_ok.2.1.trans inflowDexB_ok.2.2.2.2.2.1.symm)
      inflowVaultB_ok.1.2.2 inflowVaultA_ok.1.2.2 inflowVaultB_ok.2.1 inflowVaultA_ok.2.2.2.1
      inflowVaultB_ok.2.2.2.1 inflowVaultA_ok.2.2.2.2 inflowVaultB_ok.2.2.1
      (by
        rw [hVB]
        decide)
      (by
        rw [hVA0]
        decide)
      hPdaB concreteTypedWorld.hVaultOff fun h => absurd (inflowVaultB_ok.2.2.2.2.1.symm.trans h) (by decide)
  have hRun : handleWithdrawCollateral ACC_MEM_LO
      (serializeTxWithCpi inflowDb inflowMetas [inflowOwnB] (withdrawIx 1) inflowPid defaultCpiHandler) =
      .ok () t := by
    rw [serializeTxWithCpi_default]
    have hRt := TypedWindDownAndLiveness.route_serialized (pid := inflowPid) hB (withdrawIx_size 1 ▸ by decide)
    rw [withdrawIx_op 1] at hRt
    exact hRt.symm.trans hDisp
  obtain ⟨hR₀, hI₀⟩ := inflow_abs_tierA
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave inflowPid
  have hNe22 : inflowPid ≠ splToken2022ProgId := by decide
  have hVSplA := singleDexHasVaultSpl_of_tierA hR₀ hI₀
  have hVSplB : SingleDexHasVaultSpl inflowPid inflowDb (metaKeyOrZero inflowMetas 0) := fun dB hDB _ => by
    have hDB' : inflowDb.accts inflowDexB = some dB := hDB
    obtain rfl := Option.some.inj (inflowDb_dexB.symm.trans hDB')
    rw [show (dexOf inflowDexBAcct).vaultPda = inflowVaultB from inflowDexB_ok.2.2.2.1]
    exact ⟨inflowVaultBAcct, inflowDb_vaultB, inflowVaultB_ok.1⟩
  have hDisj : ForeignVaultDistinct inflowPid inflowDexA inflowDb (metaKeyOrZero inflowMetas 0) :=
    ⟨by decide, fun dA hDA _ => by
      obtain rfl := Option.some.inj (inflowDb_dexA.symm.trans hDA)
      refine ⟨by
          rw [show (dexOf inflowDexAAcct).vaultPda = inflowVaultA from inflowDexA_ok.2.2.2.1]
          decide, fun dF hDF _ => by
        have hDF' : inflowDb.accts inflowDexB = some dF := hDF
        obtain rfl := Option.some.inj (inflowDb_dexB.symm.trans hDF')
        rw [show (dexOf inflowDexAAcct).vaultPda = inflowVaultA from inflowDexA_ok.2.2.2.1,
          show (dexOf inflowDexBAcct).vaultPda = inflowVaultB from inflowDexB_ok.2.2.2.1]
        exact ⟨by decide, by decide⟩⟩⟩
  have hCF := withdrawCollateral_foreignVaultFrame hVSplA hB hPol hNe22 hRun hDisj
  have hStep := compiledCore21_of_foreignWd hVSplA hVSplB hB hPol hNe22 hRun hDisj
  obtain ⟨w', hR', hI'⟩ := compiled_core21_trace_tierA inflowPid inflowDexA inflowMint inflowVaultA
    defaultCpiHandler hR₀ hI₀ (.step (.refl _) hStep)
  obtain ⟨dA', vBal', _, _, hVA', _, _, hVPA', _⟩ := hI'.dexBacked
  obtain ⟨vA'', hvLk'', _, hvAmt''⟩ := (hR'.splRel dA'.vaultPda vBal').mp hVA'
  have hAmt1 : vA'.splAmount = 1 := hDstAmt.trans (congrArg (· + 1) inflowVaultA_ok.2.1)
  have hvEq : vA'' = vA' := Option.some.inj (hvLk''.symm.trans (hVPA' ▸ hvA'))
  have hBal1 : vBal' = 1 := by
    rw [← hvAmt'', hvEq, hAmt1]
    decide
  exact ⟨t, hDisp, hCF, hStep, fun _ _ _ _ _ hSh => .core hStep hSh, vA', w', hvA', hAmt1, hR', hI',
    hBal1 ▸ hVPA' ▸ hVA'⟩

#print axioms foreign_op7_inflow_to_dexA_vault_valid
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCore21ForeignInflowWitness."

end Percolator.Verify.AbstractCore21ForeignInflowWitness
