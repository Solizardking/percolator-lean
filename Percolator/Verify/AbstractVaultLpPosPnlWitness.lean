import Percolator.Verify.AbstractVaultLpPosPnlContract
import Percolator.Verify.AbstractVaultPackLpWithdraw
import LeanSVM.Verify.Hygiene
/-!
Closed, non-vacuous compiled witness for atomic linked-CPI positive-payout
`VaultLpStep.vaultWithdrawCpi` (`payout = 200000 > 0`) on a portfolio with STRICTLY POSITIVE
unrealized PnL (`posPnl = 200000 > 0`, `navDep = 1200000 > VaultRealizedEquity`), proving exact
pro-rata payout against `totCap` with ZERO `deferredCoreCpiHandler` and ZERO `hCapLe` (Issue #150).
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultLpPosPnlWitness
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.MathSpecs Percolator Percolator.PercolatorVault Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractVaultLpNavMath Percolator.Verify.AbstractVaultLpReceiptNi
open Percolator.Verify.AbstractVaultLpWithdrawPre Percolator.Verify.AbstractVaultLpWithdrawPreProof
open Percolator.Verify.AbstractVaultLpStep Percolator.Verify.AbstractVaultLpWitnessFixture
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultLpFlatWdBridge
open Percolator.Verify.AbstractVaultLpPosPnlFixture Percolator.Verify.AbstractVaultLpPosPnlBridge
open Percolator.Verify.AbstractVaultLpPosPnlContract Percolator.Verify.AbstractCpiWitnessKit
open Percolator.Verify.AbstractVaultPackCompiled Percolator.Verify.AbstractVaultPackLpWithdraw
private theorem accs_ext {a b : Accs} (h : a.receipt :: a.owner :: Hdrs a = b.receipt :: b.owner :: Hdrs b) :
    a = b := by
  cases a
  cases b
  simp only [Hdrs, Seven, List.cons_append, List.nil_append, List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- Post-state of the vault prefix (`pvWithdrawPreCpi`) as a closed term shared by the kernel checks. -/
private abbrev uB : SvmState := stepPost (pvWithdrawPreCpi ACC_MEM_LO wdrPosPre0)

private theorem wdrPos_pre_check :
    (match pvWithdrawPreCpi ACC_MEM_LO wdrPosPre0 with
     | .ok (a, p, _, nm) _ =>
       decide (a.receipt :: a.owner :: Hdrs a = sampleWdrAccs.receipt :: sampleWdrAccs.owner :: Hdrs sampleWdrAccs) &&
       (p == 200000) && (nm == 0)
     | .err _ _ => false) = true := by
  decide +kernel

private theorem uB_facts :
    1300 ≤ uB.stackSp.toNat ∧ uB.callerProgramId.length = 32 ∧ uB.cpiBaselineMem.isNone = true ∧
    uB.txDataAllocated = 0 ∧ ∀ x ∈ Seven sampleWdrAccs, CallerAccount uB x := by
  simp only [Seven, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem uB_geom : VtGeom uB sampleWdrAccs.dex sampleWdrAccs.vaultPfl sampleWdrAccs.vaultAuthPda
    sampleWdrAccs.destTok sampleWdrAccs.mint sampleWdrAccs.dexVault sampleWdrAccs.tokProg := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  all_goals
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel

private theorem uB_cpiMem :
    CpiMemH sampleWdrAccs (uB.readU8 (AccountView.dataPtr sampleWdrAccs.vault + PvOff.pdaBump)) uB :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, uB_geom⟩

private theorem wdrPosPv_run_ok :
    ∃ a mk u t,
      pvWithdrawPreCpi ACC_MEM_LO wdrPosPre0 = .ok (a, (200000 : UInt64), mk, 0) u ∧
      1265 ≤ u.stackSp.toNat ∧
      hwCpi a 200000 mk 0 u = .ok () t := by
  cases hPre : pvWithdrawPreCpi ACC_MEM_LO wdrPosPre0 with
  | err _ _ =>
    have hC := wdrPos_pre_check
    rw [hPre] at hC
    cases hC
  | ok r u =>
    rcases r with ⟨a, pay, mk, nm⟩
    have hC := wdrPos_pre_check
    rw [hPre] at hC
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
    obtain ⟨⟨hA, rfl⟩, rfl⟩ := hC
    obtain rfl := accs_ext hA
    have hU : uB = u := congrArg stepPost hPre
    subst hU
    obtain ⟨hSp1300, hCallerLen, hNoBase, hTxAlloc, hCaller⟩ := uB_facts
    obtain ⟨b, _, _, _, _, _, _, ed, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hB2B3, _, _, hSpHi2, hU2Cpi⟩ := pvWithdrawPreCpi_bounds_linked wdrPosPv_bounds hPre
    have hU2Mem : ∀ x, sampleWdrAccs.destTok.toNat ≤ x.toNat → uB.mem x = wdrPosPre0.mem x := fun x hx =>
      hB2B3 x (by
        rintro (hSt | hBel)
        · have : STACK_MEM_HI.toNat ≤ sampleWdrAccs.destTok.toNat := by decide
          omega
        · have hD : sampleWdrAccs.destTok = b.slotPtr 3 := ed
          change x.toNat < (b.slotPtr 3).toNat at hBel
          rw [← hD] at hBel
          omega)
    have h56 : (56 : UInt64).toNat = 56 := rfl
    obtain ⟨tPv, hHw, _⟩ := hwCpi_run sampleWdrAccs 200000 mk uB (by decide) ⟨hSp1300, hSpHi2⟩
      sampleWdr_hdr_mem (by decide) hCaller uB_cpiMem hCallerLen (Option.isNone_iff_eq_none.mp hNoBase)
      (fun P hFr hPl hSpP => by
        obtain ⟨m1, sp1, rfl⟩ := hPl
        exact wdrPos_payment_contract
          (fun x hx => (hFr x (fun hSt => by
            have : STACK_MEM_HI.toNat ≤ sampleWdrAccs.destTok.toNat := by decide
            rcases hSt with hSt | hF
            · omega
            · exact hF)).trans (hU2Mem x hx))
          (by rw [hSpP, u64_sub_toNat_noWrap (by omega)]
              omega)
          (by rw [hSpP, u64_sub_toNat_noWrap (by omega)]
              omega)
          hTxAlloc hU2Cpi)
    exact ⟨sampleWdrAccs, mk, uB, tPv, rfl, by omega, hHw⟩
/-- Closed inhabitant of atomic linked-CPI `VaultLpStep.vaultWithdrawCpi` with **POSITIVE PAYOUT
`payout = 200000`** AND strictly positive unrealized PnL (`posPnl = 200000 > 0`,
`navDep = 1200000 > realized = 1000000`), with `[sampleUser2Key]` ONLY outer signers. -/
theorem witness_vaultWithdrawCpi_posPnl_step :
    ∃ c' postPfl,
      VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
        sampleDbPosPnl c' ∧
      (legOf sampleLpPflPosPnlAcct 0).posPnl = 200000 ∧
      0 < (legOf sampleLpPflPosPnlAcct 0).posPnl.toNat ∧
      vaultTotalShares c' sampleVaultKey = 800000 ∧
      c'.accts sampleLpPflKey = some postPfl ∧
      VaultRealizedEquity postPfl = 800000 := by
  obtain ⟨a, mk, uB2, tPv, hPre, hRoom, hCpi⟩ := wdrPosPv_run_ok
  have hPflLk : sampleDbPosPnl.accts sampleLpPflKey = some sampleLpPflPosPnlAcct := by
    change samplePosPnlAccts.find? (fun a => a.key == sampleLpPflKey) = some sampleLpPflPosPnlAcct
    unfold samplePosPnlAccts
    apply List.find?_cons_of_pos
    decide +kernel
  have hVltLk : sampleDbPosPnl.accts sampleVaultKey = some sampleVaultAcct := by
    change samplePosPnlAccts.find? (fun a => a.key == sampleVaultKey) = some sampleVaultAcct
    unfold samplePosPnlAccts
    rw [List.find?_cons_of_neg (by decide +kernel)]
    apply List.find?_cons_of_pos
    decide +kernel
  have hTot0 : vaultTotalShares sampleDbPosPnl sampleVaultKey = 1000000 := by
    unfold vaultTotalShares Chain.acctOrEmpty
    rw [hVltLk]
    decide +kernel
  have hPnl : (legOf sampleLpPflPosPnlAcct 0).posPnl = 200000 := by decide +kernel
  obtain ⟨postPfl, hStep, hTot, hPfl, hReal, _⟩ := withdraw_cpi_auth_step wdrPosPv_bounds (by decide) rfl rfl
    (ro_of_all (by decide +kernel : wdrPosPvMetas.all (fun m => !m.isWritable || m.key != sampleOtherRecKey) = true))
    (by decide +kernel) ⟨⟨sampleVaultAcct, hVltLk, rfl, by decide +kernel, by decide +kernel⟩, hTot0.symm ▸ by decide⟩
    hPflLk rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) hTot0 hRoom (by decide) (by decide)
    (fun h => by cases h) hPre hCpi
  exact ⟨_, postPfl, hStep, hPnl, hPnl ▸ (by decide), hTot, hPfl, hReal⟩
#print axioms witness_vaultWithdrawCpi_posPnl_step
end Percolator.Verify.AbstractVaultLpPosPnlWitness
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpPosPnlWitness."
