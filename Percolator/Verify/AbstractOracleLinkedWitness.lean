import Percolator.Verify.AbstractOracleLinkedWitnessCore
import Percolator.Verify.AbstractOracleLinked
import LeanSVM.Verify.Hygiene

/-!
Non-vacuity of the compiled CPI-backed `OracleAdapter` crank step (Issue #176).

`oracleCpi_crank_run`: on the fixture chain `c0` the compiled `handleCrank`, run on `serializeLinkedCoreTx`
under the clock-carrying linked Core handler, succeeds and commits to the closed chain `c1`. The PDA-signed
2-account CPI runs the real compiled `Core.dispatch` at the caller's slot 100, past the market's last oracle
slot 50. `oracleCpi_crank_moves` reads the market before and after: the mark price goes from 1000000 to
1000500 and the last oracle slot from 50 to 100. The remaining premises of the refinement theorem are
discharged on the fixture, and `oracleCpi_crank_refines` instantiates it.
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractOracleLinkedWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.OracleAdapter
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCoreAdminOps
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractCpiWitnessKit
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractOracleLinkedCut
open Percolator.Verify.AbstractOracleLinkedWitnessPre Percolator.Verify.AbstractOracleLinkedWitnessCore
open Percolator.Verify.AbstractOracleLinked

private def sN : SvmState := over sPre regions
private def uN : SvmState := over u (slotRegions cSpecs cPostDpairs)
/-- The fixture chain after the crank. -/
def c1 : Chain := chainOf mktPost

private theorem w_marshal :
    cpiMarshalChecks coreKey sN buf infos 2 seeds 1 cSpecs cDpairs ixCore = true := by decide +kernel
private theorem w_writeback :
    cpiWritebackChecks sN uN (cpiInv sN buf infos 2 seeds 1) cSpecs = true := by decide +kernel
private theorem w_commit : commitCheck c0 metas0 []
    (cpiPostMem sN uN (cpiInv sN buf infos 2 seeds 1) cSpecs) c1 [mktKey] = true := by decide +kernel

private theorem w_bundle : CpiStepBundle coreKey (coreDispatchClock c0) defaultCpiHandler sPre u buf infos 2 seeds 1
    cSpecs cDpairs ixCore where
  handler := pre_handler
  marshal := of_over (P := fun s => cpiMarshalChecks coreKey s buf infos 2 seeds 1 cSpecs cDpairs ixCore = true)
    regions_ok w_marshal
  run := pre_alloc ▸ core_ok
  diff := pre_alloc ▸ core_diff
  writeback := of_over (P := fun s => cpiWritebackChecks s u (cpiInv s buf infos 2 seeds 1) cSpecs = true)
    regions_ok (of_over (P := fun x => cpiWritebackChecks sN x (cpiInv sN buf infos 2 seeds 1) cSpecs = true)
      core_regions w_writeback)

private theorem w_clean (k : Pubkey) (hw : metaIsWritable metas0 k = false) : c0.accts k = c1.accts k := by
  have hk : (mktKey == k) = false := by
    cases h : mktKey == k with
    | false => rfl
    | true =>
      rw [← beq_iff_eq.mp h] at hw
      exact absurd hw (by decide)
  change (chainOf mktPre).accts k = (chainOf mktPost).accts k
  simp only [chainOf, mkChain_accts, List.find?_cons, mkAcct, hk]

/-- **The compiled linked oracle crank runs and commits** on the fixture: `c0` steps to the closed chain
    `c1`. -/
theorem oracleCpi_crank_run : ∃ post, handleCrank ACC_MEM_LO
    (serializeLinkedCoreTx coreKey c0 metas0 [] ix0 adpProg (linkedCoreClock coreKey c0)) = .ok () post ∧
    commitTx c0 metas0 [] post = c1 := by
  rw [s0_eq]
  exact linked_cpi_commit (prog := handleCrank ACC_MEM_LO) w_bundle
    (fun sCpi hSys => ⟨sCpi, crank_forward pre_ok stage_ok hSys rfl, rfl⟩)
    (of_over (P := fun s => commitCheck c0 metas0 [] (cpiPostMem s u (cpiInv s buf infos 2 seeds 1) cSpecs) c1
      [mktKey] = true) regions_ok
      (of_over (P := fun x => commitCheck c0 metas0 [] (cpiPostMem sN x (cpiInv sN buf infos 2 seeds 1) cSpecs) c1
        [mktKey] = true) core_regions w_commit)) w_clean

/-- The market account of the fixture before and after the crank. -/
def mktAcctPre : ChainAcct := mkAcct mktKey coreKey 1 (baOfPieces mktPre)
def mktAcctPost : ChainAcct := mkAcct mktKey coreKey 1 (baOfPieces mktPost)

/-- **The step moves state**: the market mark price goes from 1000000 to 1000500 and its last oracle slot
    from 50 to 100, so the committed chain differs from `c0`. -/
theorem oracleCpi_crank_moves :
    c0.accts mktKey = some mktAcctPre ∧ c1.accts mktKey = some mktAcctPost ∧
    (mktOf mktAcctPre).markPrice = 1000000 ∧ (mktOf mktAcctPre).lastOracleSlot = 50 ∧
    (mktOf mktAcctPost).markPrice = 1000500 ∧ (mktOf mktAcctPost).lastOracleSlot = 100 :=
  ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem oracleCpi_crank_ne : c1 ≠ c0 := fun h => by
  obtain ⟨h0, h1, hp0, _, hp1, _⟩ := oracleCpi_crank_moves
  have hA : some mktAcctPost = some mktAcctPre := h1.symm.trans ((congrArg (fun c => c.accts mktKey) h).trans h0)
  have hP : (mktOf mktAcctPost).markPrice = (mktOf mktAcctPre).markPrice :=
    congrArg (fun a => (mktOf a).markPrice) (Option.some.inj hA)
  rw [hp0, hp1] at hP
  exact absurd hP (by decide)

/-- The static premises of `oracle_crank_linked_core_refines` on the fixture. -/
theorem oracleCpi_bounds : AgaveTxBounds c0 metas0 [] ix0 := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [metas0, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem oracleCpi_static : adpProg ≠ coreKey ∧ adpProg ≠ splTokenProgId ∧ metaKeyOrZero metas0 4 = coreKey :=
  ⟨by decide, by decide, rfl⟩

/-- **The refinement theorem is inhabited**: the fixture crank is an exact abstract `UpdateOracle` step from
    the canonical abstraction of `c0` to a world related to `c1`. -/
theorem oracleCpi_crank_refines :
    ∃ w', AbsRel coreKey c1 w' ∧ AbstractAdminStep (abstractOf coreKey c0) w' := by
  obtain ⟨post, hRun, hC⟩ := oracleCpi_crank_run
  exact hC ▸ oracle_crank_linked_core_refines (absRel_abstractOf coreKey c0) oracleCpi_bounds
    oracleCpi_static.1 oracleCpi_static.2.1 oracleCpi_static.2.2 hRun

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedWitness."
end Percolator.Verify.AbstractOracleLinkedWitness
