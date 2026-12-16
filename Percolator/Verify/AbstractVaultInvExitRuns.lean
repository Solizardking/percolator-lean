import Percolator.Verify.AbstractVaultInvExitData

/-!
# Kernel-Checked Compiled Runs of the Inventory-Bearing Exit Fixture (Issue #195)

Each run is evaluated by pure kernel reduction (`decide +kernel`) of the compiled program on the
serialized transaction, with the compiled `OracleAmmMatcher.dispatch` linked by `matcherCpi`.
- `arm_run`: the compiled vault Op 7 (`RequestVaultAmmExit`) succeeds on `armS` (its exit trigger
  holds through the IM half, `10000 > 40000 / 5`), the matcher CPI stores `exitRequestSlot = 10`, and
  all four words it writes equal the stage `1` context words of the fill transaction.
- `fill_run`: the compiled Core Op 23 (`TradeWithMatcher`) succeeds on `fillS` against the ARMED matcher
  context, and all 976 bytes of the LP portfolio in its post-state equal the stage `2` LP portfolio as
  serialized in the Op 3 layout `wdS 2`.
- `fill_market_run`: the same post-state agrees with `wdS 2` on all 464 market bytes, all 136 `Dex`
  bytes, and the seven matcher context words the quote path touches or gates on (`seq`, the quote pair,
  `exitRequestSlot`, `minEquity`, and the two statistics words). The other context bytes of stage `2`
  are stage `1` literals and are NOT kernel-compared with the post-state (context reads go through the
  CPI write filter and exceed the per-declaration budget).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultInvExitRuns

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultLpOracleAmmFixture
open Percolator.Verify.AbstractVaultInvExitData

/-- Data pointer of the AMM context (account 4) in the Op 7 serialization. -/
def armCtx : Ptr := txData (ixDb 0) armMetas [] 4

/-- The four context words the matcher's `RequestAmmExit` writes: `exitRequestSlot`, `exitUnlockSlot`,
    `cumActiveSlots`, `lastRewardSlot`. -/
def armWords : List UInt64 := [320, 328, 360, 368]

theorem arm_check : WitnessAuto.stepOkPred (PercolatorVault.dispatch ACC_MEM_LO armS) (fun _ p =>
    p.readU64 (armCtx + AmmOff.exitRequestSlot) == 10 && armWords.all fun off =>
      p.readU64 (armCtx + off) == fillS.readU64 (txData (ixDb 1) ammMetas ammSigners 5 + off)) = true := by
  decide +kernel

/-- The compiled vault Op 7 arms the matcher context: `exitRequestSlot = 10` in its post-state, and the
    four words the matcher wrote are the stage `1` context words the fill transaction starts from. -/
theorem arm_run : ∃ post, PercolatorVault.dispatch ACC_MEM_LO armS = .ok () post ∧
    post.readU64 (armCtx + AmmOff.exitRequestSlot) = 10 ∧
    ∀ off ∈ armWords, post.readU64 (armCtx + off) =
      fillS.readU64 (txData (ixDb 1) ammMetas ammSigners 5 + off) := by
  obtain ⟨⟨⟩, post, run, chk⟩ := WitnessAuto.of_stepOkPred arm_check
  obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp chk
  exact ⟨post, run, beq_iff_eq.mp c1, fun off ho => beq_iff_eq.mp (List.all_eq_true.mp c2 off ho)⟩

/-- Data pointers of the LP portfolio (3), market (6) and `Dex` (0) in the Core Op 23 serialization. -/
def fillLp : Ptr := txData (ixDb 1) ammMetas ammSigners 3
def fillMkt : Ptr := txData (ixDb 1) ammMetas ammSigners 6
def fillDex : Ptr := txData (ixDb 1) ammMetas ammSigners 0
def fillCtx : Ptr := txData (ixDb 1) ammMetas ammSigners 5

/-- The matcher context words written (or gated on) by the quote path of the fill. -/
def ctxWords : List UInt64 := [8, 16, 24, 320, 376, 544, 552]

/-- The `ctxWords` of the AMM context in `post` equal those of the stage `2` Op 3 serialization. -/
def sameCtxWords (post : SvmState) : Bool :=
  ctxWords.all fun off => post.readU64 (fillCtx + off) == (wdS 2).readU64 (AccountView.dataPtr wdAmm + off)

/-- Bytes `lo .. lo + n` at `p` in `post` equal those at `q` in the stage `2` Op 3 serialization. -/
def sameBytes (p q : Ptr) (lo n : Nat) (post : SvmState) : Bool :=
  (List.range n).all fun j => post.mem (p + UInt64.ofNat (lo + j)) == (wdS 2).mem (q + UInt64.ofNat (lo + j))

theorem sameBytes_at {p q : Ptr} {lo n : Nat} {post : SvmState} (h : sameBytes p q lo n post = true) (j : Nat)
    (h1 : lo ≤ j) (h2 : j < lo + n) : post.mem (p + UInt64.ofNat j) = (wdS 2).mem (q + UInt64.ofNat j) := by
  have hj := List.all_eq_true.mp h (j - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (j - lo) = j from by omega] at hj
  exact beq_iff_eq.mp hj

theorem fill_check_lo : WitnessAuto.stepOkPred (Core.dispatch ACC_MEM_LO fillS)
    (fun _ p => sameBytes fillLp (AccountView.dataPtr wdA.vaultPfl) 0 488 p) = true := by decide +kernel

theorem fill_check_hi : WitnessAuto.stepOkPred (Core.dispatch ACC_MEM_LO fillS)
    (fun _ p => sameBytes fillLp (AccountView.dataPtr wdA.vaultPfl) 488 488 p) = true := by decide +kernel

theorem fill_check_mkt : WitnessAuto.stepOkPred (Core.dispatch ACC_MEM_LO fillS)
    (fun _ p => sameBytes fillMkt (AccountView.dataPtr wdMkt) 0 464 p) = true := by decide +kernel

theorem fill_check_dex : WitnessAuto.stepOkPred (Core.dispatch ACC_MEM_LO fillS)
    (fun _ p => sameBytes fillDex (AccountView.dataPtr wdA.dex) 0 136 p && sameCtxWords p) = true := by
  decide +kernel

/-- The compiled reducing fill succeeds against the armed matcher context and its post-state LP
    portfolio is bytewise the stage `2` LP portfolio of the Op 3 layout. -/
theorem fill_run : ∃ post, Core.dispatch ACC_MEM_LO fillS = .ok () post ∧
    ∀ j : Fin 976, post.mem (fillLp + UInt64.ofNat j.val) =
      (wdS 2).mem (AccountView.dataPtr wdA.vaultPfl + UInt64.ofNat j.val) := by
  obtain ⟨⟨⟩, p1, h1, c1⟩ := WitnessAuto.of_stepOkPred fill_check_lo
  obtain ⟨⟨⟩, p2, h2, c2⟩ := WitnessAuto.of_stepOkPred fill_check_hi
  obtain rfl : p1 = p2 := (SvmStep.ok.inj (h1.symm.trans h2)).2
  refine ⟨p1, h1, fun j => ?_⟩
  by_cases hj : j.val < 488
  · exact sameBytes_at c1 j.val (Nat.zero_le _) (by omega)
  · exact sameBytes_at c2 j.val (by omega) (by omega)

/-- The same post-state agrees with stage `2` on every market byte, every `Dex` byte and the matcher
    context words of `ctxWords`. -/
theorem fill_market_run : ∃ post, Core.dispatch ACC_MEM_LO fillS = .ok () post ∧
    (∀ j : Fin 464, post.mem (fillMkt + UInt64.ofNat j.val) =
      (wdS 2).mem (AccountView.dataPtr wdMkt + UInt64.ofNat j.val)) ∧
    (∀ j : Fin 136, post.mem (fillDex + UInt64.ofNat j.val) =
      (wdS 2).mem (AccountView.dataPtr wdA.dex + UInt64.ofNat j.val)) ∧
    ∀ off ∈ ctxWords, post.readU64 (fillCtx + off) = (wdS 2).readU64 (AccountView.dataPtr wdAmm + off) := by
  obtain ⟨⟨⟩, p1, h1, c1⟩ := WitnessAuto.of_stepOkPred fill_check_mkt
  obtain ⟨⟨⟩, p2, h2, c2⟩ := WitnessAuto.of_stepOkPred fill_check_dex
  obtain rfl : p1 = p2 := (SvmStep.ok.inj (h1.symm.trans h2)).2
  obtain ⟨c2, c3⟩ := Bool.and_eq_true_iff.mp c2
  exact ⟨p1, h1, fun j => sameBytes_at c1 j.val (Nat.zero_le _) (by omega),
    fun j => sameBytes_at c2 j.val (Nat.zero_le _) (by omega),
    fun off ho => beq_iff_eq.mp (List.all_eq_true.mp c3 off ho)⟩

end Percolator.Verify.AbstractVaultInvExitRuns

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultInvExitRuns."
