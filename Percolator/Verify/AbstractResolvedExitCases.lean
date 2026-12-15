import Percolator.Verify.AbstractResolvedExitGame

/-!
Concrete two-claimant Op 17 `ClaimResolved` witnesses (`decide +kernel`) and negative-control
re-entry mutation model (Issue #193).

Covers:
1. A→B order on an uneven pro-rata ratio (`5 / 8`, `posPnl = 3` and `5`, rounding + final dust sweep).
2. B→A order achieving identical individual credits (`101`, `203`), zero residual, and unrelated frame (`777`).
3. Stale same-claim packet refusal after B or A (`none`, zero double credit).
4. Deliberately failing negative-control model: discharged obligation re-entry preserves a naive
   principal-conservation monitor while violating `Contract` / 2-turn drain bound.
-/

namespace Percolator.Verify.AbstractResolvedExitCases

open Percolator.Verify.AbstractExitGame

/-! ## 1. Concrete Two-Claimant Pro-Rata & Sweep Model -/

structure TwoClaimState where
  aActive : Bool
  bActive : Bool
  aCap : Nat
  bCap : Nat
  cCap : Nat
  totalPosPnl : Nat
  realizedPool : Nat
  resNum : Nat
  resDen : Nat
  deriving DecidableEq

def initBook : TwoClaimState :=
  { aActive := true
    bActive := true
    aCap := 100
    bCap := 200
    cCap := 777
    totalPosPnl := 8
    realizedPool := 5
    resNum := 5
    resDen := 8 }

def calcPay (posPnl resNum resDen : Nat) : Nat :=
  if resDen = 0 then 0 else posPnl * resNum / resDen

def stepClaim (st : TwoClaimState) (isBob : Bool) : Option TwoClaimState :=
  if isBob then
    if !st.bActive then none
    else
      let pay := calcPay 5 st.resNum st.resDen
      let final := st.totalPosPnl == 5
      some
        { st with
          bActive := false
          bCap := st.bCap + pay
          totalPosPnl := st.totalPosPnl - 5
          realizedPool := if final then 0 else st.realizedPool - pay }
  else
    if !st.aActive then none
    else
      let pay := calcPay 3 st.resNum st.resDen
      let final := st.totalPosPnl == 3
      some
        { st with
          aActive := false
          aCap := st.aCap + pay
          totalPosPnl := st.totalPosPnl - 3
          realizedPool := if final then 0 else st.realizedPool - pay }

def runOrder (st : TwoClaimState) : List Bool → Option TwoClaimState
  | [] => some st
  | x :: xs =>
    match stepClaim st x with
    | some st' => runOrder st' xs
    | none => none

/-- Concrete A→B witness: Alice claims ordinary (`+1`), Bob claims final (`+3`, dust swept),
    Carol (`777`) untouched, and stale packet for Alice after A→B is refused (`none`). -/
theorem resolved_order_AB_witness :
    (match runOrder initBook [false, true] with
     | some st =>
       !st.aActive && !st.bActive &&
       st.aCap == 101 && st.bCap == 203 && st.cCap == 777 &&
       st.totalPosPnl == 0 && st.realizedPool == 0 &&
       (stepClaim st false).isNone
     | none => false) = true := by
  decide +kernel

/-- Concrete B→A witness: Bob claims ordinary (`+3`), Alice claims final (`+1`, dust swept),
    Carol (`777`) untouched, and stale packet for Alice after B→A is refused (`none`). -/
theorem resolved_order_BA_witness :
    (match runOrder initBook [true, false] with
     | some st =>
       !st.aActive && !st.bActive &&
       st.aCap == 101 && st.bCap == 203 && st.cCap == 777 &&
       st.totalPosPnl == 0 && st.realizedPool == 0 &&
       (stepClaim st false).isNone
     | none => false) = true := by
  decide +kernel

/-- Both orders A→B and B→A yield the exact same terminal ledger state, and a stale packet
    prepared for Alice before A→B or B→A is refused with zero double credit. -/
theorem resolved_order_commutes_and_stale_refused :
    (runOrder initBook [false, true] == runOrder initBook [true, false]) = true ∧
    (match stepClaim initBook false with
     | some stA =>
       stA.aCap == 101 && stA.totalPosPnl == 5 && stA.realizedPool == 4 &&
       (stepClaim stA false).isNone
     | none => false) = true ∧
    (match stepClaim initBook true with
     | some stB =>
       stB.bCap == 203 && stB.totalPosPnl == 3 && stB.realizedPool == 2 &&
       (match stepClaim stB false with
        | some stBA => stBA.aCap == 101 && stBA.totalPosPnl == 0 && stBA.realizedPool == 0
        | none => false)
     | none => false) = true := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 2. Concrete `ExitGame` Play Witness Under Rival Claim -/

private def finiteAliceGame : Game TwoClaimState Bool Bool where
  inv := fun st => st = initBook ∨ st = (stepClaim initBook true).getD initBook ∨
    st = (stepClaim initBook false).getD initBook ∨
    st = (runOrder initBook [true, false]).getD initBook
  goal := fun st => !st.aActive
  observe := fun st => st.aActive
  choose := id
  rank := fun st => if st.aActive then 1 else 0
  env := fun s t => t = s ∨ (s.bActive = true ∧ stepClaim s true = some t)
  ready := fun st a => st.aActive = true ∧ a = true
  result := fun t _ u fee =>
    (if t.aActive then stepClaim t false = some u else u = t) ∧ fee = 1
  cap := 1

private def stBExpected : TwoClaimState :=
  { initBook with bActive := false, bCap := 203, totalPosPnl := 3, realizedPool := 2 }

private def stBAExpected : TwoClaimState :=
  { stBExpected with aActive := false, aCap := 101, totalPosPnl := 0, realizedPool := 0 }

/-- Concrete `PlayAtt` witness on `finiteAliceGame`: Bob claims first (`env`), then Alice's
    prepared claim lands as final sweep in 1 owner attempt (`att = 1`, `cost = 1`). -/
theorem resolved_exitGame_bob_before_alice_witness :
    ∃ stB stBA,
      stepClaim initBook true = some stB ∧
      stepClaim stB false = some stBA ∧
      PlayAtt finiteAliceGame initBook 1 1 stBA 1 ∧
      stBA.aCap = 101 ∧ stBA.totalPosPnl = 0 ∧ stBA.realizedPool = 0 := by
  have hB : stepClaim initBook true = some stBExpected := by decide +kernel
  have hBA : stepClaim stBExpected false = some stBAExpected := by decide +kernel
  refine ⟨stBExpected, stBAExpected, hB, hBA, ?_, rfl, rfl, rfl⟩
  have hLive : ¬ finiteAliceGame.goal initBook := by
    dsimp only [finiteAliceGame]
    decide
  have hStop : finiteAliceGame.goal stBAExpected := by
    dsimp only [finiteAliceGame]
    decide
  have hStep : finiteAliceGame.result stBExpected (finiteAliceGame.choose (finiteAliceGame.observe initBook))
      stBAExpected 1 := by
    dsimp only [finiteAliceGame, stBExpected]
    exact ⟨hBA, rfl⟩
  exact .turn hLive ⟨rfl, rfl⟩ (Or.inr ⟨rfl, hB⟩) hStep (.stop stBAExpected 0 hStop)

/-! ## 3. Negative-Control Mutation: Discharged Obligation Re-Entry -/

/-- Synthetic mutated state allowing a discharged obligation to re-enter the active book while
    preserving total principal (`principalSum = openA + openB + paidSum = 8`). -/
structure MutatedState where
  openA : Nat
  openB : Nat
  paidSum : Nat
  reentered : Bool
  deriving DecidableEq

def mutInit : MutatedState :=
  { openA := 3, openB := 5, paidSum := 0, reentered := false }

def mutConserved (s : MutatedState) : Bool :=
  s.openA + s.openB + s.paidSum == 8

inductive MutAction where
  | clearA
  | clearB
  | reopenA
  deriving DecidableEq

def mutStep (s : MutatedState) : MutAction → Option MutatedState
  | .clearA =>
    if s.openA > 0 then
      some { s with openA := 0, paidSum := s.paidSum + s.openA }
    else none
  | .clearB =>
    if s.openB > 0 then
      some { s with openB := 0, paidSum := s.paidSum + s.openB }
    else none
  | .reopenA =>
    if s.openA == 0 && !s.reentered && s.paidSum ≥ 3 then
      some { s with openA := 3, paidSum := s.paidSum - 3, reentered := true }
    else none

private def mutRun (s : MutatedState) : List MutAction → Option MutatedState
  | [] => some s
  | a :: xs =>
    match mutStep s a with
    | some s' => mutRun s' xs
    | none => none

/-- Negative control witness 1: a 3-turn trace clears A, clears B, re-opens A, and clears A
    again while `mutConserved` stays `true` at every step (principal invariant alone misses re-entry!). -/
theorem negative_control_reentry_3turn_trace :
    (match mutStep mutInit .clearA with
     | some s1 =>
       mutConserved s1 &&
       match mutStep s1 .clearB with
       | some s2 =>
         mutConserved s2 &&
         match mutStep s2 .reopenA with
         | some s3 =>
           mutConserved s3 && (s3.openA == 3) &&
           match mutStep s3 .clearA with
           | some s4 => mutConserved s4 && (s4.openA == 0) && (s4.openB == 0)
           | none => false
         | none => false
       | none => false
     | none => false) = true := by
  decide +kernel

private def mutGame : Game MutatedState Bool Bool where
  inv := fun s => mutConserved s = true
  goal := fun s => s.openA = 0 ∧ s.openB = 0
  observe := fun s => s.openA > 0
  choose := id
  rank := fun s => (if s.openA > 0 then 1 else 0) + (if s.openB > 0 then 1 else 0)
  env := fun s t => t = s ∨ mutStep s .reopenA = some t
  ready := fun s a => s.openA > 0 ∧ a = true
  result := fun t _ u fee => mutStep t .clearA = some u ∧ fee = 1
  cap := 1

/-- Negative control witness 2: obligation re-entry breaks `ExitGame.Contract` (a discharged
    goal does NOT remain sticky under `env`). -/
theorem negative_control_reentry_violates_contract : ¬ Contract mutGame := by
  intro hC
  have hS2 : mutGame.inv { openA := 0, openB := 0, paidSum := 8, reentered := false } := by
    dsimp only [mutGame]
    decide
  have hG2 : mutGame.goal { openA := 0, openB := 0, paidSum := 8, reentered := false } := ⟨rfl, rfl⟩
  have hEnv : mutGame.env { openA := 0, openB := 0, paidSum := 8, reentered := false }
      { openA := 3, openB := 0, paidSum := 5, reentered := true } := Or.inr rfl
  have hBad := hC.sticky _ _ hS2 hG2 hEnv
  exact absurd hBad.1 (by decide)

end Percolator.Verify.AbstractResolvedExitCases

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolvedExitCases."
