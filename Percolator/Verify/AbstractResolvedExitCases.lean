import Percolator.Verify.AbstractResolvedExitFixtureInv

/-!
Concrete two-claimant Op 17 `ClaimResolved` witnesses (`decide +kernel`), real `resolvedGame`
two-claimant regression on `rgInitState`, and negative-control re-entry mutation (Issue #193).

Covers:
1. A→B and B→A order commutation on an uneven pro-rata ratio (`5 / 8`, `posPnl = 3` and `5`).
2. Real `resolvedGame` + `ResolvedInv` regression (`rgInitState`): rival-first Op 17 `Core.dispatch`
   (`200 → 203`), Alice's bounded exit (`100 → 101`, `att ≤ 1`), and same-claim stale `Core.dispatch`
   refusal embedded via `concreteDispatchOutcome_implies_resolvedResult`.
3. Deliberately failing negative-control model: discharged obligation re-entry breaks `Contract`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractResolvedExitCases

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition AbstractWindDownComplete AbstractWindDownAndLiveness TypedOutageExit
open AbstractWindDownBookBase AbstractExitGame AbstractResolvedExitStep AbstractResolvedExitGame
open AbstractResolvedExitFixture AbstractResolvedExitFixtureInv

/-! ## 1. Concrete Two-Claimant Pro-Rata & Sweep Model (`decide +kernel`) -/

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
  { aActive := true, bActive := true, aCap := 100, bCap := 200, cCap := 777,
    totalPosPnl := 8, realizedPool := 5, resNum := 5, resDen := 8 }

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
          bActive := false, bCap := st.bCap + pay, totalPosPnl := st.totalPosPnl - 5,
          realizedPool := if final then 0 else st.realizedPool - pay }
  else
    if !st.aActive then none
    else
      let pay := calcPay 3 st.resNum st.resDen
      let final := st.totalPosPnl == 3
      some
        { st with
          aActive := false, aCap := st.aCap + pay, totalPosPnl := st.totalPosPnl - 3,
          realizedPool := if final then 0 else st.realizedPool - pay }

def runOrder (st : TwoClaimState) : List Bool → Option TwoClaimState
  | [] => some st
  | x :: xs =>
    match stepClaim st x with
    | some st' => runOrder st' xs
    | none => none

/-- Concrete A→B witness: Alice `+1`, Bob final `+3`, Carol (`777`) untouched, stale refused. -/
theorem resolved_order_AB_witness :
    (match runOrder initBook [false, true] with
     | some st =>
       !st.aActive && !st.bActive && st.aCap == 101 && st.bCap == 203 && st.cCap == 777 &&
       st.totalPosPnl == 0 && st.realizedPool == 0 && (stepClaim st false).isNone
     | none => false) = true := by
  decide +kernel

/-- Concrete B→A witness: Bob `+3`, Alice final `+1`, Carol (`777`) untouched, stale refused. -/
theorem resolved_order_BA_witness :
    (match runOrder initBook [true, false] with
     | some st =>
       !st.aActive && !st.bActive && st.aCap == 101 && st.bCap == 203 && st.cCap == 777 &&
       st.totalPosPnl == 0 && st.realizedPool == 0 && (stepClaim st false).isNone
     | none => false) = true := by
  decide +kernel

/-- Both orders yield identical terminal ledger state and refuse stale re-claims. -/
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

/-! ## 2. Real `resolvedGame` + `ResolvedInv` Two-Claimant Regression -/

private theorem rg_alice_entitlement : rgAliceJ.hdr.capital.toNat + rgAliceJ.pay rgM0 = 101 := by
  have hCap : rgAliceJ.hdr.capital.toNat = 100 := by
    change (pflOf rgAliceAcct).capital.toNat = 100
    rw [rg_alice_facts.2.2.2.2.1]
    decide
  have hPnl : rgAliceJ.leg.posPnl.toNat = 3 := by
    change (legOf rgAliceAcct 0).posPnl.toNat = 3
    rw [rg_alice_facts.2.2.2.2.2.2.2.2.2.2.2.1]
    decide
  have hNum : rgM0.resolvedNum.toNat = 5 := by decide +kernel
  have hDen : rgM0.resolvedDen.toNat = 8 := by decide +kernel
  simp only [Jb.pay, hCap, hPnl, hNum, hDen]

private theorem rg_bob_entitlement : rgBobJ.hdr.capital.toNat + rgBobJ.pay rgM0 = 203 := by
  have hCap : rgBobJ.hdr.capital.toNat = 200 := by
    change (pflOf rgBobAcct).capital.toNat = 200
    rw [rg_bob_facts.2.2.2.2.1]
    decide
  have hPnl : rgBobJ.leg.posPnl.toNat = 5 := by
    change (legOf rgBobAcct 0).posPnl.toNat = 5
    rw [rg_bob_facts.2.2.2.2.2.2.2.2.2.2.2.1]
    decide
  have hNum : rgM0.resolvedNum.toNat = 5 := by decide +kernel
  have hDen : rgM0.resolvedDen.toNat = 8 := by decide +kernel
  simp only [Jb.pay, hCap, hPnl, hNum, hDen]

/-- Real `resolvedGame` witness: bounded sovereign exit from `rgInitState` (`att ≤ 1`,
    `cost ≤ 1`, `101 ≤ aliceCredited z`). -/
theorem rg_real_resolvedGame_bounded_exit :
    ∃ z cost att, PlayAtt (resolvedGame rgW rgMktKey rgM0 rgAliceJ 1) rgInitState 1 att z cost ∧
      att ≤ 1 ∧ z.alicePaid = true ∧ cost ≤ 1 ∧ 101 ≤ aliceCredited z := by
  obtain ⟨z, cost, att, hPlay, hAtt, hz, hCost, hVal⟩ :=
    alice_resolved_exit_bounded rgW rgMktKey rgM0 rgAliceJ 1 rgInitState rg_resolvedInv
  rw [rg_alice_entitlement] at hVal
  exact ⟨z, cost, att, hPlay, hAtt, hz, hCost, hVal⟩

/-- Real `resolvedGame` rival-first contention witness:
    1. Bob executes a real `Core.dispatch` Op 17 step via `ResolvedEnvStep` and receives `+3` (`203`).
    2. Alice's pre-observed command executes via `GameStep` against Bob's post-state `t`,
       completing `Play` with `z.alicePaid = true`, `fee + rest ≤ 1`, and `101 ≤ aliceCredited z`.
    3. Replaying Alice's same Op 17 packet on `z.c` is rejected by `Core.dispatch` and any `.err`
       replay outcome embeds into `ResolvedResult`. -/
theorem rg_real_resolvedGame_bob_first_and_stale_refused :
    ∃ t fb u fee z rest,
      (resolvedGame rgW rgMktKey rgM0 rgAliceJ 1).env rgInitState t ∧
      t.alicePaid = false ∧ t.c.accts rgBobKey = some fb ∧ (pflOf fb).capital.toNat = 203 ∧
      GameStep (resolvedGame rgW rgMktKey rgM0 rgAliceJ 1) t (chooseAlice (observeAlice rgInitState)) u fee ∧
      Play (resolvedGame rgW rgMktKey rgM0 rgAliceJ 1) u 0 z rest ∧
      z.alicePaid = true ∧ fee + rest ≤ 1 ∧ 101 ≤ aliceCredited z ∧
      (∀ svmPost, Core.dispatch ACC_MEM_LO
        (serializeTx z.c (op17Metas rgW.dexKey rgMktKey rgAliceKey) [] op17Ix rgW.progId) ≠ .ok () svmPost) ∧
      (∀ err svmPost, Core.dispatch ACC_MEM_LO
        (serializeTx z.c (op17Metas rgW.dexKey rgMktKey rgAliceKey) [] op17Ix rgW.progId) = .err err svmPost →
        ResolvedResult rgW rgMktKey rgM0 rgAliceJ 1 z (.claim rgW.dexKey rgMktKey rgAliceKey op17Ix) z 1) := by
  have hBobMem : rgBobJ ∈ rgInitState.unpaid := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  obtain ⟨rest0, c1, d1, m1, fb, tSvm, hPerm, hw⟩ :=
    resolved_claim_step_of_mem rg_genesisBookInv rg_cdb rg_lookup_dex rg_resolvedInv.hm rg_resolvedInv.res
      rg_resolvedInv.nodup rg_resolvedInv.ok rg_resolvedInv.sumPnl hBobMem
  have hBobCap : (pflOf fb).capital.toNat = 203 := by
    rw [hw.capNat, show mktOf rgInitState.m = rgM0 from rfl]
    exact rg_bob_entitlement
  have hNeKeys : rgBobJ.key ≠ rgAliceJ.key := by
    change rgBobKey ≠ rgAliceKey
    decide
  let t : ResolvedState rgW rgMktKey rgM0 rgAliceJ := ⟨c1, d1, m1, rest0, false⟩
  have htPaid : t.alicePaid = (rgInitState.alicePaid || decide (rgBobJ.key = rgAliceJ.key)) := by
    simp [rgInitState, t, hNeKeys]
  have hStepEnv : ResolvedEnvStep rgW rgMktKey rgM0 rgAliceJ rgInitState t :=
    ⟨rgBobJ, hBobMem, fb, tSvm, hPerm, hw, htPaid⟩
  have hEnv : (resolvedGame rgW rgMktKey rgM0 rgAliceJ 1).env rgInitState t :=
    envStar_single hStepEnv
  obtain ⟨u, fee, z, rest, hGameStep, hTail, hPlay, hzPaid, hCost, hVal⟩ :=
    alice_after_rival_resolved_exit rgW rgMktKey rgM0 rgAliceJ 1 rgInitState t rg_resolvedInv rfl hEnv
  have hInvZ : ResolvedInv rgW rgMktKey rgM0 rgAliceJ z :=
    play_preserves_inv _ (resolvedContract rgW rgMktKey rgM0 rgAliceJ 1) hPlay rg_resolvedInv
  rw [rg_alice_entitlement] at hVal
  refine ⟨t, fb, u, fee, z, rest, hEnv, rfl, hw.hf, hBobCap, hGameStep, hTail, hzPaid, hCost, hVal,
    stale_rejects_of_paid hInvZ hzPaid, fun err svmPost hErr => ?_⟩
  exact concreteDispatchOutcome_implies_resolvedResult hInvZ (.dispatchErr hErr (Nat.le_refl 1))

/-! ## 3. Negative-Control Mutation: Discharged Obligation Re-Entry -/

structure MutatedState where
  openA : Nat
  openB : Nat
  paidSum : Nat
  reentered : Bool
  deriving DecidableEq

def mutInit : MutatedState := { openA := 3, openB := 5, paidSum := 0, reentered := false }
def mutConserved (s : MutatedState) : Bool := s.openA + s.openB + s.paidSum == 8

inductive MutAction where | clearA | clearB | reopenA deriving DecidableEq

def mutStep (s : MutatedState) : MutAction → Option MutatedState
  | .clearA => if s.openA > 0 then some { s with openA := 0, paidSum := s.paidSum + s.openA } else none
  | .clearB => if s.openB > 0 then some { s with openB := 0, paidSum := s.paidSum + s.openB } else none
  | .reopenA => if s.openA == 0 && !s.reentered && s.paidSum ≥ 3 then
      some { s with openA := 3, paidSum := s.paidSum - 3, reentered := true } else none

theorem negative_control_reentry_3turn_trace :
    (match mutStep mutInit .clearA with
     | some s1 => mutConserved s1 && match mutStep s1 .clearB with
       | some s2 => mutConserved s2 && match mutStep s2 .reopenA with
         | some s3 => mutConserved s3 && (s3.openA == 3) && match mutStep s3 .clearA with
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

theorem negative_control_reentry_violates_contract : ¬ Contract mutGame := by
  intro hC
  have hS2 : mutGame.inv { openA := 0, openB := 0, paidSum := 8, reentered := false } := by
    dsimp only [mutGame]
    decide
  have hG2 : mutGame.goal { openA := 0, openB := 0, paidSum := 8, reentered := false } := ⟨rfl, rfl⟩
  have hEnv : mutGame.env { openA := 0, openB := 0, paidSum := 8, reentered := false }
      { openA := 3, openB := 0, paidSum := 5, reentered := true } := Or.inr rfl
  exact absurd (hC.sticky _ _ hS2 hG2 hEnv).1 (by decide)

end Percolator.Verify.AbstractResolvedExitCases

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolvedExitCases."
