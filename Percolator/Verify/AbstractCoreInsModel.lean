import Percolator.Verify.AbstractBufferNavAndBounty

/-!
Pure insurance and buffer effect algebra for the compiled Core settlement bridges.
-/
namespace Percolator.Verify.AbstractCoreInsBufLink

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator InsuranceModule
open Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedInsCoreLiveOpsLaw Percolator.Verify.AbstractBufferNavAndBounty
open Percolator.Verify.TypedChainComposition (LiveOp mktOf HandlerPres TypedWorld)

private theorem acctIns_eq (a : ChainAcct) : acctMktInsurance a = (mktOf a).insurance := rfl
private theorem acctFront_eq (a : ChainAcct) :
    acctMktInsFronted a = (mktOf a).insFronted := rfl
private theorem acctStatus_eq (a : ChainAcct) : acctMktStatus a = (mktOf a).status := rfl
private theorem acctBps_eq (a : ChainAcct) :
    acctMktMaxFrontBps a = (mktOf a).maxFrontBps := rfl
private theorem acctBuf_eq (a : ChainAcct) : acctMktBuffer a = (mktOf a).buffer := rfl

/-- Buffer-status monotonicity composes (keep/flip chains). -/
private theorem bufStatusMono_trans {m1 m2 m3 : ChainAcct}
    (h1 : BufStatusMono m1 m2) (h2 : BufStatusMono m2 m3) : BufStatusMono m1 m3 := by
  rcases h1 with e1 | ⟨a1, w1⟩
  · rcases h2 with e2 | ⟨a2, w2⟩
    · exact Or.inl (e2.trans e1)
    · exact Or.inr ⟨e1.symm.trans a2, w2⟩
  · rcases h2 with e2 | ⟨a2, -⟩
    · exact Or.inr ⟨a1, e2.trans w1⟩
    · exact absurd (w1.symm.trans a2) (by decide)

/-- Buffer charges compose by adding the charges. -/
theorem bufChargeShape_trans {m1 m2 m3 : ChainAcct}
    (h1 : BufChargeShape m1 m2) (h2 : BufChargeShape m2 m3) : BufChargeShape m1 m3 := by
  obtain ⟨c1, hB1, hS1, hBps1⟩ := h1
  obtain ⟨c2, hB2, hS2, hBps2⟩ := h2
  exact ⟨c1 + c2, by omega, bufStatusMono_trans hS1 hS2, hBps2.trans hBps1⟩

/-- A buffer/status/bps-preserving transition is a zero charge. -/
theorem bufChargeShape_of_eq {m1 m2 : ChainAcct}
    (hB : (acctMktBuffer m2).toNat = (acctMktBuffer m1).toNat)
    (hS : acctMktStatus m2 = acctMktStatus m1)
    (hBps : acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1) : BufChargeShape m1 m2 :=
  ⟨0, by omega, Or.inl hS, hBps⟩

/-- A compositional projection of the actual settlement stages. -/
def SettleEffect (M N : Market) : Prop :=
  (∃ R A : Nat,
    N.insurance.toNat + A = M.insurance.toNat + R ∧
    N.insFronted.toNat + R = M.insFronted.toNat + A ∧
    (N.status = M.status ∨ (M.status = STATUS_ACTIVE ∧ N.status = STATUS_WINDDOWN)) ∧
    N.maxFrontBps = M.maxFrontBps ∧ (M.status = STATUS_RESOLVED → A = 0) ∧
    (A = 0 ∨ N.insFronted.toNat * BPS_DEN.toNat ≤
      (N.insurance.toNat + N.insFronted.toNat) * M.maxFrontBps.toNat)) ∧
    N.buffer.toNat ≤ M.buffer.toNat

theorem effect_keep {M N : Market}
    (hI : N.insurance = M.insurance) (hF : N.insFronted = M.insFronted)
    (hS : N.status = M.status) (hB : N.buffer = M.buffer) (hC : N.maxFrontBps = M.maxFrontBps) :
    SettleEffect M N := by
  exact ⟨⟨0, 0, by simp [hI], by simp [hF], Or.inl hS, hC, fun _ => rfl, Or.inl rfl⟩,
    by rw [hB]
       exact Nat.le_refl _⟩

theorem effect_flip (M : Market) (ha : M.status = STATUS_ACTIVE) :
    SettleEffect M { M with status := STATUS_WINDDOWN } := by
  exact ⟨⟨0, 0, by simp, by simp, Or.inr ⟨ha, rfl⟩, rfl, fun _ => rfl, Or.inl rfl⟩,
    Nat.le_refl _⟩

theorem effect_trans {M1 M2 M3 : Market}
    (h1 : SettleEffect M1 M2) (h2 : SettleEffect M2 M3) : SettleEffect M1 M3 := by
  obtain ⟨R1, A1, hI1, hF1, hSt1, hBps1, hRes1, hCap1⟩ := h1.1
  obtain ⟨R2, A2, hI2, hF2, hSt2, hBps2, hRes2, hCap2⟩ := h2.1
  refine ⟨?_, Nat.le_trans h2.2 h1.2⟩
  refine ⟨R1 + R2, A1 + A2, by omega, by omega, ?_, hBps2.trans hBps1, ?_, ?_⟩
  · rcases hSt1 with e1 | ⟨a1, w1⟩
    · rcases hSt2 with e2 | ⟨a2, w2⟩
      · exact Or.inl (e2.trans e1)
      · exact Or.inr ⟨e1.symm.trans a2, w2⟩
    · rcases hSt2 with e2 | ⟨a2, -⟩
      · exact Or.inr ⟨a1, e2.trans w1⟩
      · exact absurd (w1.symm.trans a2) (by decide)
  · intro hs1res
    have ha1 : A1 = 0 := hRes1 hs1res
    rcases hSt1 with e1 | ⟨a1, -⟩
    · have ha2 : A2 = 0 := hRes2 (e1.trans hs1res)
      omega
    · exact absurd (a1.symm.trans hs1res) (by decide)
  · rcases hCap2 with ha2 | hcap2
    · subst ha2
      rcases hCap1 with ha1 | hcap1
      · exact Or.inl (by omega)
      · refine Or.inr ?_
        have hle := Nat.mul_le_mul (show M3.insFronted.toNat ≤ M2.insFronted.toNat by omega)
          (Nat.le_refl BPS_DEN.toNat)
        rw [show M3.insurance.toNat + M3.insFronted.toNat = M2.insurance.toNat + M2.insFronted.toNat
          by omega]
        omega
    · refine Or.inr ?_
      rw [congrArg UInt16.toNat hBps1] at hcap2
      exact hcap2

theorem effect_shapes {M N : Market} {m1 m2 : ChainAcct}
    (h : SettleEffect M N) (hm1 : mktOf m1 = M) (hm2 : mktOf m2 = N) :
    InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 := by
  obtain ⟨hIns, hB⟩ := h
  have hi : InsSettleShape m1 m2 := by
    simpa only [InsSettleShape, acctIns_eq, acctFront_eq, acctStatus_eq, acctBps_eq, hm1, hm2] using hIns
  obtain ⟨R, A, hI, hF, hS, hC, -⟩ := hIns
  refine ⟨hi, M.buffer.toNat - N.buffer.toNat, ?_, ?_, ?_⟩
  · rw [acctBuf_eq, acctBuf_eq, hm1, hm2]
    omega
  · simpa only [BufStatusMono, acctStatus_eq, hm1, hm2] using hS
  · simpa only [acctBps_eq, hm1, hm2] using hC

end Percolator.Verify.AbstractCoreInsBufLink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreInsBufLink."
