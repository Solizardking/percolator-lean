import Percolator.Verify.TypedInsResolvedExitWitnessDepMarshal
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.Hygiene

/-!
# Stage-2 Core Callee Setup (`s2Core_validInput`, `s2Core_xfer`, Issue #163)

Constructive input validity and SPL `TransferChecked` preconditions for `s2CoreCs`,
mirroring `TypedAuthenticPoolWitnessCore`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessDepCore

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.WitnessAuto
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessDepPre
open Percolator.Verify.TypedInsResolvedExitWitnessDepMarshal
open ConstructiveAuto TxForward SymExec MathSpecs FrameAuto

def s2cA (k : Nat) : AccountView := accPtr ACC_MEM_LO s2cSpecs k
def s2cIx : Ptr := afterAccsPtr ACC_MEM_LO s2cSpecs + 8

private instance (a l x : Ptr) : Decidable (inSpan a l x) := inferInstanceAs (Decidable (_ ∧ _))
private instance (a l : Ptr) : Decidable (SpanValid a l) := inferInstanceAs (Decidable (_ ∧ _))

theorem s2Core_validInput : ValidSerializedInput s2CoreCs ACC_MEM_LO s2cSpecs 9 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_, by decide +kernel⟩
  intro k hk
  have hL : s2cSpecs.length = 7 := rfl
  have hk7 : k < 7 := hL ▸ hk
  match k, hk7 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
    refine ⟨by decide +revert +kernel, by decide +revert +kernel, by decide +revert +kernel,
      by decide +revert +kernel, by decide +revert +kernel, by decide +revert +kernel,
      by decide +revert +kernel, by decide +revert +kernel, by decide +revert +kernel⟩

abbrev s2cIns : Ptr := dataPtr (s2cA 1) + Market.insuranceOff
abbrev s2cTot : Ptr := dataPtr (s2cA 0) + Dex.totalInsuranceOff
abbrev s2cVlt : Ptr := dataPtr (s2cA 0) + Dex.vaultBalanceOff
abbrev s2cSrc : Ptr := dataPtr (s2cA 3) + 64
abbrev s2cDst : Ptr := dataPtr (s2cA 5) + 64

def s2CoreWr : List Ptr := [s2cSrc, s2cDst, s2cIns, s2cTot, s2cVlt]
def s2CoreWrite (x : Ptr) : Prop := ∃ q ∈ s2CoreWr, inSpan q 8 x
def s2CoreOff (p l : Ptr) : Bool :=
  s2CoreWr.all fun q => decide (q.toNat + (8 : Ptr).toNat ≤ p.toNat ∨ p.toNat + l.toNat ≤ q.toNat)

theorem s2Core_av {p l : Ptr} (h : s2CoreOff p l = true) (x : Ptr) :
    inSpan p l x → ¬ s2CoreWrite x :=
  fun hx ⟨q, hq, h'⟩ =>
    not_inSpan_of_spansDisjoint (of_decide_eq_true (p := _ ∨ _) (List.all_eq_true.mp h q hq)) hx h'

def s2CoreDWr : List Ptr := [s2cIns, s2cTot, s2cVlt]
def s2CoreDWrite (x : Ptr) : Prop := ∃ q ∈ s2CoreDWr, inSpan q 8 x
def s2CoreDOff (p l : Ptr) : Bool :=
  s2CoreDWr.all fun q => decide (q.toNat + (8 : Ptr).toNat ≤ p.toNat ∨ p.toNat + l.toNat ≤ q.toNat)

theorem s2Core_dav {p l : Ptr} (h : s2CoreDOff p l = true) (x : Ptr) :
    inSpan p l x → ¬ s2CoreDWrite x :=
  fun hx ⟨q, hq, h'⟩ =>
    not_inSpan_of_spansDisjoint (of_decide_eq_true (p := _ ∨ _) (List.all_eq_true.mp h q hq)) hx h'

theorem s2Core_xfer :
    TransferInputs s2CoreCs (s2cA 6) (s2cA 3) (s2cA 4) (s2cA 5) (s2cA 2)
      (s2CoreCs.readU64 (s2cIx + 1)) (s2CoreCs.readU8 (dataPtr (s2cA 0) + Dex.decimalsOff)) := by
  refine ⟨rfl, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel,
    (by decide +kernel : _ = fMintKey).trans (by decide +kernel : _ = fMintKey).symm,
    (by decide +kernel : _ = fMintKey).trans (by decide +kernel : _ = fMintKey).symm,
    by decide +kernel, by decide +kernel,
    (by decide +kernel : _ = fOwnerB).trans (by decide +kernel : _ = fOwnerB).symm,
    by decide +kernel, by decide +kernel,
    fun x hx y hy hxy => ?_, Or.inl (by decide +kernel), Or.inl (by decide +kernel),
    by decide +kernel, by decide +kernel, ?_, by decide, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rcases hy with rfl | rfl | rfl | rfl
    all_goals first | rfl | exact absurd hxy (by decide)
  · intro _
    exact ⟨by decide +kernel, by decide +kernel⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals unfold CallerAccount
    all_goals decide +kernel

private theorem invoke_bl {s t : SvmState} {ix infos n seeds ns rc : UInt64}
    (run : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) :
    t.cpiBaselineMem = (if s.cpiBaselineMem.isSome then some t.mem else s.cpiBaselineMem) ∧
      t.cpiBaselineSlots = s.cpiBaselineSlots := by
  unfold sysInvokeSignedC at run
  dsimp only at run
  repeat first | split at run | contradiction
  all_goals cases run
  all_goals simp_all

theorem s2Core_xfer_bl {t : SvmState}
    (run : CPI.tokenTransferChecked (s2cA 6) (s2cA 3) (s2cA 4) (s2cA 5) (s2cA 2)
      (s2CoreCs.readU64 (s2cIx + 1)) (s2CoreCs.readU8 (dataPtr (s2cA 0) + Dex.decimalsOff))
      s2CoreCs = .ok () t) :
    t.cpiBaselineMem = some t.mem ∧ t.cpiBaselineSlots = s2CoreCs.cpiBaselineSlots := by
  have hDef : CPI.tokenTransferChecked (s2cA 6) (s2cA 3) (s2cA 4) (s2cA 5) (s2cA 2)
      (s2CoreCs.readU64 (s2cIx + 1)) (s2CoreCs.readU8 (dataPtr (s2cA 0) + Dex.decimalsOff))
      s2CoreCs =
      (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 (s2cA 3)
        storeU64 accs4 8 (s2cA 4)
        storeU64 accs4 16 (s2cA 5)
        storeU64 accs4 24 (s2cA 2)
        SplTokenSpecs.mirrorExecTransferChecked (s2cA 6) accs4 (s2CoreCs.readU64 (s2cIx + 1))
          (s2CoreCs.readU8 (dataPtr (s2cA 0) + Dex.decimalsOff)) 0) s2CoreCs := rfl
  rw [hDef] at run
  unfold SplTokenSpecs.mirrorExecTransferChecked at run
  svm_symexec +split run
  obtain ⟨hBase, hSlots⟩ := invoke_bl hcpi
  have mf {p a : Ptr} {w sg : UInt8} {s u : SvmState} (h : CPI.writeMeta p a w sg s = .ok () u) :
      u.cpiBaselineMem = s.cpiBaselineMem ∧ u.cpiBaselineSlots = s.cpiBaselineSlots := by
    cases h
    exact ⟨rfl, rfl⟩
  have inf {p a : Ptr} {s u : SvmState} (h : CPI.writeAccountInfo p a s = .ok () u) :
      u.cpiBaselineMem = s.cpiBaselineMem ∧ u.cpiBaselineSlots = s.cpiBaselineSlots := by
    cases h
    exact ⟨rfl, rfl⟩
  have ix {p pk mp nm dp dl : Ptr} {s u : SvmState}
      (h : CPI.writeInstruction p pk mp nm dp dl s = .ok () u) :
      u.cpiBaselineMem = s.cpiBaselineMem ∧ u.cpiBaselineSlots = s.cpiBaselineSlots := by
    cases h
    exact ⟨rfl, rfl⟩
  have m0 := mf hwriteMeta
  have m1 := mf hwriteMeta_1
  have m2 := mf hwriteMeta_2
  have m3 := mf hwriteMeta_3
  have i0 := inf hwriteAccountInfo
  have i1 := inf hwriteAccountInfo_1
  have i2 := inf hwriteAccountInfo_2
  have i3 := inf hwriteAccountInfo_3
  have i4 := ix hwriteInstruction
  have base : s₁₈.cpiBaselineMem = s2CoreCs.cpiBaselineMem := by
    rw [i4.1, i3.1, i2.1, i1.1, i0.1, m3.1, m2.1, m1.1, m0.1]
    simp only [hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  have slots : s₁₈.cpiBaselineSlots = s2CoreCs.cpiBaselineSlots := by
    rw [i4.2, i3.2, i2.2, i1.2, i0.2, m3.2, m2.2, m1.2, m0.2]
    simp only [hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  exact ⟨by simpa only [base, show s2CoreCs.cpiBaselineMem.isSome = true from rfl, ite_true] using hBase,
    hSlots.trans slots⟩

#print axioms s2Core_xfer

end Percolator.Verify.TypedInsResolvedExitWitnessDepCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessDepCore."
