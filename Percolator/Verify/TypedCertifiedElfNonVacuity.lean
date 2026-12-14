import Percolator.Verify.TypedCertifiedElfBridge

/-!
Non-vacuity witness for `TypedCertifiedElfBridge` on helper-calling programs (`depth ≥ 1`).

Proves that `serializeTxWithCpiSp` at `initSp = STACK_MEM_LO + 4096` is jointly satisfiable with
`InputRep` and `RuntimeAdmissibility` on a concrete helper-calling IR program (`depth = 1`),
while `serializeTxWithCpi` (whose `stackSp = STACK_MEM_HI`) is provably unsatisfiable.
-/
set_option autoImplicit false

namespace Percolator.Verify.TypedCertifiedElfNonVacuity

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramBlockRefinement
open LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.CertifiedAdmissibility
open Percolator.Verify.TypedCertifiedElfBridge

/-- Helper function returning constant `0`. -/
def helperFunc : Func where
  name := "helper"
  labelPrefix := "helper"
  isEntry := false
  params := #[]
  blocks := #[{ id := 0, params := #[], stmts := #[.constImm 1 0], term := .ret 1 }]
  stackAllocBytes := 0
  nextVReg := 2

/-- Entrypoint calling `helper` (`depth = 1`) and returning its result. -/
def entryFunc : Func where
  name := "entrypoint"
  isEntry := true
  params := #[0]
  blocks := #[{ id := 0, params := #[], stmts := #[.call (some 1) "helper" #[]], term := .ret 1 }]
  stackAllocBytes := 0
  nextVReg := 2

/-- Concrete multi-function IR program with a helper call (`depth = 1`). -/
def helperCallProg : Program where
  entry := entryFunc
  helpers := #[helperFunc]
  rodata := ByteArray.empty

def entryCert : FuncCert :=
  { CertifiedEndToEnd.constantResult.entryCert with
    func := entryFunc
    alloc := { CertifiedEndToEnd.constantResult.entryCert.alloc with
      orderedBlocks := entryFunc.blocks } }

def helperCert : FuncCert :=
  { CertifiedEndToEnd.constantResult.entryCert with
    func := helperFunc
    alloc := { CertifiedEndToEnd.constantResult.entryCert.alloc with
      orderedBlocks := helperFunc.blocks } }

/-- Minimal empty chain and admissible initial stack pointer `STACK_MEM_LO + 4096`. -/
def sampleChain : Chain := { accts := fun _ => none }

def sampleInitSp : UInt64 := STACK_MEM_LO + 4096

def sampleStateSp : SvmState :=
  serializeTxWithCpiSp sampleChain [] [] ByteArray.empty Pubkey.zero defaultCpiHandler sampleInitSp

def sampleStateHi : SvmState :=
  serializeTxWithCpi sampleChain [] [] ByteArray.empty Pubkey.zero defaultCpiHandler

def sampleInput : Input :=
  Input.ofSvmState ACC_MEM_LO sampleStateSp sampleInitSp 0 (fun _ => False)

/-- Characterization of every reachable location of `helperCallProg`. -/
def HelperReachInv (x : Input) (f : Func) (fc : FuncCert) (d : Nat)
    (saved : List (UInt64 × Nat × Nat)) (loc : Location) (ir : IRState) : Prop :=
  (f = entryFunc ∧ fc = entryCert ∧ d = 0 ∧ saved = [] ∧ ir.stackPtr = x.initStackSp ∧
    (loc = .block 0 ∨ loc = .stmts [.call (some 1) "helper" #[]] ∨ loc = .stmts [])) ∨
  (f = helperFunc ∧ fc = helperCert ∧ d = 1 ∧
    saved = [(x.initStackSp, fcBase entryCert, fcTotal entryCert)] ∧
    ir.stackPtr = x.initStackSp + 4096 ∧
    (loc = .block 0 ∨ loc = .stmts [.constImm 1 0] ∨ loc = .stmts []))

private theorem helperCall_reach_inv {x f fc d saved loc ir env}
    (h : Reach helperCallProg entryCert [helperCert] x f fc d saved loc ir env) :
    HelperReachInv x f fc d saved loc ir := by
  induction h with
  | entry => exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  | body _ hb ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩ | ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩
    · rcases hloc with h0 | h1 | h2
      · cases h0
        change some entryFunc.blocks[0] = _ at hb
        cases hb
        exact Or.inl ⟨rfl, rfl, rfl, rfl, hsp, Or.inr (Or.inl rfl)⟩
      · cases h1
      · cases h2
    · rcases hloc with h0 | h1 | h2
      · cases h0
        change some helperFunc.blocks[0] = _ at hb
        cases hb
        exact Or.inr ⟨rfl, rfl, rfl, rfl, hsp, Or.inr (Or.inl rfl)⟩
      · cases h1
      · cases h2
  | plain _ he ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩ | ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩
    · rcases hloc with h0 | h1 | h2
      · cases h0
      · cases h1
        cases he
      · cases h2
    · rcases hloc with h0 | h1 | h2
      · cases h0
      · cases h1
        cases he
        exact Or.inr ⟨rfl, rfl, rfl, rfl, hsp, Or.inr (Or.inr rfl)⟩
      · cases h2
  | syscall _ _ ih =>
    rcases ih with ⟨_, _, _, _, _, hloc⟩ | ⟨_, _, _, _, _, hloc⟩
    all_goals rcases hloc with h0 | h1 | h2
    all_goals try cases h0
    all_goals try cases h1
    all_goals cases h2
  | callee _ hf _ hcm _ ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩ | ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩
    · rcases hloc with h0 | h1 | h2
      · cases h0
      · cases h1
        simp only [helperCallProg, findHelper?, helperFunc, List.find?_cons, beq_self_eq_true,
          Option.some.injEq] at hf
        subst hf
        have hce := List.mem_singleton.mp hcm
        subst hce
        exact Or.inr ⟨rfl, rfl, rfl, by rw [hsp], by
          rw [hsp]
          rfl, Or.inl rfl⟩
      · cases h2
    · rcases hloc with h0 | h1 | h2
      · cases h0
      · cases h1
      · cases h2
  | resume _ _ _ _ ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩ | ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩
    · rcases hloc with h0 | h1 | h2
      · cases h0
      · cases h1
        exact Or.inl ⟨rfl, rfl, rfl, rfl, hsp, Or.inr (Or.inr rfl)⟩
      · cases h2
    · rcases hloc with h0 | h1 | h2
      · cases h0
      · cases h1
      · cases h2
  | jump _ hb _ hj _ _ ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, _, hloc⟩ | ⟨rfl, rfl, rfl, rfl, _, hloc⟩
    · rcases hloc with h0 | h1 | h2
      · cases h0
        change some entryFunc.blocks[0] = _ at hb
        cases hb
        cases hj
      · cases h1
      · cases h2
    · rcases hloc with h0 | h1 | h2
      · cases h0
        change some helperFunc.blocks[0] = _ at hb
        cases hb
        cases hj
      · cases h1
      · cases h2

/-- Concrete witness that `helperCallProg` genuinely reaches helper call depth `d = 1`. -/
theorem helperCall_reaches_depth_one (x : Input) :
    ∃ loc ir env,
      Reach helperCallProg entryCert [helperCert] x helperFunc helperCert 1
        [(x.initStackSp, fcBase entryCert, fcTotal entryCert)] loc ir env := by
  have hBody : Reach helperCallProg entryCert [helperCert] x entryFunc entryCert 0 []
      (.stmts [.call (some 1) "helper" #[]])
      (initFuncIRState entryFunc [x.ptr] x.initMem x.initStackSp x.rodataBase ByteArray.empty)
      x.hostState :=
    Reach.body (b := entryFunc.blocks[0]) Reach.entry rfl
  exact ⟨.block 0, _, x.hostState,
    Reach.callee hBody (by simp [helperCallProg, findHelper?, helperFunc]) rfl
      (List.mem_singleton.mpr rfl) rfl⟩

/-- Non-vacuity theorem: for the helper-calling program (`depth = 1`), `InputRep x s0` and
`RuntimeAdmissibility` are jointly satisfiable on `serializeTxWithCpiSp` (`initSp = STACK_MEM_LO + 4096`). -/
theorem helperCall_serializeTxWithCpiSp_satisfiable :
    InputRep sampleInput sampleStateSp ∧
      RuntimeAdmissibility helperCallProg entryCert [helperCert] sampleInput := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
  constructor
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro _ _ hp
    exact hp
  · intro i hi
    change i < 0 at hi
    omega
  · intro f fc d saved loc ir env hr
    rcases helperCall_reach_inv hr with
      ⟨rfl, rfl, rfl, rfl, hsp, _⟩ | ⟨rfl, rfl, rfl, rfl, hsp, _⟩
    · refine ⟨by simpa using hsp, by decide, by decide, ?_, ?_,
        fun a ha => False.elim (empty_spill ir.stackPtr a ha), fun _ hf => nomatch hf⟩
      · rw [hsp]
        decide
      · rw [hsp]
        decide
    · refine ⟨by simpa using hsp, by decide, by decide, ?_, ?_,
        fun a ha => False.elim (empty_spill ir.stackPtr a ha),
        fun _ _ a ha => False.elim (empty_spill ir.stackPtr a ha)⟩
      · rw [hsp]
        decide
      · rw [hsp]
        decide
  · intro f fc d saved stmt ss ir env hr
    rcases helperCall_reach_inv hr with ⟨_, _, _, _, _, hloc⟩ | ⟨_, _, _, _, _, hloc⟩
    all_goals rcases hloc with h0 | h1 | h2
    all_goals try cases h0
    all_goals try cases h2
    all_goals cases h1
    all_goals trivial
  · intro f fc d saved dst sym args ss ir env hr
    rcases helperCall_reach_inv hr with ⟨_, _, _, _, _, hloc⟩ | ⟨_, _, _, _, _, hloc⟩
    all_goals rcases hloc with h0 | h1 | h2
    all_goals try cases h0
    all_goals try cases h1
    all_goals cases h2

/-- Regression witness: `serializeTxWithCpi` (whose `stackSp = STACK_MEM_HI`) is provably
unsatisfiable with `RuntimeAdmissibility` on any helper-calling program (`depth ≥ 1`). -/
theorem helperCall_serializeTxWithCpi_unsatisfiable (x : Input)
    (hRep : InputRep x sampleStateHi) :
    ¬ RuntimeAdmissibility helperCallProg entryCert [helperCert] x := by
  intro hAdm
  obtain ⟨loc, ir, env, hr⟩ := helperCall_reaches_depth_one x
  have hf := hAdm.frame helperFunc helperCert 1
    [(x.initStackSp, fcBase entryCert, fcTotal entryCert)] loc ir env hr
  have hSp : x.initStackSp = STACK_MEM_HI := hRep.2.1
  have hHi := hf.2.2.2.2.1
  rw [hf.1, hSp] at hHi
  exact absurd hHi (by decide)

end Percolator.Verify.TypedCertifiedElfNonVacuity

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedElfNonVacuity."
