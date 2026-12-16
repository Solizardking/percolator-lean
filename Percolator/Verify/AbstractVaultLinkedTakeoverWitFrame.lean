import Percolator.Verify.AbstractVaultLinkedTakeoverWitFwd
import Percolator.Verify.AbstractCpiWitnessFrame
import LeanSVM.Verify.Hygiene

/-!
Stack-only frames of the cut `PercolatorVault` Op 4 prefixes (Issue #176).

The handler prefix `takeoverPre` and the two CPI builders `liqStage` and `xferStage` write only below
`STACK_MEM_HI`. A kernel witness therefore never has to read account bytes through the closure memory of a
staged state: `hyb s base` answers every address at or above `STACK_MEM_HI` from `base`, and `hyb_eq` shows
it is `s` once the frame holds.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverWitFrame

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractVaultLinkedTakeoverWitCut

theorem w8 (s : SvmState) (p x : UInt64) (v : UInt8) (hp : p.toNat < STACK_MEM_HI.toNat)
    (hx : STACK_MEM_HI.toNat ≤ x.toNat) : (s.writeU8 p v).mem x = s.mem x :=
  mem_writeU8_ne s p x v fun h => by
    subst h
    omega

theorem w32 (s : SvmState) (p x : UInt64) (v : UInt32) (hp : p.toNat + 4 ≤ STACK_MEM_HI.toNat)
    (hx : STACK_MEM_HI.toNat ≤ x.toNat) : (s.writeU32 p v).mem x = s.mem x := by
  have hHI : STACK_MEM_HI.toNat = 12884901888 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  refine mem_writeU32_outside s p x v (by omega) ?_
  unfold inSpan
  omega

theorem w64 (s : SvmState) (p x v : UInt64) (hp : p.toNat + 8 ≤ STACK_MEM_HI.toNat)
    (hx : STACK_MEM_HI.toNat ≤ x.toNat) : (s.writeU64 p v).mem x = s.mem x := by
  have hHI : STACK_MEM_HI.toNat = 12884901888 := rfl
  exact mem_writeU64_outside_nat s p x v (by omega) (Or.inr (by omega))

/-- Side goals of a stack write: the hypothesis itself, or pointer arithmetic below the stack top. -/
macro "stk" : tactic => `(tactic| first
  | assumption
  | (simp only [UInt64.toNat_add, UInt64.reduceToNat]
     omega))

theorem liq_frame {perc : AccountView} {accs : Ptr} {qty : UInt64} {vk : Ptr} {bump : UInt8} {s t : SvmState}
    {q : Ptr × Ptr × Ptr} (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : liqStage perc accs qty vk bump 0 0 s = .ok q t) : MemStackOr s t (fun _ => False) := by
  unfold liqStage at run
  svm_symexec +split run using [writeMeta, writeAccountInfo, writeInstruction, writePvPdaSeeds]
  all_goals
    intro x hx
    have hx' : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (Or.inl h)
    have hHI : STACK_MEM_HI.toNat = 12884901888 := rfl
    subst_vars
    simp (disch := stk) only [w8, w32, w64, SymExec.withStackSp_mem]

theorem xfer_frame {perc : AccountView} {accs : Ptr} {op : UInt8} {amt : UInt64} {vk : Ptr} {bump : UInt8}
    {s t : SvmState} {q : Ptr × Ptr × Ptr} (room : 1209 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : xferStage perc accs op amt vk bump 0 0 s = .ok q t) :
    MemStackOr s t (fun _ => False) := by
  unfold xferStage at run
  svm_symexec +split run using [writeMeta, writeAccountInfo, writeInstruction, writePvPdaSeeds]
  all_goals
    intro x hx
    have hx' : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (Or.inl h)
    have hHI : STACK_MEM_HI.toNat = 12884901888 := rfl
    subst_vars
    simp (disch := stk) only [w8, w32, w64, SymExec.withStackSp_mem]

theorem pre_frame {input : Ptr} {s u : SvmState} {t : TArgs} (room : 256 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : takeoverPre input s = .ok t u) :
    MemStackOr s u (fun _ => False) := by
  unfold takeoverPre at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, pvPubkeyIsZero]
  obtain ⟨gap, g, gapRun, run⟩ := (bind_ok_iff ..).mp run
  have ⟨gapFrame, gapStack⟩ := takeover_spot_stack (by omega) hi gapRun
  svm_symexec +split run
  all_goals svm_frame_close

/-- `s` with every address at or above the stack top answered from `base`. -/
def hyb (s : SvmState) (base : Ptr → UInt8) : SvmState :=
  { s with mem := fun a => if a.toNat < STACK_MEM_HI.toNat then s.mem a else base a }

theorem hyb_eq {s : SvmState} {base : Ptr → UInt8}
    (h : ∀ x : Ptr, ¬ x.toNat < STACK_MEM_HI.toNat → s.mem x = base x) : hyb s base = s := by
  have hm : (fun a => if a.toNat < STACK_MEM_HI.toNat then s.mem a else base a) = s.mem := funext fun a => by
    split
    · rfl
    · exact (h a ‹_›).symm
  unfold hyb
  rw [hm]

theorem above_of {s t : SvmState} (h : MemStackOr s t (fun _ => False)) (x : Ptr)
    (hx : ¬ x.toNat < STACK_MEM_HI.toNat) : t.mem x = s.mem x :=
  h x fun hor => hor.elim hx False.elim

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverWitFrame."
end Percolator.Verify.AbstractVaultLinkedTakeoverWitFrame
