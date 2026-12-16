import Percolator.Verify.AbstractCpiWitnessFrame
import LeanSVM.Verify.Hygiene

/-!
Exact caller state after a linked CPI of the witness kit (Issue #176).

`CpiStepBundle.invoke` exports the caller memory after the syscall. A handler that keeps running after its
first CPI and issues a second one needs every field. `cpiPost` is the whole caller state after the syscall as
a closed term over the caller state and the callee post-state, and `invoke_full` proves the syscall returns
exactly it.
-/
namespace Percolator.Verify.AbstractLinkedCpiFullInvoke

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto LeanSVM.CPI LeanSVM.Verify.ConstructiveCpiFwd
open Percolator.Verify.AbstractCpiWitnessKit

/-- Caller state after a successful linked CPI from `s` whose callee finished in `u`. -/
def cpiPost (s u : SvmState) (ix infos n sp sn : UInt64) (specs : List SerializedAccSpec) : SvmState :=
  { s with
    mem := cpiPostMem s u (cpiInv s ix infos n sp sn) specs
    txDataAllocated := s.txDataAllocated + cpiTotalDataIncrease s.mem
      (cpiProp s.mem (cpiInv s ix infos n sp sn) specs u) (cpiInv s ix infos n sp sn) (cpiInv s ix infos n sp sn).infos
    returnData := (match s.cpiReturnDataHandler s.mem (cpiInv s ix infos n sp sn) with
      | none => ([], [])
      | some (pid, rdata) => if rdata.isEmpty then ([], []) else (rdata, pid)).1
    returnDataProgramId := (match s.cpiReturnDataHandler s.mem (cpiInv s ix infos n sp sn) with
      | none => ([], [])
      | some (pid, rdata) => if rdata.isEmpty then ([], []) else (rdata, pid)).2
    cpiTrace := s.cpiTrace ++ [cpiInv s ix infos n sp sn] }

theorem invoke_full {calleeId : Pubkey} {calleeProg : SvmProgram} {fallback : VerifyCpiHandler}
    {s u : SvmState} {ix infos n sp sn : UInt64} {specs : List SerializedAccSpec}
    {dpairs : List (List BufPiece × Nat × SerializedAccSpec)} {ixData : ByteArray}
    (b : CpiStepBundle calleeId calleeProg fallback s u ix infos n sp sn specs dpairs ixData) :
    sysInvokeSignedC ix infos n sp sn s = .ok 0 (cpiPost s u ix infos n sp sn specs) := by
  have hM := b.marshal
  have hW := b.writeback
  simp only [cpiMarshalChecks, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hM
  obtain ⟨⟨⟨⟨⟨⟨⟨hIx, hInf⟩, hLen⟩, hBl⟩, hProg⟩, hPriv⟩, hAccs⟩, hMar⟩ := hM
  obtain ⟨hMs, -, -, hGo⟩ := marshal_eq_calleeFast (calleeId := calleeId) defaultCpiHandler hMar
  have hP : cpiProp s.mem (cpiInv s ix infos n sp sn) specs u =
      commitCpiCalleeWritable s.mem (cpiInv s ix infos n sp sn) u := (hGo u).symm
  simp only [cpiWritebackChecks, hP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hW
  obtain ⟨⟨⟨hWb, hLens⟩, hNoWrap⟩, hBudget⟩ := hW
  have hCall : s.cpiHandler s.mem (cpiInv s ix infos n sp sn) =
      (0, commitCpiCalleeWritable s.mem (cpiInv s ix infos n sp sn) u) := b.handler ▸
    calleeLinkedCpiHandler_callee_succeeds calleeId (calleeEntryOfProgram calleeProg) fallback s.mem _ _ u
      ((isProgInvBool_eq_true_iff ..).mp hProg) hPriv hMs ((calleeEntryOfProgram_ok0_iff ..).mpr b.run) b.diff
  have hRun := sysInvokeSignedC_succeeds ix infos n sp sn s _ _ hIx hInf hLen rfl hPriv hAccs
    (fun h => by simp [hBl] at h) hCall (fun h => hWb.resolve_left fun hn => hn h) hLens hNoWrap hBudget
  rw [hRun]
  unfold cpiPost cpiPostMem
  rw [hP]
  simp only [hBl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpiFullInvoke."
end Percolator.Verify.AbstractLinkedCpiFullInvoke
