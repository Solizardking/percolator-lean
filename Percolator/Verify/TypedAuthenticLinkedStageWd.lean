import Percolator.Verify.TypedAuthenticLinkedStageCpi

/-!
Extracts the exact `CpiInvokeSpec`, opcode/amount bytes, `CfgKept` (`linkedCalleeProgs`),
`cpiHandler`, `txDataAllocated`, and `sysInvokeSignedC ... = .ok 0 t` directly from compiled
`InsuranceModule.cpiWithdrawInsurance`.
-/
namespace Percolator.Verify.TypedAuthenticLinkedStageWd

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedAuthenticModuleCpiCalls Percolator.Verify.TypedAuthenticModuleCpiWithdraw
open Percolator.Verify.TypedAuthenticLinkedStageCpi

theorem cpiWithdrawInsurance_extract_spec {s0 s t : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    {prog : AccountView} {accs amount mk cd dl : UInt64} {bump op : UInt8} {tag : UInt64}
    (hRoom : StackRoom s 736) (hNz : (736 : UInt64) < s.stackSp)
    (hTbl : s.readU64 (accs + 0) = accPtr ACC_MEM_LO specs 3 ∧
      s.readU64 (accs + 8) = accPtr ACC_MEM_LO specs 4 ∧
      s.readU64 (accs + 16) = accPtr ACC_MEM_LO specs 0 ∧
      s.readU64 (accs + 24) = accPtr ACC_MEM_LO specs 5 ∧
      s.readU64 (accs + 32) = accPtr ACC_MEM_LO specs 6 ∧
      s.readU64 (accs + 40) = accPtr ACC_MEM_LO specs 7 ∧
      s.readU64 (accs + 48) = accPtr ACC_MEM_LO specs 8)
    (hRun : cpiWithdrawInsurance prog accs amount mk cd dl bump op tag s = .ok () t) :
    ∃ (u : SvmState) (buf : Ptr) (call : CpiCallArgs),
      buf.toNat + 560 ≤ STACK_MEM_HI.toNat ∧
      CpiInvokeSpec s u call prog ⟨buf + 544, 9⟩
        [(accPtr ACC_MEM_LO specs 3, 1, 0), (accPtr ACC_MEM_LO specs 4, 1, 0),
         (accPtr ACC_MEM_LO specs 0, 0, 1), (accPtr ACC_MEM_LO specs 5, 1, 0),
         (accPtr ACC_MEM_LO specs 6, 0, 0), (accPtr ACC_MEM_LO specs 7, 1, 0),
         (accPtr ACC_MEM_LO specs 8, 0, 0)]
        [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 0,
         accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
         accPtr ACC_MEM_LO specs 8] ∧
      u.cpiHandler = s.cpiHandler ∧ u.linkedCalleeProgs = s.linkedCalleeProgs ∧
      u.txDataAllocated = s.txDataAllocated ∧
      u.mem (call.inv u).dataPtr = op ∧ memReadU64 u.mem ((call.inv u).dataPtr + 1) = amount ∧
      sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok 0 t := by
  rw [cpiWithdrawInsurance_eq_stage] at hRun
  obtain ⟨⟨buf0, infos0, sgn0⟩, u, hStg, hRest⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rc, mid, hSys, hReq⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨hRc0, rfl⟩ := (require_ok_iff ..).mp hReq
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  obtain ⟨rfl, rfl, rfl, hBufHi, hWire, hSc, hLk, hBr⟩ := cpiWithdrawStage_run hv hLen hNd hRoom hNz hTbl hStg
  obtain ⟨hOpU, hAmtU⟩ := bytesReady_op_amt hBr
  refine ⟨u, s.stackSp - 736, _, hBufHi, hWire, hSc.handler, hLk, hSc.txAlloc, ?_, ?_, hSys⟩
  · rw [hWire.dataPtr]
    exact hOpU
  · rw [hWire.dataPtr]
    exact hAmtU

#print axioms cpiWithdrawInsurance_extract_spec
end Percolator.Verify.TypedAuthenticLinkedStageWd
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticLinkedStageWd."
