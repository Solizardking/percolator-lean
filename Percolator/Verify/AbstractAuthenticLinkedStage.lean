import Percolator.Verify.AbstractAuthenticModuleCpiWithdraw

/-!
Extracts the exact `CpiInvokeSpec`, opcode/amount bytes, `CfgKept` (`linkedCalleeProgs`),
`cpiHandler`, `txDataAllocated`, and `sysInvokeSignedC ... = .ok 0 t` directly from compiled
`InsuranceModule.cpiDepositInsurance` and `InsuranceModule.cpiWithdrawInsurance`.
-/
namespace Percolator.Verify.AbstractAuthenticLinkedStage

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator Percolator.InsuranceModule Percolator.Verify.AbstractAuthenticCorePoolFrame
open Percolator.Verify.AbstractAuthenticModuleCpiCalls Percolator.Verify.AbstractAuthenticModuleCpiWithdraw
open WireAuto.CpiBufAuto (inAccMem)

theorem bytesReady_op_amt {u : SvmState} {p amt : Ptr} {op : UInt8}
    (hBr : BytesReady u p ([op] ++ u64ToLeBytes amt)) :
    u.mem p = op ∧ memReadU64 u.mem (p + 1) = amt := by
  have hL : ([op] ++ u64ToLeBytes amt).length = 9 := rfl
  have hEq := hBr.2
  rw [hL] at hEq
  have hCons : u.mem p :: memReadBytes u.mem (p + 1) 8 = op :: u64ToLeBytes amt := hEq
  have hBrAmt : BytesReady u (p + 1) (u64ToLeBytes amt) := by
    refine ⟨?_, (List.cons.inj hCons).2⟩
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hNW := hBr.1
    rw [hL] at hNW
    have hp1 : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (by omega)
    have hL8 : (u64ToLeBytes amt).length = 8 := rfl
    rw [hL8]
    omega
  exact ⟨(List.cons.inj hCons).1, by
    rw [memReadU64_eq_readU64]
    exact hBrAmt.to_readU64⟩

theorem cpiDepositInsurance_extract_spec {s0 s t : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    {prog : AccountView} {accs amount : UInt64} {op : UInt8}
    (hRoom : StackRoom s 560) (hNz : (560 : UInt64) < s.stackSp)
    (hTbl : s.readU64 (accs + 0) = accPtr ACC_MEM_LO specs 3 ∧
      s.readU64 (accs + 8) = accPtr ACC_MEM_LO specs 4 ∧
      s.readU64 (accs + 16) = accPtr ACC_MEM_LO specs 2 ∧
      s.readU64 (accs + 24) = accPtr ACC_MEM_LO specs 5 ∧
      s.readU64 (accs + 32) = accPtr ACC_MEM_LO specs 6 ∧
      s.readU64 (accs + 40) = accPtr ACC_MEM_LO specs 7 ∧
      s.readU64 (accs + 48) = accPtr ACC_MEM_LO specs 8)
    (hRun : cpiDepositInsurance prog accs amount op s = .ok () t) :
    ∃ (u : SvmState) (buf : Ptr) (call : CpiCallArgs),
      buf.toNat + 560 ≤ STACK_MEM_HI.toNat ∧
      CpiInvokeSpec s u call prog ⟨buf + 544, 9⟩
        [(accPtr ACC_MEM_LO specs 3, 1, 0), (accPtr ACC_MEM_LO specs 4, 1, 0),
         (accPtr ACC_MEM_LO specs 2, 0, 1), (accPtr ACC_MEM_LO specs 5, 1, 0),
         (accPtr ACC_MEM_LO specs 6, 0, 0), (accPtr ACC_MEM_LO specs 7, 1, 0),
         (accPtr ACC_MEM_LO specs 8, 0, 0)]
        [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 2,
         accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
         accPtr ACC_MEM_LO specs 8] ∧
      u.cpiHandler = s.cpiHandler ∧ u.linkedCalleeProgs = s.linkedCalleeProgs ∧
      u.txDataAllocated = s.txDataAllocated ∧
      u.mem (call.inv u).dataPtr = op ∧ memReadU64 u.mem ((call.inv u).dataPtr + 1) = amount ∧
      sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok 0 t := by
  rw [cpiDepositInsurance_eq_stage] at hRun
  obtain ⟨⟨buf0, infos0⟩, u, hStg, hRest⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rc, mid, hSys, hReq⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨hRc0, rfl⟩ := (require_ok_iff ..).mp hReq
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  obtain ⟨rfl, rfl, hBufHi, hWire, hSc, hCfg, hBr⟩ := cpiDepositStage_run hv hLen hNd hRoom hNz hTbl hStg
  obtain ⟨hOpU, hAmtU⟩ := bytesReady_op_amt hBr
  refine ⟨u, s.stackSp - 560, _, hBufHi, hWire, hSc.handler, hCfg.2.2, hSc.txAlloc, ?_, ?_, hSys⟩
  · rw [hWire.dataPtr]
    exact hOpU
  · rw [hWire.dataPtr]
    exact hAmtU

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

end Percolator.Verify.AbstractAuthenticLinkedStage
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticLinkedStage."
